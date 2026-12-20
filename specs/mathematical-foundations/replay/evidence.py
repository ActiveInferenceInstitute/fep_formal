"""Local, unsigned replay records. Bind the selected inputs, never a bare success bit."""

import json
import os
import re
import secrets
import tempfile
from contextlib import contextmanager
from datetime import UTC, datetime
from pathlib import Path

from compiler import targets, validate_axioms, validate_tools
from inventory import inventory
from lean_source import digest, external_imports, read_file

SCHEMA = "fep-decision-replay-v1"
HEX = re.compile("[0-9a-f]{64}")


def encoded(data):
    return (
        json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2, allow_nan=False)
        + "\n"
    ).encode()


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate JSON key")
    return result


def load(path):
    doc = json.loads(read_file(path).decode(), object_pairs_hook=unique)
    if not isinstance(doc, dict) or doc.get("schema") != SCHEMA:
        raise ValueError(f"Not a decision replay receipt: {path}")
    return doc


def atomic(path, payload):
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=".replay-")
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(encoded(payload))
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(tmp, path)
    finally:
        Path(tmp).unlink(missing_ok=True)


@contextmanager
def pending(path):
    """Invalidate any prior success before scanning inputs or spawning a child."""
    if path is None:
        yield lambda _: None
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() or path.is_symlink():
        load(path)  # Never replace unrelated files or follow output symlinks.
    marker = {"schema": SCHEMA, "status": "running", "run": secrets.token_hex(16)}
    atomic(path, marker)

    def commit(doc):
        if load(path) != marker:
            raise ValueError(f"Receipt replaced while running: {path}")
        atomic(path, doc)

    try:
        yield commit
    except BaseException:
        if path.is_file() and load(path) == marker:
            atomic(path, {**marker, "status": "failed"})
        raise


def snapshot(src, groups, mode):
    data = inventory(src, groups)
    root = src.parents[1]
    sources = {}

    def bind(path):
        if path.resolve() != path.absolute():
            raise ValueError(f"Source path must not use symlinks: {path}")
        raw = read_file(path)
        sources[path.relative_to(root).as_posix()] = digest(raw)
        return raw

    for row in data["modules"]:
        if digest(bind(src / row["file"])) != row["sha256"]:
            raise ValueError("Module changed during inventory")
    bind(src / "verify_decision_policy.sh")
    for path in sorted((src / "replay").glob("*.py")):
        if not path.name.startswith("test_"):
            bind(path)
    if mode in ("lean", "all"):
        for file in ("lean-toolchain", "lakefile.lean", "lake-manifest.json"):
            bind(root / "lean" / file)
        for file in ("__init__.py", "_paths.py", "verification/_toolchain.py"):
            bind(root / "src/fep_formal" / file)
        todo = set(targets(data))
        seen = set()
        while todo:
            module = todo.pop()
            seen.add(module)
            path = root / "lean" / Path(*module.split(".")).with_suffix(".lean")
            todo.update(
                dep
                for dep in external_imports(bind(path))
                if dep.startswith("FepSketches.") and dep not in seen
            )
    if mode in ("numerical", "all"):
        for row in data["numerical"]:
            bind(src / row["file"])
        if "design" in groups:
            design = src / "decision-design"
            for pattern in ("*.py", "examples/*.json", "near-line-certificate.json"):
                for path in sorted(design.glob(pattern)):
                    bind(path)
    return data, {
        "scope": {"groups": list(groups), "mode": mode},
        "inventory_sha256": digest(encoded(data)),
        "sources": sources,
    }


def seal(binding, results):
    data = {
        "schema": SCHEMA,
        "status": "passed",
        "completed_utc": datetime.now(UTC).isoformat(),
        **binding,
        "results": results,
    }
    return {**data, "sha256": digest(encoded(data))}


def validate(doc, root, data, binding):
    body = {k: v for k, v in doc.items() if k != "sha256"}
    if doc.get("schema") != SCHEMA or doc.get("status") != "passed":
        raise ValueError("Receipt does not record a successful replay")
    if doc.get("sha256") != digest(encoded(body)):
        raise ValueError("Receipt checksum mismatch")
    if set(body) != {"schema", "status", "completed_utc", "results", *binding}:
        raise ValueError("Malformed receipt fields")
    if (
        not isinstance(doc["completed_utc"], str)
        or datetime.fromisoformat(doc["completed_utc"]).tzinfo != UTC
    ):
        raise ValueError("Missing UTC completion time")
    for name, value in binding.items():
        if doc[name] != value:
            raise ValueError(f"Receipt mismatch: {name}")
    results = doc["results"]
    mode = binding["scope"]["mode"]
    if not isinstance(results, dict) or set(results) != (
        {"lean", "numerical"} if mode == "all" else {mode}
    ):
        raise ValueError("Receipt does not cover the requested mode")
    if "lean" in results:
        lean = results["lean"]
        if not isinstance(lean, dict) or set(lean) != {"tools", "axioms"}:
            raise ValueError("Malformed Lean results")
        validate_tools(root, lean["tools"])
        validate_axioms(lean["axioms"], (t["name"] for t in data["theorems"]))
    if "numerical" in results:
        programs = results["numerical"]
        if not isinstance(programs, dict) or set(programs) != {
            p["file"] for p in data["numerical"]
        }:
            raise ValueError("Missing or unexpected numerical programs")
        for result in programs.values():
            if (
                not isinstance(result, dict)
                or set(result) != {"exit", "output_sha256"}
                or type(result["exit"]) is not int
                or result["exit"] != 0
                or type(result["output_sha256"]) is not str
                or not HEX.fullmatch(result["output_sha256"])
            ):
                raise ValueError("Invalid numerical evidence")
