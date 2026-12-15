"""Recheck the priced binary optimizer with the pinned jsCoq real library."""

import argparse
import importlib.util
import json
import re
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHARED = HERE.parents[2] / "selector-coq/replay.py"
HELPER_SHA = "8dd1376b690a6e178d7c3f5d4915666c12ae8e1a630e0d6947f6f05a7586d520"
SOURCE_SHA = "d69364ad526b10b240c22448a56c8f147db91b3b4c3ae76378e96d12642de298"


def helper():
    if sha256(SHARED.read_bytes()).hexdigest() != HELPER_SHA:
        raise ValueError("Review the shared jsCoq engine before changing its pin")
    spec = importlib.util.spec_from_file_location("selector_coq", SHARED)
    if spec is None or spec.loader is None:
        raise ImportError(SHARED)
    engine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(engine)
    return engine


def inputs():
    text = (HERE / "Priced.v").read_bytes()
    if sha256(text).hexdigest() != SOURCE_SHA:
        raise ValueError("Reviewed Coq source changed")
    source = text.decode("utf-8")
    names = re.findall(r"^(?:Theorem|Lemma) (\w+)", source, re.MULTILINE)
    public = re.findall(r"^Theorem (\w+)", source, re.MULTILINE)
    if len(set(names)) != len(names) or len(names) != source.count("Qed."):
        raise ValueError("Incorrect proof inventory")
    if re.search(
        r"\b(?:admit|Admitted|Axiom|Abort|Conjecture|Parameter|Hypothesis|Admit)\b",
        source,
    ):
        raise ValueError("Unfinished proof or postulate")
    return source, names, public


def queries(names, public, separate):
    audit = "".join(f"Check {name}.\n" for name in public)
    if separate:
        return audit + "".join(f"Print Assumptions {n}.\n" for n in names), names
    held = "; ".join("hold _ " + name for name in names)
    audit += (
        "From Coq Require Import List. Import ListNotations.\n"
        "Lemma hold (p : Prop) (proof : p) : True. Proof. exact I. Qed.\n"
        "Definition audited_proofs : list True := [" + held + "].\n"
        "Print audited_proofs.\nPrint Assumptions audited_proofs.\n"
    )
    return audit, ["audited_proofs"]


def transcript(log, public):
    pairs = re.findall(r"\[Notice\] (\w+)\s+:\s*(.*?)\n----+", log, re.DOTALL)
    types = {n: " ".join(t.split()) for n, t in pairs}
    if list(types) != public or len(pairs) != len(public):
        raise ValueError("Unexpected theorem signature inventory")
    return types


def audit(log, engine, names, public, keys):
    if any(tag in log for tag in ("[Error]", "[Anomaly]", "[Exception]", "Aborted.")):
        raise ValueError(log[-1200:])
    types = transcript(log, public)
    if types != json.loads((HERE / "signatures.json").read_bytes()):
        raise ValueError("Theorem signature drift")
    if keys == ["audited_proofs"]:
        body = re.search(r"\[Notice\] audited_proofs =\s*(.*?)\n----+", log, re.DOTALL)
        if not body or any(not re.search(r"\b" + n + r"\b", body[1]) for n in names):
            raise ValueError("Audit wrapper omitted a theorem")
    deps = engine.dependencies(log, keys)
    warnings = sorted(set(re.findall(r"^\[Warning\].*$", log, re.MULTILINE)))
    if any("vm_compute disabled" not in w for w in warnings):
        raise ValueError(warnings)
    return {
        "audited": names,
        "types": types,
        "dependencies": deps,
        "warnings": warnings,
    }


def verify(separate):
    source, names, public = inputs()
    engine = helper()
    binary, version, package = engine.engine()
    suffix, keys = queries(names, public, separate)
    result = engine.execute(binary, package, source + "\n" + suffix)
    if result.returncode:
        raise RuntimeError(result.stdout[-1500:])
    return {
        "jscoq": version,
        "library_sha256": engine.LIBRARY,
        "source_sha256": SOURCE_SHA,
        "shared_sha256": HELPER_SHA,
        "mode": "per theorem" if separate else "combined",
        **audit(result.stdout, engine, names, public, keys),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--separate", action="store_true", help="Audit each lemma separately"
    )
    print(json.dumps(verify(parser.parse_args().separate), sort_keys=True, indent=2))
