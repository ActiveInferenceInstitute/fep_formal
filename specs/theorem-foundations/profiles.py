"""Validation and classification shared by the library and independent Lean probes."""

from __future__ import annotations

from collections import Counter
from pathlib import Path
from typing import Any

from fep_formal.verification._jsonutil import load_strict_json
from fep_formal.verification.formalism_audit import _ALLOWED_AXIOMS

Tag = dict[str, Any]
CHOICE = "Classical.choice"
PROGRAM = "FEP.ExactControl.Problem."
CERTIFICATES = {PROGRAM + n for n in ("plan_allowed", "bill_plan", "plan_optimal")}
FIELDS = {
    "name",
    "module",
    "kind",
    "axioms",
    "statement_axioms",
    "internal",
    "private",
    "conclusion",
    "definitions",
    "line",
}


def _names(values: object) -> set[str]:
    if (
        not isinstance(values, list)
        or not all(isinstance(n, str) and n for n in values)
        or len(set(values)) != len(values)
    ):
        raise ValueError("invalid axiom list")
    return set(values)


def classify(record: Tag, owners: dict[str, Path]) -> Tag:
    """A compiled symbol is evidence about a definition, never extraction of a proof."""
    if (
        set(record) != FIELDS
        or record["kind"] != "theorem"
        or not isinstance(record["name"], str)
        or not record["name"]
        or record["module"] not in owners
        or not isinstance(record["definitions"], list)
        or any(type(record[k]) is not bool for k in ("internal", "private"))
        or (
            record["line"] is not None
            and (type(record["line"]) is not int or record["line"] < 1)
        )
        or (
            record["conclusion"] is not None
            and not isinstance(record["conclusion"], str)
        )
    ):
        raise ValueError(f"unexpected declaration: {record.get('name')}")
    axioms = _names(record["axioms"])
    statement = _names(record["statement_axioms"])
    if not statement <= axioms <= _ALLOWED_AXIOMS:
        raise ValueError(
            f"{record['name']}: inconsistent or unapproved axioms {statement}, {axioms}"
        )
    name = record["name"]
    symbols = {}
    for module, (symbol, code) in record["definitions"]:
        if (
            module not in owners
            or not isinstance(symbol, str)
            or not symbol
            or symbol in symbols
            or code
            not in {"compiled", "noncomputable", "external", "unknown", "erased"}
        ):
            raise ValueError(f"{name}: invalid definition evidence {symbol}")
        symbols[symbol] = code
    kinds = set(symbols.values())
    if record["module"] == "ExactControl" and name in CERTIFICATES:
        if CHOICE in axioms or symbols.get(PROGRAM + "plan") != "compiled":
            raise ValueError(f"{name}: executable plan or choice-free proof missing")
        execution = "verified-plan"
    elif {"compiled", "noncomputable"} <= kinds:
        execution = "mixed"
    elif "compiled" in kinds:
        execution = "compiled-reference"
    elif "noncomputable" in kinds:
        execution = "noncomputable-reference"
    else:
        execution = "unresolved" if symbols else "no-project-definition"
    # Top-level conclusions only. Existentials under negation or in hypotheses
    # must never be counted as obligations to supply a witness.
    head = record["conclusion"]
    if execution == "verified-plan":
        realization = "certified-policy"
    elif head in {"Exists", "ExistsUnique", "Nonempty"}:
        realization = "existence-in-prop"
    elif head == "Or":
        realization = "disjunction-in-prop"
    else:
        realization = "proof-only"
    return {
        **record,
        "source": owners[record["module"]].as_posix(),
        "axioms": sorted(axioms),
        "statement_axioms": sorted(statement),
        "foundation": "classical"
        if CHOICE in axioms
        else "extensional"
        if axioms
        else "axiom-free",
        "choice": "statement"
        if CHOICE in statement
        else "proof-only"
        if CHOICE in axioms
        else "absent",
        "definitions": dict(sorted(symbols.items())),
        "execution": execution,
        "realization": realization,
    }


def parse(stdout: str, targets: set[str], owners: dict[str, Path]) -> list[Tag]:
    """Require one terminal count per import, including aggregates with no theorems."""
    rows = []
    counts: Counter[str] = Counter()
    closed = set()
    seen = set()
    for line in stdout.splitlines():
        if not line.startswith("FEP_INVENTORY "):
            raise ValueError(f"unexpected Lean output: {line[:200]}")
        entry = load_strict_json(line.removeprefix("FEP_INVENTORY "))
        module = entry.get("module") if isinstance(entry, dict) else None
        if module not in targets or module in closed:
            raise ValueError(f"unexpected or closed module: {module}")
        if set(entry) == {"module", "count"}:
            if type(entry["count"]) is not int or entry["count"] != counts[module]:
                raise ValueError(f"incomplete inventory: {module}")
            closed.add(module)
            continue
        row = classify(entry, owners)
        key = (module, row["name"])
        if key in seen:
            raise ValueError(f"duplicate declaration: {key}")
        seen.add(key)
        counts[module] += 1
        rows.append(row)
    if closed != targets:
        raise ValueError(f"missing modules: {sorted(targets - closed)}")
    return rows


def totals(rows: list[Tag]) -> Tag:
    return {
        "theorems": len(rows),
        "with_source_location": sum(r["line"] is not None for r in rows),
        **{
            k: dict(sorted(Counter(r[k] for r in rows).items()))
            for k in ("choice", "foundation", "realization", "execution")
        },
    }


def limits(rows: list[Tag]) -> dict[str, list[str]]:
    """Pin named proof-only dependencies and existing no-choice guarantees by module."""
    result: dict[str, list[str]] = {}
    for r in rows:
        if r["line"] is None or r["internal"] or r["choice"] == "statement":
            continue
        flag = {"proof-only": "reviewed", "absent": "free"}[r["choice"]]
        result.setdefault(r["module"], []).append(f"{flag} {r['name']}")
    return {key: sorted(value) for key, value in sorted(result.items())}


def check_limits(rows: list[Tag], expected: dict[str, list[str]]) -> None:
    """New proof-only uses need review. A stronger profile may replace a weaker one."""
    if not isinstance(expected, dict) or not expected:
        raise ValueError("missing choice policy")
    for module, entries in expected.items():
        if (
            not isinstance(module, str)
            or not module
            or not isinstance(entries, list)
            or not entries
            or not all(
                isinstance(entry, str)
                and entry.partition(" ")[0] in {"free", "reviewed"}
                and entry.partition(" ")[2].strip()
                for entry in entries
            )
            or len({entry.partition(" ")[2] for entry in entries}) != len(entries)
        ):
            raise ValueError(f"invalid choice policy for {module}")
    actual = limits(rows)
    current = {(k, x) for k, v in actual.items() for x in v}
    prior = {(k, x) for k, v in expected.items() for x in v}
    added = sorted(pair for pair in current - prior if pair[1].startswith("reviewed "))
    lost = sorted(
        (m, item)
        for m, item in prior - current
        if item.startswith("free ")
        or (m, "free " + item.removeprefix("reviewed ")) not in current
    )
    if added or lost:
        raise ValueError(
            f"choice regression: new proof dependencies {added[:10]}, lost guarantees {lost[:10]}"
        )
