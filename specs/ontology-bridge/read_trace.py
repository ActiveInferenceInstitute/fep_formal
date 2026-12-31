"""Look up one exact ontology link in two offline exports (Python 3.11+).

Obtain the trace SHA-256 independently, e.g. from a trusted release manifest.
The pin authenticates both documents via the policy's exchange digest. Owner
paths are references only. This reader checks joins and shapes without opening sources,
elaborating Lean, deriving lexical matches or replaying the arithmetic.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import stat
from datetime import date
from hashlib import sha256
from pathlib import Path

MAX_BYTES = 256 * 1024  # per file
_TERM = re.compile(r"term-[a-z0-9]+(?:-[a-z0-9]+)*")
_TOPIC = re.compile(r"fep-[0-9]{3}")
_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)+")
_OWNER = re.compile(
    r"src/fep_formal/(?:formal/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean"
    r"|catalogue/bodies/[A-Za-z0-9_]+\.py)"
)
_ROLES = ("component", "convention", "boundary", "specialization")
_GAPS = {
    "VFE": "FEP.StateResolution.observed_gap",
    "EFE": "FEP.StateResolution.predictive_gap",
    "GFE": "FEP.StateResolution.generalized_gap",
}
_JOINT_THEOREM = "FEP.GeneralizedInference.common_future_minimum"
_TRIALS = ("partition-mismatch", "partition-posterior")
_CASES = {
    *_TRIALS,
    "partition-predictive",
    "overlap-blind",
    "overlap-revealing",
    "overlap-asymmetric",
    "null-cell",
    "revealing-optimum",
}
_CONVENTION = {
    "cost": "minimize",
    "units": "nats",
    "difference": "coarse-minus-fine",
    "future_steps": 1,
    "policy_mass": "1",
    "channel_axes": ["state", "report"],
    "grouping_axes": ["state", "cell"],
    "lift": "predictive-bayes-reverse",
    "certificate": "log(ratio)/denominator",
}


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


def _reject_number(token):
    # Both v1 documents use only JSON integers and exact rational strings.
    raise ValueError("expected a JSON integer")


def _is_digest(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def _text(value):
    return isinstance(value, str) and bool(value.strip())


def _texts(values):
    return isinstance(values, list) and all(_text(x) for x in values)


def _unique_texts(values):
    return _texts(values) and bool(values) and len(values) == len(set(values))


def _read(path: Path, expected: str) -> dict:
    if not _is_digest(expected):
        raise ValueError(f"expected 64 lowercase hex digits for {path.name}")
    source = path.lstat()
    if not stat.S_ISREG(source.st_mode):
        raise ValueError(f"{path.name} must be a regular file")
    # Reject replacements between the name check and the bounded read.
    flags = (
        os.O_RDONLY
        | getattr(os, "O_BINARY", 0)
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
    )
    with os.fdopen(os.open(path, flags), "rb") as stream:
        if not os.path.samestat(source, os.fstat(stream.fileno())):
            raise ValueError(f"{path.name} changed during open")
        raw = stream.read(MAX_BYTES + 1)
    if len(raw) > MAX_BYTES:
        raise ValueError(f"{path.name} exceeds {MAX_BYTES} bytes")
    if sha256(raw).hexdigest() != expected:
        raise ValueError(f"{path.name} SHA-256 mismatch")
    return _decode_json(raw)


def _decode_json(raw: bytes):
    """Check token-level rules that a JSON Schema validator cannot recover."""
    return json.loads(
        raw.decode("utf-8"),
        object_pairs_hook=_unique,
        parse_constant=_reject_number,
        parse_float=_reject_number,
    )


def _fields(row, fields, name):
    if not isinstance(row, dict) or row.keys() != set(fields.split()):
        raise ValueError(f"invalid {name} fields")


def _header(trace):
    _fields(
        trace,
        "schema policy owners_sha256 declarations illustrations joint_policy "
        "attribution scope experiment_scope analysis_boundary",
        "trace",
    )
    policy = trace["policy"]
    _fields(
        policy,
        "schema repository release exchange_sha256 source_sha256 export_sha256 "
        "gnn_revision bindings_sha256 links gnn_labels",
        "policy",
    )
    if (
        trace["schema"] != "fep-formal/ontology-trace/v1"
        or policy["schema"] != "fep-formal/ontology-links/v1"
        or policy["repository"] != "ActiveInferenceInstitute/Active_Inference_Ontology"
        or policy["release"] != "v5"
        or not all(
            _text(trace[k])
            for k in ("attribution", "scope", "experiment_scope", "analysis_boundary")
        )
    ):
        raise ValueError("invalid ontology trace or policy")
    return policy


def _release_date(text):
    try:
        return date.fromisoformat(text).isoformat() == text
    except ValueError:
        return False


def _exchange(policy, exchange):
    _fields(
        exchange,
        "schema release owners_sha256 gnn terms convention examples",
        "exchange",
    )
    owners, gnn = exchange["owners_sha256"], exchange["gnn"]
    terms, links = exchange["terms"], policy["links"]
    _fields(exchange["release"], "version date label", "release")
    _fields(
        owners,
        ".github/gnn-pin.json GNN/act_inf_ontology_terms.json GNN/declared-labels.json "
        "ontology.json ontology.source.json ontology.toml releases.json "
        "schemas/gnn-terms-v1.json scripts/formal_exchange.py "
        "scripts/free_energy_example.py scripts/functional_projection.py "
        "scripts/ontology.py scripts/validate_gnn_conformance.py",
        "exchange owners",
    )
    _fields(gnn, "revision vocabulary_sha256 declared", "GNN")
    if (
        exchange["schema"] != "active-inference-ontology/formal-exchange/v1"
        or exchange["release"]["version"] != policy["release"]
        or not all(_text(x) for x in exchange["release"].values())
        or not _release_date(exchange["release"]["date"])
        or owners["ontology.source.json"] != policy["source_sha256"]
        or owners["ontology.json"] != policy["export_sha256"]
        or not all(_is_digest(value) for value in owners.values())
        or gnn["revision"] != policy["gnn_revision"]
        or not re.fullmatch("[0-9a-f]{40}", gnn["revision"])
        or not _is_digest(gnn["vocabulary_sha256"])
        or not gnn["declared"]
        or not policy["gnn_labels"]
    ):
        raise ValueError("exchange provenance mismatch")
    if not links or not isinstance(links, dict) or terms.keys() != links.keys():
        raise ValueError("term selection mismatch")
    for key, row in links.items():
        _fields(row, "label role scope topics declarations", "link")
        term = terms[key]
        _fields(term, "status term definitions aliases", "term")
        _fields(term["definitions"], "primary secondary", "definitions")
        if (
            not _TERM.fullmatch(key)
            or term["status"] != "published"
            or term["term"] != row["label"]
            or any(
                x is not None and not isinstance(x, str)
                for x in term["definitions"].values()
            )
            or not _texts(term["aliases"])
            or len(set(term["aliases"])) != len(term["aliases"])
            or not _text(row["label"])
            or not _text(row["scope"])
            or row["role"] not in _ROLES
            or not _unique_texts(row["topics"])
            or not all(_TOPIC.fullmatch(t) for t in row["topics"])
            or not _unique_texts(row["declarations"])
            or not all(_NAME.fullmatch(n) for n in row["declarations"])
        ):
            raise ValueError(f"invalid published term or link: {key}")

    # A null declaration differs from a spelling absent from the exchange.
    labels = {}
    for label, target in gnn["declared"].items():
        if not re.fullmatch("[A-Z][A-Za-z0-9]+", label) or (
            target is not None and not _TERM.fullmatch(target)
        ):
            raise ValueError("invalid GNN declaration")
        labels[label] = "unresolved" if target is None else target
    for label, expected in policy["gnn_labels"].items():
        if (
            not re.fullmatch("[A-Z][A-Za-z0-9]+", label)
            or (expected not in ("unresolved", "absent") and expected not in links)
            or labels.get(label, "absent") != expected
        ):
            raise ValueError(f"GNN binding mismatch: {label}")
    if (
        len(labels) != 64
        or sum(value != "unresolved" for value in labels.values()) != 17
    ):
        raise ValueError("unexpected GNN declaration counts")
    labels.update(policy["gnn_labels"])
    return labels


def _bindings(trace, policy):
    records, owners = trace["declarations"], trace["owners_sha256"]
    names = {n for row in policy["links"].values() for n in row["declarations"]}
    if records.keys() != names:
        raise ValueError("declaration selection mismatch")
    bound = {}
    for name, row in records.items():
        _fields(
            row,
            "source_owner source_line line_coordinate_kind statement statement_sha256 "
            "namespace_variable_context",
            "declaration",
        )
        owner, line = row["source_owner"], row["source_line"]
        if not _OWNER.fullmatch(owner):
            raise ValueError("invalid repository-relative owner path")
        kind = (
            "formal_resource_file"
            if owner.endswith(".lean")
            else "canonical_topic_body_literal"
        )
        if (
            type(line) is not int
            or not 1 <= line <= 2**53 - 1
            or row["line_coordinate_kind"] != kind
        ):
            raise ValueError(f"invalid source coordinate: {name}")
        statement, context = row["statement"], row["namespace_variable_context"]
        if (
            not _text(statement)
            or sha256(statement.encode()).hexdigest() != row["statement_sha256"]
        ):
            raise ValueError(f"statement SHA-256 mismatch: {name}")
        if not _texts(context):
            raise ValueError(f"invalid namespace context: {name}")
        bound[name] = [owner, statement, context]
    if owners.keys() != {row[0] for row in bound.values()} or not all(
        _is_digest(value) for value in owners.values()
    ):
        raise ValueError("source owner coverage or digest mismatch")

    # Match methods/model.py exactly, including ASCII escapes and list order.
    # The reviewed policy precedes expansion of the GNN declaration table.
    reviewed = {k: v for k, v in policy.items() if k != "bindings_sha256"}
    canonical = json.dumps(
        {"policy": reviewed, "declarations": bound},
        sort_keys=True,
        separators=(",", ":"),
    ).encode()
    if sha256(canonical).hexdigest() != policy["bindings_sha256"]:
        raise ValueError("ontology bindings SHA-256 mismatch")


def _ratio(value):
    return (
        isinstance(value, str)
        and len(value) <= 7400
        and re.fullmatch(r"[1-9][0-9]*(?:/(?:[2-9]|[1-9][0-9]+))?", value) is not None
    )


def _certificate(cert):
    _fields(cert, "ratio denominator", "certificate")
    d = cert["denominator"]
    if type(d) is not int or not 1 <= d <= 1_000_000 or not _ratio(cert["ratio"]):
        raise ValueError("invalid log certificate")


def _mass(value, limit):
    return (
        isinstance(value, str)
        and len(value) <= limit
        and (
            value in ("0", "1")
            or re.fullmatch(r"[1-9][0-9]*/(?:[2-9]|[1-9][0-9]+)", value) is not None
        )
    )


def _vector(values, *, limit=16):
    if not (
        isinstance(values, list)
        and 1 <= len(values) <= 16
        and all(_mass(value, limit) for value in values)
    ):
        raise ValueError("invalid mass vector")
    return len(values)


def _check_dimensions(inputs, reports):
    """Check the declared axes and null convention without evaluating any products."""
    _fields(
        inputs,
        "joint recognition prediction channel candidate preference grouping",
        "experiment inputs",
    )
    states = _vector(inputs["joint"])
    cells = _vector(inputs["candidate"])
    outcomes = _vector(inputs["preference"])
    if (
        _vector(inputs["recognition"]) != states
        or _vector(inputs["prediction"]) != states
        or "0" in inputs["preference"]
    ):
        raise ValueError("invalid state dimensions or zero preference")
    for name, width in (("channel", outcomes), ("grouping", cells)):
        matrix = inputs[name]
        if (
            not isinstance(matrix, list)
            or len(matrix) != states
            or any(_vector(row) != width for row in matrix)
        ):
            raise ValueError(f"invalid {name} dimensions")

    if not isinstance(reports, list) or len(reports) != outcomes:
        raise ValueError("invalid report count")
    for report in reports:
        _fields(report, "mass posterior", "report")
        mass, posterior = report["mass"], report["posterior"]
        # Derived values can have many more digits than input probabilities.
        if not _mass(mass, MAX_BYTES) or (mass == "0") != (posterior is None):
            raise ValueError("invalid report mass or null posterior")
        if posterior is not None and _vector(posterior, limit=MAX_BYTES) != states:
            raise ValueError("invalid posterior dimensions")


def _example_certificates(case):
    _fields(case, "inputs costs posterior_gain", "example")
    costs = case["costs"]
    _fields(costs, "fine coarse coarse_minus_fine components", "costs")
    for name, block in costs.items():
        if name == "components":
            _fields(
                block,
                "observed_kl predictive_information "
                "candidate_information state_kl_loss",
                name,
            )
        elif block.keys() != _GAPS.keys():
            raise ValueError(f"invalid {name} costs")
        for cert in block.values():
            _certificate(cert)
    _fields(case["posterior_gain"], "reports mean_kl", "posterior gain")
    _check_dimensions(case["inputs"], case["posterior_gain"]["reports"])
    _certificate(case["posterior_gain"]["mean_kl"])


def _examples(trace, exchange):
    cases, choice = exchange["examples"], trace["joint_policy"]
    _fields(
        choice,
        "theorem trial alternative habit_mass odds_multipliers optimal_trial_mass",
        "joint policy",
    )
    if (
        trace["illustrations"] != _GAPS
        or not {*_GAPS.values(), _JOINT_THEOREM} <= trace["declarations"].keys()
        or cases.keys() != _CASES
        or choice["theorem"] != _JOINT_THEOREM
        or (choice["trial"], choice["alternative"]) != _TRIALS
    ):
        raise ValueError("invalid example references")
    for key in ("odds_multipliers", "optimal_trial_mass"):
        _fields(choice[key], "fine coarse", key)
        if not all(_ratio(x) for x in choice[key].values()):
            raise ValueError(f"invalid {key}")
    if not _ratio(choice["habit_mass"]):
        raise ValueError("invalid habit_mass")

    convention = exchange["convention"]
    if convention != _CONVENTION or type(convention["future_steps"]) is not int:
        raise ValueError("invalid experiment convention")
    for case in cases.values():
        _example_certificates(case)


def read_trace(
    directory: str | Path,
    *,
    expect_sha256: str,
    term: str | None = None,
    declaration: str | None = None,
    label: str | None = None,
) -> dict:
    """Verify the pair afresh. Reverse queries show only the requested statement."""
    selectors = [s for s in (term, declaration, label) if s is not None]
    if len(selectors) != 1 or not isinstance(selectors[0], str):
        raise ValueError("choose one term, declaration or label")
    root = Path(directory)
    try:
        trace = _read(root / "ontology-trace.json", expect_sha256)
        policy = _header(trace)
        exchange = _read(root / "formal-exchange.json", policy["exchange_sha256"])
        labels = _exchange(policy, exchange)
        _bindings(trace, policy)
        _examples(trace, exchange)
    except (KeyError, TypeError, AttributeError, RecursionError) as error:
        raise ValueError("malformed ontology pair") from error

    links = policy["links"]
    match = None
    if label is not None:
        if label not in labels:
            raise ValueError(f"unknown GNN label: {label!r}")
        target = labels[label]
        if target in ("unresolved", "absent"):
            status = target
        else:
            term = target
            status = "linked" if term in links else "outside-selection"
        match = {"label": label, "status": status, "term_id": term}
    selected = {
        key: row
        for key, row in links.items()
        if key == term or declaration in row["declarations"]
    }
    if not selected and match is None:
        raise ValueError(f"unknown ontology selector: {selectors[0]!r}")
    names = {n for row in selected.values() for n in row["declarations"]}
    if declaration is not None:
        names = {declaration}
    records = {n: trace["declarations"][n] for n in sorted(names)}
    illustrations = {
        cost: {
            "declaration": name,
            "coarse_minus_fine": {
                case: data["costs"]["coarse_minus_fine"][cost]
                for case, data in exchange["examples"].items()
            },
        }
        for cost, name in trace["illustrations"].items()
        if name in names
    }
    choice = trace["joint_policy"] if _JOINT_THEOREM in names else None
    return {
        "selector": selectors[0],
        "trace_sha256": expect_sha256,
        "exchange_sha256": policy["exchange_sha256"],
        "bindings_sha256": policy["bindings_sha256"],
        "release": policy["release"],
        "attribution": trace["attribution"],
        "scope": trace["scope"],
        "analysis_boundary": trace["analysis_boundary"],
        "links": selected,
        "vocabulary": {k: exchange["terms"][k] for k in selected},
        "gnn_revision": policy["gnn_revision"],
        "gnn_match": match,
        "gnn_labels": {
            k: v
            for k, v in labels.items()
            if k == label or (label is None and v in selected)
        },
        "declarations": records,
        "owners_sha256": {
            path: trace["owners_sha256"][path]
            for path in {row["source_owner"] for row in records.values()}
        },
        "illustrations": illustrations,
        "convention": exchange["convention"] if illustrations else None,
        "joint_policy": choice,
        "experiment_scope": (
            trace["experiment_scope"] + " This reader does not replay the arithmetic."
            if illustrations or choice
            else None
        ),
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    parser.add_argument(
        "--expect-sha256",
        action="append",
        required=True,
        help="independently trusted trace SHA-256",
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--term", action="append", metavar="STABLE_ID")
    group.add_argument("--declaration", action="append", metavar="QUALIFIED_NAME")
    group.add_argument("--label", action="append", metavar="EXACT_GNN_LABEL")
    args = vars(parser.parse_args(argv))
    directory = args.pop("directory")
    if any(values and len(values) > 1 for values in args.values()):
        parser.error("supply each option only once")
    try:
        result = read_trace(directory, **{k: v[0] for k, v in args.items() if v})
        # ASCII escapes also preserve Lean text on redirected legacy Windows streams.
        print(json.dumps(result, indent=2, sort_keys=True))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
