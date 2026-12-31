"""Exercise the standalone reader with the published pair and damaged copies."""

from __future__ import annotations

import io
import json
import shutil
import subprocess
import sys
from contextlib import redirect_stdout
from hashlib import sha256
from importlib import import_module
from pathlib import Path

import pytest

reader = import_module("specs.ontology-bridge.read_trace")
ROOT = Path(__file__).resolve().parents[1]
EXPORT = ROOT / "docs/mathematical-positioning"
TRACE = "ontology-trace.json"
EXCHANGE = "formal-exchange.json"
OBSERVED = "FEP.StateResolution.observed_gap"
SHARED = "FEP.DecisionRisk.bayesReverse_joint"
JOINT = "FEP.GeneralizedInference.common_future_minimum"


def _pin():
    # The original export stands in for the trusted release in these tests.
    return sha256((EXPORT / TRACE).read_bytes()).hexdigest()


@pytest.fixture
def pair(tmp_path):
    for name in (TRACE, EXCHANGE):
        shutil.copyfile(EXPORT / name, tmp_path / name)
    return tmp_path


def _read(**selector):
    return reader.read_trace(EXPORT, expect_sha256=_pin(), **selector)


def _documents(pair):
    return (
        json.loads((pair / TRACE).read_bytes()),
        json.loads((pair / EXCHANGE).read_bytes()),
    )


def _repin(pair, trace, exchange=None):
    # Reissue all dependent pins for structural tests. Trace-only changes
    # deliberately retain the reviewed binding for the swap tests below.
    if exchange is not None:
        raw = exchange if isinstance(exchange, bytes) else json.dumps(exchange).encode()
        (pair / EXCHANGE).write_bytes(raw)
        policy = trace["policy"]
        policy["exchange_sha256"] = sha256(raw).hexdigest()
        reviewed = {k: v for k, v in policy.items() if k != "bindings_sha256"}
        fields = ("source_owner", "statement", "namespace_variable_context")
        bound = {
            name: [row[k] for k in fields]
            for name, row in trace["declarations"].items()
        }
        body = json.dumps(
            {"policy": reviewed, "declarations": bound},
            sort_keys=True,
            separators=(",", ":"),
        ).encode()
        policy["bindings_sha256"] = sha256(body).hexdigest()
    # A Windows text-mode read would change these pinned bytes.
    raw = json.dumps(trace, ensure_ascii=False).encode() + b"\r\n"
    (pair / TRACE).write_bytes(raw)
    return sha256(raw).hexdigest()


def _reject(pair, trace, reason, exchange=None):
    pin = _repin(pair, trace, exchange)
    with pytest.raises(ValueError, match=reason):
        reader.read_trace(pair, expect_sha256=pin, term="term-risk")


def test_copied_script_needs_only_the_two_exports_and_stdlib(pair):
    script = pair / "read_trace.py"
    shutil.copyfile(ROOT / "specs/ontology-bridge" / script.name, script)
    result = subprocess.run(
        [
            sys.executable,
            "-I",
            "-S",
            "-B",
            str(script),
            ".",
            "--expect-sha256",
            _pin(),
            "--term",
            "term-bayesian-surprise",
        ],
        cwd=pair,
        check=True,
        capture_output=True,
        encoding="ascii",
        timeout=10,
    )
    data = json.loads(result.stdout)
    term = data["vocabulary"]["term-bayesian-surprise"]
    assert term["definitions"] == {"primary": None, "secondary": None}
    assert "CC BY 4.0" in data["attribution"]
    assert "scientific dependency" in data["scope"]
    assert "Lean elaboration" in data["analysis_boundary"]
    assert data["trace_sha256"] == _pin()
    assert data["illustrations"] == {} and data["joint_policy"] is None
    assert data["experiment_scope"] is None
    assert data == _read(term="term-bayesian-surprise")


@pytest.mark.parametrize("encoding", ["ascii", "cp1252"])
def test_redirected_cli_preserves_unicode_lean_statements(encoding):
    # Isolated Python ignores PYTHONIOENCODING. Exercise strict streams directly.
    with (
        io.TextIOWrapper(io.BytesIO(), encoding=encoding, write_through=True) as output,
        redirect_stdout(output),
    ):
        reader.main([str(EXPORT), "--expect-sha256", _pin(), "--declaration", SHARED])
        raw = output.buffer.getvalue()
    assert raw.isascii()
    data = json.loads(raw)
    assert "→" in data["declarations"][SHARED]["statement"]
    assert data == _read(declaration=SHARED)


@pytest.mark.parametrize(
    "term, metric, gap",
    [
        ("term-variational-free-energy", "VFE", OBSERVED),
        ("term-expected-free-energy", "EFE", "FEP.StateResolution.predictive_gap"),
        ("term-generalized-free-energy", "GFE", "FEP.StateResolution.generalized_gap"),
    ],
)
def test_forward_keeps_exact_statements_context_and_eight_examples(term, metric, gap):
    trace, exchange = _documents(EXPORT)
    result = _read(term=term)
    link = trace["policy"]["links"][term]
    assert result["vocabulary"] == {term: exchange["terms"][term]}
    assert result["links"] == {term: link}
    assert result["declarations"] == {
        n: trace["declarations"][n] for n in link["declarations"]
    }
    assert result["declarations"][gap]["namespace_variable_context"]
    assert result["convention"] == exchange["convention"]
    assert "one policy and one future step" in result["experiment_scope"]
    examples = exchange["examples"]
    assert len(examples) == 8
    assert result["illustrations"] == {
        metric: {
            "declaration": gap,
            "coarse_minus_fine": {
                key: row["costs"]["coarse_minus_fine"][metric]
                for key, row in examples.items()
            },
        }
    }
    assert result["joint_policy"] == (
        trace["joint_policy"] if metric == "GFE" else None
    )


def test_joint_comparison_keeps_the_fep_interpretation_on_reverse_lookup():
    data = _read(declaration=JOINT)
    assert list(data["declarations"]) == [JOINT]
    assert data["illustrations"] == {}
    assert data["joint_policy"] == {
        "theorem": JOINT,
        "trial": "partition-mismatch",
        "alternative": "partition-posterior",
        "habit_mass": "3/4",
        "odds_multipliers": {"fine": "1/4", "coarse": "1/2"},
        "optimal_trial_mass": {"fine": "3/7", "coarse": "3/5"},
    }
    scope = data["experiment_scope"]
    assert "two-policy comparison adds a habit supplied by FEP_Formal" in scope
    assert "reader does not replay the arithmetic" in scope


def test_reverse_returns_all_links_and_just_the_requested_statement():
    result = _read(declaration=SHARED)
    assert set(result["links"]) == {
        "term-bayesian-inference",
        "term-likelihood",
        "term-posterior",
    }
    assert result["vocabulary"].keys() == result["links"].keys()
    assert list(result["declarations"]) == [SHARED]
    assert list(result["owners_sha256"]) == ["src/fep_formal/formal/decision_risk.lean"]
    assert result["gnn_labels"] == {
        "LikelihoodMapping": "term-likelihood",
        "LikelihoodMatrix": "term-likelihood",
    }
    assert (
        _read(declaration=OBSERVED)["illustrations"]["VFE"]["declaration"] == OBSERVED
    )


@pytest.mark.parametrize(
    "label, status, target",
    [
        ("ExpectedFreeEnergy", "linked", "term-expected-free-energy"),
        ("LikelihoodMatrix", "linked", "term-likelihood"),
        ("ExpectedFreeEnergyPerPolicy", "unresolved", None),
        ("ActionFactor1", "unresolved", None),
        ("GeneralizedFreeEnergy", "absent", None),
        ("Action", "outside-selection", "term-action"),
    ],
)
def test_exact_gnn_outcomes(label, status, target):
    data = _read(label=label)
    assert data["gnn_match"] == {"label": label, "status": status, "term_id": target}
    assert data["gnn_labels"] == {label: target or status}
    if status == "linked":
        assert data["declarations"] == _read(term=target)["declarations"]
    else:
        assert data["links"] == data["vocabulary"] == data["declarations"] == {}
        assert data["illustrations"] == data["owners_sha256"] == {}


@pytest.mark.parametrize(
    "selector",
    [
        {},
        {"term": "term-risk", "label": "Prior"},
        {"term": "Action"},
        {"term": "term-action"},
        {"declaration": "observed_gap"},
        {"label": ""},
        {"label": "expectedfreeenergy"},
        {"label": "GeneralizedFreeEnergy "},
        {"label": "term-risk"},
        {"label": "ExpectedFreeEnergx"},
    ],
)
def test_selectors_do_not_fall_back_to_other_namespaces(selector):
    with pytest.raises(ValueError, match="choose one|unknown"):
        _read(**selector)


def test_cli_requires_the_pin_and_exactly_one_valid_selector(capsys):
    pin = ["--expect-sha256", _pin()]
    for args in [
        ["--term", "term-risk"],
        pin,
        [*pin, "--term", "term-risk", "--label", "Prior"],
        [*pin, "--term", "term-risk", "--term", "term-prior"],
        [*pin, *pin, "--label", "Prior"],
        [*pin, "--label", "Typo"],
        [*pin, "--decl", SHARED],
    ]:
        with pytest.raises(SystemExit) as error:
            reader.main([str(EXPORT), *args])
        assert error.value.code == 2
        captured = capsys.readouterr()
        assert not captured.out and "error:" in captured.err
    reader.main([str(EXPORT), *pin, "--declaration", SHARED])
    assert json.loads(capsys.readouterr().out) == _read(declaration=SHARED)
    reader.main([str(EXPORT), *pin, "--label", "Action"])
    assert json.loads(capsys.readouterr().out) == _read(label="Action")


def test_entire_bytes_checked_before_use_and_again_on_every_call(pair):
    reader.read_trace(pair, expect_sha256=_pin(), label="Prior")
    path = pair / EXCHANGE
    path.write_bytes(path.read_bytes() + b" ")
    with pytest.raises(ValueError, match="formal-exchange.json SHA-256 mismatch"):
        reader.read_trace(pair, expect_sha256=_pin(), label="Prior")
    (pair / TRACE).write_bytes(b"not JSON")
    with pytest.raises(ValueError, match="ontology-trace.json SHA-256 mismatch"):
        reader.read_trace(pair, expect_sha256=_pin(), label="Prior")
    with pytest.raises(ValueError, match="64 lowercase hex"):
        reader.read_trace(pair, expect_sha256="short", label="Prior")


@pytest.mark.parametrize("name", [TRACE, EXCHANGE])
def test_reject_symlinked_exports(pair, name):
    path = pair / name
    path.unlink()
    try:
        path.symlink_to(EXPORT / name)
    except OSError as error:
        if (
            isinstance(error, PermissionError)
            or getattr(error, "winerror", None) == 1314
        ):
            pytest.skip("creating symlinks requires additional privileges")
        raise
    with pytest.raises(ValueError, match="regular file"):
        reader.read_trace(pair, expect_sha256=_pin(), term="term-risk")


@pytest.mark.parametrize("name", [TRACE, EXCHANGE])
def test_reject_oversized_exports(pair, name):
    (pair / name).write_bytes(b" " * (reader.MAX_BYTES + 1))
    with pytest.raises(ValueError, match="exceeds"):
        reader.read_trace(pair, expect_sha256=_pin(), term="term-risk")


@pytest.mark.parametrize("name", [TRACE, EXCHANGE])
@pytest.mark.parametrize(
    "bad", [b'{"x":1,"x":2}', b"NaN", b"Infinity", b"-Infinity", b"1e9999"]
)
def test_strict_json_even_in_nested_data_with_matching_pins(pair, name, bad):
    raw = b'{"nested":' + bad + b"}"
    reason = "duplicate JSON key|JSON integer"
    if name == EXCHANGE:
        trace = json.loads((pair / TRACE).read_bytes())
        _reject(pair, trace, reason, raw)
    else:
        (pair / name).write_bytes(raw)
        digest = sha256(raw).hexdigest()
        with pytest.raises(ValueError, match=reason):
            reader.read_trace(pair, expect_sha256=digest, term="term-risk")


@pytest.mark.parametrize("change", ["witnesses", "context", "statement"])
def test_reviewed_bindings_catch_swaps_with_the_same_declaration_union(pair, change):
    trace = json.loads((pair / TRACE).read_bytes())
    rows, links = trace["declarations"], trace["policy"]["links"]
    if change == "witnesses":
        a, b = links["term-variational-free-energy"], links["term-expected-free-energy"]
        a["declarations"], b["declarations"] = b["declarations"], a["declarations"]
    elif change == "context":
        key = "namespace_variable_context"
        rows[SHARED][key], rows[OBSERVED][key] = rows[OBSERVED][key], rows[SHARED][key]
    else:
        row = rows[OBSERVED]
        row["statement"] += " changed"
        row["statement_sha256"] = sha256(row["statement"].encode()).hexdigest()
    _reject(pair, trace, "bindings SHA-256 mismatch")


@pytest.mark.parametrize(
    "path",
    [
        "/tmp/x.lean",
        "../x.lean",
        "src/fep_formal/formal/../x.lean",
        "src/fep_formal/formal/x.py",
        "src/fep_formal/catalogue/bodies/x.lean",
        "src/fep_formal/unreviewed/x.lean",
        "src/fep_formal/formal/x.lean\n",
        r"C:\x.lean",
    ],
)
def test_owner_paths_are_canonical_repository_references(pair, path):
    trace = json.loads((pair / TRACE).read_bytes())
    rows, owners = trace["declarations"], trace["owners_sha256"]
    original = rows[SHARED]["source_owner"]
    for row in rows.values():
        if row["source_owner"] == original:
            row["source_owner"] = path
    owners[path] = owners.pop(original)
    _reject(pair, trace, "owner path")


def test_topic_literal_coordinates_are_distinct_from_lean_file_lines(pair):
    trace, exchange = _documents(pair)
    statement = trace["declarations"][OBSERVED]
    owner = "src/fep_formal/catalogue/bodies/example.py"
    trace["owners_sha256"][owner] = "0" * 64
    statement["source_owner"] = owner
    statement["line_coordinate_kind"] = "canonical_topic_body_literal"
    pin = _repin(pair, trace, exchange)
    result = reader.read_trace(pair, expect_sha256=pin, declaration=OBSERVED)
    assert result["declarations"][OBSERVED] == statement
    statement["line_coordinate_kind"] = "formal_resource_file"
    _reject(pair, trace, "source coordinate", exchange)


@pytest.mark.parametrize(
    "change, reason",
    [
        ("missing", "declaration selection"),
        ("extra", "declaration selection"),
        ("statement", "statement SHA-256"),
        ("line", "source coordinate"),
        ("unsafe-line", "source coordinate"),
        ("owner", "owner coverage"),
        ("hash", "owner coverage"),
        ("illustration", "example references"),
        ("joint", "example references"),
    ],
)
def test_trace_internal_references(pair, change, reason):
    trace = json.loads((pair / TRACE).read_bytes())
    rows, owners = trace["declarations"], trace["owners_sha256"]
    if change == "missing":
        del rows[SHARED]
    elif change == "extra":
        rows["FEP.Extra.example"] = rows[SHARED]
    elif change == "statement":
        rows[SHARED]["statement_sha256"] = "0" * 64
    elif change == "line":
        rows[SHARED]["source_line"] = True
    elif change == "unsafe-line":
        rows[SHARED]["source_line"] = 2**53
    elif change == "owner":
        del owners[rows[SHARED]["source_owner"]]
    elif change == "hash":
        owners[rows[SHARED]["source_owner"]] = "?"
    elif change == "illustration":
        trace["illustrations"]["EFE"] = OBSERVED
    else:
        trace["joint_policy"]["trial"] = "unknown"
    _reject(pair, trace, reason)


@pytest.mark.parametrize(
    "change, reason",
    [
        ("id", "term selection"),
        ("status", "published term"),
        ("label", "published term"),
        ("revision", "provenance"),
        ("absent", "GNN binding"),
        ("unresolved", "GNN binding"),
        ("target", "GNN binding"),
        ("declarations", "GNN declaration counts"),
        ("resolved", "GNN declaration counts"),
        ("release", "provenance"),
        ("owners", "exchange owners"),
    ],
)
def test_cross_file_joins_with_a_new_exchange_pin(pair, change, reason):
    trace, exchange = _documents(pair)
    terms, gnn = exchange["terms"], exchange["gnn"]
    if change == "id":
        terms["term-typo"] = terms.pop("term-risk")
    elif change == "status":
        terms["term-risk"]["status"] = "retired"
    elif change == "label":
        terms["term-risk"]["term"] = "risk"
    elif change == "revision":
        gnn["revision"] = "0" * 40
    elif change == "absent":
        gnn["declared"]["GeneralizedFreeEnergy"] = None
    elif change == "unresolved":
        del gnn["declared"]["ExpectedFreeEnergyPerPolicy"]
    elif change == "target":
        gnn["declared"]["LikelihoodMatrix"] = "term-prior"
    elif change == "declarations":
        del gnn["declared"]["ActionFactor1"]
    elif change == "resolved":
        gnn["declared"]["Action"] = None
    elif change == "release":
        exchange["release"]["label"] = " "
    else:
        del exchange["owners_sha256"]["ontology.toml"]
    _reject(pair, trace, reason, exchange)


@pytest.mark.parametrize("date", ["unknown", "20230525", "2025-02-29", "2025-W01-3"])
def test_repinned_release_requires_a_calendar_date(pair, date):
    trace, exchange = _documents(pair)
    exchange["release"]["date"] = date
    _reject(pair, trace, "provenance", exchange)


@pytest.mark.parametrize("aliases", [[], ["Z", "A"]])
def test_repinned_pair_keeps_nullable_and_empty_definitions_and_alias_order(
    pair, aliases
):
    trace, exchange = _documents(pair)
    term = exchange["terms"]["term-risk"]
    term["definitions"] = {"primary": "", "secondary": None}
    term["aliases"] = aliases
    pin = _repin(pair, trace, exchange)
    data = reader.read_trace(pair, expect_sha256=pin, term="term-risk")
    assert data["vocabulary"] == {"term-risk": term}


@pytest.mark.parametrize(
    "field, value",
    [
        ("definitions", {"primary": None}),
        ("definitions", {"primary": False, "secondary": None}),
        ("aliases", "risk"),
        ("aliases", [" "]),
        ("aliases", [None]),
        ("aliases", ["Z", "A", "Z"]),
        ("topics", []),
        ("topics", [""]),
        ("topics", ["fep-021", "fep-021"]),
        ("topics", [1]),
        ("topics", ["fep-21"]),
        ("topics", ["fep-021\n"]),
        ("declarations", ["unqualified"]),
        ("declarations", [OBSERVED + "\n"]),
        ("role", "equivalence"),
        ("declarations", [None]),
    ],
)
def test_repinned_vocabulary_and_link_shapes(pair, field, value):
    trace, exchange = _documents(pair)
    term = exchange["terms"]["term-risk"]
    link = trace["policy"]["links"]["term-risk"]
    row = term if field in term else link
    row[field] = value
    _reject(pair, trace, "definitions|published term", exchange)


@pytest.mark.parametrize(
    "change, reason",
    [
        ("unbacked", "example references"),
        ("unrelated", "example references"),
        ("reversed", "example references"),
        ("other_case", "example references"),
        ("extra", "joint policy"),
        ("habit", "habit_mass"),
        ("odds", "odds_multipliers"),
        ("mass", "optimal_trial_mass"),
        ("renamed", "example references"),
        ("convention", "experiment convention"),
    ],
)
def test_repinned_experiment_references_and_shapes(pair, change, reason):
    trace, exchange = _documents(pair)
    choice, cases = trace["joint_policy"], exchange["examples"]
    if change == "unbacked":
        del trace["declarations"][JOINT]
        for link in trace["policy"]["links"].values():
            if JOINT in link["declarations"]:
                link["declarations"].remove(JOINT)
    elif change == "unrelated":
        choice["theorem"] = SHARED
    elif change == "reversed":
        choice["trial"], choice["alternative"] = choice["alternative"], choice["trial"]
    elif change == "other_case":
        choice["trial"] = "overlap-blind"
    elif change == "extra":
        choice["extra"] = True
    elif change == "habit":
        choice["habit_mass"] = 1
    elif change == "odds":
        del choice["odds_multipliers"]["fine"]
    elif change == "mass":
        choice["optimal_trial_mass"]["coarse"] = None
    elif change == "renamed":
        cases["different"] = cases.pop("null-cell")
    else:
        exchange["convention"]["future_steps"] = True
    _reject(pair, trace, reason, exchange)


@pytest.mark.parametrize(
    "field, value",
    [
        ("denominator", True),
        ("denominator", 0),
        ("denominator", 1_000_001),
        ("ratio", 1),
        ("ratio", "0"),
        ("ratio", "1/0"),
        ("ratio", "1/1"),
        ("ratio", "1.5"),
        ("ratio", "2" * 7401),
        ("extra", "1"),
    ],
)
def test_repinned_log_certificate_shape(pair, field, value):
    trace, exchange = _documents(pair)
    changes = exchange["examples"]["null-cell"]["costs"]["coarse_minus_fine"]
    changes["VFE"][field] = value
    _reject(pair, trace, "certificate", exchange)


@pytest.mark.parametrize(
    "path, value, reason",
    [
        (("inputs",), None, "experiment inputs"),
        (("inputs", "joint"), [], "mass vector"),
        (("inputs", "prediction"), ["1"], "state dimensions"),
        (("inputs", "recognition"), ["1/02", "1"], "mass vector"),
        (("inputs", "preference"), ["1", "0"], "zero preference"),
        (("inputs", "candidate"), ["1"] * 17, "mass vector"),
        (("inputs", "candidate"), ["1/" + "2" * 15, "1"], "mass vector"),
        (("inputs", "grouping"), [["1"], ["0"]], "grouping dimensions"),
        (("inputs", "channel"), [["0", "1"]], "channel dimensions"),
        (("posterior_gain", "reports"), False, "report count"),
        (("posterior_gain", "reports"), [], "report count"),
        (("posterior_gain", "reports", 0), {}, "report fields"),
        (("posterior_gain", "reports", 0, "mass"), "0.5", "report mass"),
        (("posterior_gain", "reports", 0, "posterior"), None, "null posterior"),
        (("posterior_gain", "reports", 1, "posterior"), ["1", "0"], "null posterior"),
        (("posterior_gain", "reports", 0, "posterior"), ["1"], "posterior dimensions"),
    ],
)
def test_repinned_trial_checks_axes_and_null_convention(pair, path, value, reason):
    trace, exchange = _documents(pair)
    node = exchange["examples"]["null-cell"]
    for field in path[:-1]:
        node = node[field]
    node[path[-1]] = value
    _reject(pair, trace, reason, exchange)


def test_structural_lookup_is_separate_from_probability_replay(pair):
    trace, exchange = _documents(pair)
    case = exchange["examples"]["null-cell"]
    case["inputs"]["recognition"] = ["1", "1"]
    pin = _repin(pair, trace, exchange)
    data = reader.read_trace(pair, expect_sha256=pin, term="term-risk")
    assert data["selector"] == "term-risk"
