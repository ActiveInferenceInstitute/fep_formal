"""Independent ontology, statement, and exact finite-model checks."""

from __future__ import annotations

import copy
import hashlib
import json
import math
import subprocess
import sys
from decimal import Inexact, localcontext
from fractions import Fraction as Q
from html import escape
from importlib import import_module
from itertools import permutations
from pathlib import Path

import pytest

from fep_formal import cli
from fep_formal.catalogue.generation import fep_all_projection_path
from fep_formal.formal import formal_projection_pairs
from fep_formal.methods import (
    PositioningError,
    build_mathematical_positioning,
    inspect_ontology,
    probes,
)
from fep_formal.methods.model import (
    _input_paths,
    _ontology_exchange,
    _ontology_index,
    _source_paths,
    load_yaml,
)
from fep_formal.methods.visualization import build_visual_model, render_html
from fep_formal.verification import formalism_audit
from tests import test_ontology_reader as reader
from tests._support.resolution_review import RESOLUTION_OWNERS
from tests.test_formalism_audit import LEAN_VERSION, _complete_axiom_stdout

replay = import_module("specs.ontology-bridge.replay")
ROOT = Path(__file__).resolve().parents[1]
reader_roots = reader.roots


@pytest.fixture(scope="module")
def model():
    return build_mathematical_positioning(ROOT)


@pytest.fixture(scope="module")
def exchange():
    return json.loads((ROOT / replay.FIXTURE).read_bytes())


def test_term_query_uses_exact_stable_ids_and_scoped_statements(model, exchange):
    original = model.as_dict()
    index = inspect_ontology(model)
    assert index["vocabulary"] == exchange["terms"]
    assert (
        "10.5281/zenodo.7972289" in index["attribution"]
        and "CC BY 4.0" in index["attribution"]
    )
    assert index["links"].keys() == exchange["terms"].keys()
    names = {n for row in index["links"].values() for n in row["declarations"]}
    assert names >= RESOLUTION_OWNERS.keys()
    assert len(names) == index["declaration_count"]
    assert all(n in original["theorem_analysis"]["declarations"] for n in names)
    for name in ("term-expected-free-energy", "ExpectedFreeEnergy"):
        assert set(inspect_ontology(model, name)["links"]) == {
            "term-expected-free-energy"
        }
    gain = "FEPComposed.FinitePolicyAction.fep041_expectedInformationGain_eq_epistemicValue"
    assert set(inspect_ontology(model, gain)["links"]) == {
        "term-prior",
        "term-epistemic-value",
    }
    assert "term-epistemic-value" in inspect_ontology(model, "fep-041")["links"]
    assert "term-variational-free-energy" in inspect_ontology(model, "fep-002")["links"]
    assert set(inspect_ontology(model, "fep-156")["links"]) == {
        "term-action-planning",
        "term-policy",
        "term-policy-posterior",
        "term-policy-prior",
        "term-policy-selection",
        "term-prior",
        "term-generalized-free-energy",
    }
    assert set(
        inspect_ontology(model, "FEP.GeneralizedInference.total_gap")["links"]
    ) == {"term-generalized-free-energy", "term-policy"}
    assert set(
        inspect_ontology(model, "FEP.GeneralizedInference.grouped_total_gap")["links"]
    ) == {"term-generalized-free-energy", "term-policy"}
    assert set(
        inspect_ontology(model, "FEP.GeneralizedInference.policyTilt_pos_iff")["links"]
    ) == {"term-policy", "term-policy-prior", "term-prior"}
    for invalid in ("expectedfreeenergy", "fep-000", "observed_gap", "Risk", ""):
        with pytest.raises(PositioningError, match="unknown ontology selector"):
            inspect_ontology(model, invalid)
    index["links"].clear()
    assert model.as_dict() == original


def test_preserves_nonmatches_and_does_not_invent_scientific_edges(model):
    index = inspect_ontology(model)
    for label, status in (
        ("ExpectedFreeEnergyPerPolicy", "unresolved"),
        ("GeneralizedFreeEnergy", "absent"),
    ):
        record = inspect_ontology(model, label)
        assert record["gnn_labels"] == {label: status}
        assert record["links"] == {}
        assert record["declaration_count"] == 0
        assert record["vocabulary"] == {}
    assert "term-generalized-free-energy" in index["links"]
    assert all(
        key not in index["links"]
        for edge in model.as_dict()["authored_relations"]["edges"]
        for key in (edge["source"], edge["target"])
    )


def test_cli_reads_the_published_term_without_a_sibling(monkeypatch, capsys):
    monkeypatch.delenv("FEP_FORMAL_PROJECT_ROOT", raising=False)
    assert cli.main(["methods", "ontology", "term-ambiguity"]) == 0
    data = json.loads(capsys.readouterr().out)
    assert data["result"]["links"]["term-ambiguity"]["role"] == "convention"
    assert cli.main(["methods", "ontology", "Ambiguity"]) == 1
    assert json.loads(capsys.readouterr().out)["status"] == "error"


def test_installed_experiments_preserve_axes_nulls_and_exact_values(model, exchange):
    index = inspect_ontology(model)
    checked = index["experiments"]
    assert checked["verified_products"] == 112
    assert checked["cases"].keys() == replay.CASES
    for name, source in exchange["examples"].items():
        result = inspect_ontology(model, example=name)
        assert result["example"] == name
        assert result["convention"] == exchange["convention"]
        assert result["exchange_sha256"] == index["exchange_sha256"]
        assert result["calculation"] == checked["cases"][name]
        assert all(result["calculation"][k] == v for k, v in source.items())
        if name in {"partition-mismatch", "partition-posterior"}:
            assert result["joint_policy"]["optimal_trial_mass"] == {
                "fine": "3/7",
                "coarse": "3/5",
            }
        else:
            assert result["joint_policy"] is None
    assert "experiments" not in inspect_ontology(model, "term-surprise")
    empty = checked["cases"]["null-cell"]["derived"]
    assert empty["bayes_reverse"] == [["1", "0"], None]
    assert empty["coarse_sensor"] == [["1", "0"], None]
    assert empty["posterior"] == ["0", "1"] and empty["evidence"] == "1/3"
    x = checked["cases"]["overlap-asymmetric"]["derived"]
    assert x["coarse_prediction"] == ["3/8", "5/8"]
    assert x["coarse_sensor"] == [["1/3", "2/3", "0"], ["0", "7/15", "8/15"]]
    assert x["bayes_reverse"] == [["2/3", "1/3", "0"], ["0", "1/5", "4/5"]]
    assert x["fine_candidate"] == ["1/6", "7/30", "3/5"]
    assert x["predicted_reports"] == ["1/8", "13/24", "1/3"]
    assert x["candidate_reports"] == ["1/12", "31/60", "2/5"]
    with pytest.raises(PositioningError, match="unknown ontology example"):
        inspect_ontology(model, example="OVERLAP-ASYMMETRIC")
    with pytest.raises(PositioningError, match="selector or an example"):
        inspect_ontology(model, "term-ambiguity", example="null-cell")


def test_installed_experiment_cli(monkeypatch, capsys):
    monkeypatch.delenv("FEP_FORMAL_PROJECT_ROOT", raising=False)
    assert cli.main(["methods", "ontology", "--example", "null-cell"]) == 0
    sample = json.loads(capsys.readouterr().out)["result"]
    assert sample["calculation"]["posterior_gain"]["reports"][1] == {
        "mass": "0",
        "posterior": None,
    }
    assert cli.main(["methods", "ontology", "--example", "no-such-example"]) == 1
    assert json.loads(capsys.readouterr().out)["status"] == "error"
    with pytest.raises(SystemExit) as error:
        cli.main(["methods", "ontology", "term-risk", "--example", "null-cell"])
    assert error.value.code == 2


@pytest.mark.parametrize(
    "case", ["roster", "future", "difference", "probability", "posterior", "sign"]
)
def test_experiments_are_checked_even_after_recomputing_file_digest(exchange, case):
    raw = copy.deepcopy(exchange)
    sample = raw["examples"]["partition-mismatch"]
    if case == "roster":
        raw["examples"].pop("partition-mismatch")
    elif case == "future":
        raw["convention"]["future_steps"] = True
    elif case == "difference":
        raw["convention"]["difference"] = "fine-minus-coarse"
    elif case == "probability":
        sample["inputs"]["prediction"][1] = "1/8"
    elif case == "posterior":
        raw["examples"]["null-cell"]["posterior_gain"]["reports"][1]["posterior"] = [
            "0",
            "1",
        ]
    else:
        change = sample["costs"]["coarse_minus_fine"]["GFE"]
        change["ratio"] = str(1 / Q(change["ratio"]))
    data = json.dumps(raw).encode()
    policy = load_yaml(ROOT / "specs/ontology-bridge/links.yaml")
    policy["exchange_sha256"] = hashlib.sha256(data).hexdigest()
    with pytest.raises(PositioningError, match="invalid ontology experiment"):
        _ontology_exchange(policy, data)


def test_prior_grid_and_display_have_exact_pivots_and_no_ambient_rounding(model):
    source = model.as_dict()
    view = build_visual_model(source)
    resolved = view["ontology"]["experiments"]
    grid = resolved["prior_grid"]
    assert len(grid) == 61
    for i, row in enumerate(grid):
        h = Q(i, 60)
        assert Q(row["habit"]) == h
        for level, k in (("fine", 4), ("coarse", 2)):
            expected = h / (h + k * (1 - h))
            assert Q(row[level]) == expected
            assert row[level + "_mode"] == (
                "Tie"
                if expected * 2 == 1
                else "Mismatch"
                if expected * 2 > 1
                else "Posterior"
            )
    assert grid[45]["fine"] == "3/7" and grid[45]["coarse"] == "3/5"
    assert grid[40]["coarse_mode"] == grid[48]["fine_mode"] == "Tie"
    assert grid[0]["fine"] == "0" and grid[-1]["coarse"] == "1"
    html = render_html(view).decode()
    assert html.count('class="resolution-case"') == 8
    assert html.count('id="resolution-habit"') == 1
    assert 'id="ontology-controls" hidden' in html
    assert 'id="ontology-data"' not in html  # No files beside an isolated view.
    assert 'id="resolution-select" class="controls" hidden' in html
    assert 'id="resolution-slider" hidden' in html
    assert html.count("<td data-percent=") == 122
    assert html.count("Compare the four probability laws") == 8
    assert "<td>1/6, 7/30, 3/5</td><td>1/4, 3/4</td>" in html
    for name, case in resolved["cases"].items():
        assert html.count(f'id="example-{name}"') == 1
        rows = case["display"]["scores"]
        assert [s["name"] for s in rows] == ["VFE", "EFE", "GFE"]
        for s in rows:
            exact = case["costs"]["coarse_minus_fine"][s["name"]]
            delta = math.log(float(Q(exact["ratio"]))) / exact["denominator"]
            assert abs(delta - float(s["change"])) <= 0.00005
            assert abs(float(s["bar_percent"]) * 3 / 100 - abs(delta)) <= 0.000002
            assert s["direction"] == (
                "equal" if delta == 0 else "lower" if delta < 0 else "higher"
            )
    assert "prior_grid" not in source["ontology"]["experiments"]
    with localcontext() as ctx:
        ctx.prec = 3
        ctx.traps[Inexact] = True
        assert build_visual_model(source)["ontology"] == view["ontology"]


def test_map_refuses_missing_case_or_out_of_scale_change(model):
    data = model.as_dict()
    cases = data["ontology"]["experiments"]["cases"]
    cases["partition-mismatch"]["costs"]["coarse_minus_fine"]["EFE"] = {
        "ratio": "16",
        "denominator": 1,
    }
    with pytest.raises(ValueError, match="shared chart scale"):
        build_visual_model(data)
    del cases["partition-mismatch"]
    with pytest.raises(ValueError, match="unexpected ontology experiment"):
        build_visual_model(data)


def test_visual_index_has_exact_statements_and_valid_topic_links(model):
    data = model.as_dict()
    view = build_visual_model(data)
    html = render_html(view).decode()
    assert html.count('id="ontology"') == 1
    assert 'id="ontology-query"' in html and 'href="#ontology"' in html
    assert "<code>GeneralizedFreeEnergy</code> · absent" in html
    assert (
        "<code>Action</code> · <code>term-action</code> · outside the selected terms"
        in html
    )
    assert "<code>ExpectedFreeEnergyPerPolicy</code> · unresolved" in html
    assert 'list="ontology-gnn"' in html
    for label, target in data["ontology"]["gnn_labels"].items():
        assert f'<option value="{escape(label)}" label="{escape(target)}">' in html
    for key, row in data["ontology"]["links"].items():
        assert html.count(f'id="{key}"') == 1
        assert escape(row["scope"]) in html
        assert f'href="#{key}"' in html
        for text in data["ontology"]["vocabulary"][key]["definitions"].values():
            assert escape(text or "No definition supplied") in html
        for name in row["declarations"]:
            record = data["theorem_analysis"]["declarations"][name]
            assert escape(name) in html and escape(record["statement"]) in html
        for topic in row["topics"]:
            assert f'href="#{topic}"' in html and f'id="{topic}"' in html
    assert view["relations"] == data["authored_relations"]["edges"]


@pytest.mark.parametrize(
    "field, change",
    [
        ("topics", ["fep-999"]),
        ("declarations", ["FEP.StateResolution.missing"]),
        ("declarations", ["FEP.StateResolution.observed_gap"] * 2),
        ("role", "equivalent"),
        ("scope", " "),
    ],
)
def test_link_contract_rejects_malformed_entries(model, field, change):
    data = model.as_dict()
    policy = load_yaml(ROOT / "specs/ontology-bridge/links.yaml")
    policy["links"]["term-ambiguity"][field] = change
    with pytest.raises(PositioningError):
        _ontology_index(
            policy,
            {t["id"] for t in data["topics"]},
            data["theorem_analysis"]["declarations"],
            (ROOT / replay.FIXTURE).read_bytes(),
        )


@pytest.mark.parametrize(
    "field", ["source_owner", "statement", "namespace_variable_context"]
)
def test_source_binding_includes_enclosing_context_and_owner(model, field):
    data = model.as_dict()
    policy = load_yaml(ROOT / "specs/ontology-bridge/links.yaml")
    declarations = data["theorem_analysis"]["declarations"]
    declarations["FEP.StateResolution.observed_gap"][field] = "changed"
    with pytest.raises(PositioningError, match="source owner changed"):
        _ontology_index(
            policy,
            {t["id"] for t in data["topics"]},
            declarations,
            (ROOT / replay.FIXTURE).read_bytes(),
        )


@pytest.mark.parametrize("field", ["topics", "scope", "declarations"])
def test_reassigning_valid_context_between_terms_invalidates_the_review(model, field):
    data = model.as_dict()
    policy = load_yaml(ROOT / "specs/ontology-bridge/links.yaml")
    first = policy["links"]["term-entropy"]
    second = policy["links"]["term-risk"]
    first[field], second[field] = second[field], first[field]
    with pytest.raises(PositioningError, match="ontology assignment"):
        _ontology_index(
            policy,
            {t["id"] for t in data["topics"]},
            data["theorem_analysis"]["declarations"],
            (ROOT / replay.FIXTURE).read_bytes(),
        )


def test_native_probe_is_generated_from_validated_literals(exchange):
    probe = import_module("specs.ontology-bridge.lean_probe")
    case = copy.deepcopy(exchange["examples"]["overlap-asymmetric"])
    source, names = probe.render_case("overlap-asymmetric", case)
    assert len(names) == 13
    assert names[-2] == "OntologyReplay.overlap_asymmetric.futurePenalty"
    assert "futureLoss_pos_iff" in source
    assert "GeneralizedInference.generalized_sub_le_product_bound" in source
    assert "coarseApprox" in source and "fineApprox" in source
    assert "expansion.predictive (cells.predictive prediction) = prediction" in source
    assert all(
        text not in source for text in ("native_decide", "sorry", "axiom ", "admit")
    )
    assert all(
        text in source for text in ("observed ", "predictiveCost ", "generalized ")
    )
    with pytest.raises(ValueError, match="unknown native experiment"):
        probe.render_case("wrong-name", case)
    case["costs"]["coarse"]["GFE"]["ratio"] = "1"
    with pytest.raises(ValueError, match="product mismatch"):
        probe.render_case("overlap-asymmetric", case)
    case["inputs"]["recognition"][0] = "unknown"
    with pytest.raises(ValueError, match="rational"):
        probe.render_case("overlap-asymmetric", case)


def test_rational_optima_cover_every_experiment_and_both_resolutions(exchange):
    optimize = import_module("specs.ontology-bridge.optimize")
    found = {}
    for name, case in exchange["examples"].items():
        x = probes._resolution_inputs(case)
        for level in ("fine", "coarse"):
            p = optimize.problem(x, level)
            w = optimize.solve(p)
            assert 0 <= w.steps <= 64 and 0 <= w.error <= Q(1, 10**12)
            optimize.verify(p, w.law, w.error)
            found[name, level] = w
    assert len(found) == 16
    for level in ("fine", "coarse"):
        assert found["null-cell", level].law == (Q(1), Q(0))
        assert found["revealing-optimum", level] == optimize.Witness(
            (Q(1, 3), Q(2, 3)), Q(0), 1
        )
        assert found["partition-posterior", level] == found["partition-mismatch", level]
        asymmetric = found["overlap-asymmetric", level]
        assert 1 < asymmetric.steps < 64 and asymmetric.error > 0
    # Different prediction laws and sensors give genuinely different problems.
    assert float(found["overlap-asymmetric", "fine"].law[0]) == pytest.approx(
        0.3401968103, abs=1e-9
    )
    assert float(found["overlap-asymmetric", "coarse"].law[0]) == pytest.approx(
        0.5093540873, abs=1e-9
    )


def test_optimal_changes_allow_the_two_laws_to_vary_separately(exchange):
    result = json.loads(
        subprocess.run(
            [sys.executable, "-B", "-m", "specs.ontology-bridge.minima"],
            cwd=ROOT,
            check=True,
            capture_output=True,
            timeout=180,
        ).stdout
    )
    assert result["schema"] == "fep-formal/conditional-gfe-minima/v1"
    assert (
        result["exchange_sha256"]
        == hashlib.sha256((ROOT / replay.FIXTURE).read_bytes()).hexdigest()
    )
    expected = {
        "null-cell": "zero",
        "overlap-asymmetric": "negative",
        "overlap-blind": "zero",
        "overlap-revealing": "positive",
        "partition-mismatch": "negative",
        "partition-posterior": "positive",
        "partition-predictive": "positive",
        "revealing-optimum": "zero",
    }
    assert {
        k: v["optimized_gap"]["sign"] for k, v in result["examples"].items()
    } == expected
    assert set(expected) == set(exchange["examples"])
    for name, row in result["examples"].items():
        source = exchange["examples"][name]
        assert row["fixed_gap"] == source["costs"]["coarse_minus_fine"]["GFE"]
    control = result["additional_control"]
    assert control["source"] == "partition-posterior"
    assert control["recognition"] == ["1/2", "0", "1/2"]
    assert control["fixed_gap"] == {"ratio": "1/4", "denominator": 8}
    assert control["scale"] == 2
    assert control["coarse"] == {"lower": "18", "upper": "18"}
    assert control["optimized_gap"] == {
        "lower": "1800000000000000/1525195821191969",
        "upper": "1800000000000000/1525195821189911",
        "sign": "positive",
    }
    for row in [*result["examples"].values(), control]:
        fine, coarse, gap = (row[key] for key in ("fine", "coarse", "optimized_gap"))
        lo, hi = Q(gap["lower"]), Q(gap["upper"])
        assert lo == Q(coarse["lower"]) / Q(fine["upper"])
        assert hi == Q(coarse["upper"]) / Q(fine["lower"])
        # log(hi / lo) ≤ hi / lo - 1. No floating point tolerance.
        assert 0 <= hi / lo - 1 <= Q(2 * row["scale"], 10**12)
        if gap["sign"] == "zero":
            assert lo == hi == 1
        elif gap["sign"] == "positive":
            assert 1 < lo <= hi
        else:
            assert 0 < lo <= hi < 1
    blind = result["examples"]["overlap-blind"]
    assert blind["fixed_gap"] == {"ratio": "4", "denominator": 2}
    assert blind["fine"] == blind["coarse"] == {"lower": "16", "upper": "16"}
    revealing = result["examples"]["overlap-revealing"]
    assert revealing["scale"] == 2
    assert revealing["optimized_gap"] == {
        "lower": "4",
        "upper": "4",
        "sign": "positive",
    }


def _expected_row_witnesses(case):
    # Independently compare r(s) C(s,z) A(s,y) mixtures on the original
    # table. This uses no chosen inverse, pooled kernel or optimizer.
    x = case["inputs"]
    sensor = [tuple(map(Q, row)) for row in x["channel"]]
    cells = list(zip(*x["grouping"], strict=True))
    witnesses = []
    for z, probabilities in enumerate(cells):
        weights = [
            Q(r) * Q(p) for r, p in zip(x["prediction"], probabilities, strict=True)
        ]
        mass = sum(weights)
        if not mass:
            continue
        reports = [
            sum(w * row[j] for w, row in zip(weights, sensor, strict=True))
            for j in range(len(x["preference"]))
        ]
        for i, w in enumerate(weights):
            if w:
                for j, p in enumerate(reports):
                    if sensor[i][j] * mass != p:
                        witnesses.append(
                            {
                                "cell": z,
                                "state": i,
                                "report": j,
                                "fine_mass": str(sensor[i][j]),
                                "pooled_mass": str(p / mass),
                            }
                        )
                        break
    return witnesses


def test_future_loss_uses_only_occupied_sensor_rows(exchange):
    result = json.loads(
        subprocess.run(
            [sys.executable, "-B", "-m", "specs.ontology-bridge.thresholds"],
            cwd=ROOT,
            check=True,
            capture_output=True,
            timeout=180,
        ).stdout
    )
    assert result["schema"] == "fep-formal/resolution-thresholds/v1"
    assert (
        result["exchange_sha256"]
        == hashlib.sha256((ROOT / replay.FIXTURE).read_bytes()).hexdigest()
    )
    examples = result["examples"]
    assert examples.keys() == exchange["examples"].keys()
    for name, row in examples.items():
        case = exchange["examples"][name]
        assert row["row_mismatches"] == _expected_row_witnesses(case)
        factor = row["future_loss"]
        lower, upper = Q(factor["lower"]), Q(factor["upper"])
        assert 1 <= lower <= upper
        if row["row_mismatches"]:
            assert lower > 1
        else:
            assert lower == upper == 1
        assert not row["strict_reversal"]
        costs = case["costs"]["coarse_minus_fine"]
        scale = row["scale"]
        for field in ("GFE", "VFE"):
            d = costs[field]["denominator"]
            assert scale % d == 0
            expected = Q(costs[field]["ratio"]) ** (scale // d)
            numerator = Q(row["trial_penalty"]) if field == "GFE" else 1
            assert numerator / Q(row["observed_loss"]) == expected
    assert {name for name, row in examples.items() if not row["row_mismatches"]} == {
        "null-cell",
        "overlap-blind",
        "revealing-optimum",
    }
    balanced = result["balanced_controls"]
    assert [item["width"] for item in balanced] == list(range(2, 9))
    for item in balanced:
        assert item["trial_sign"] == item["optimized_sign"] == "zero"
        assert item["swapped_sign"] == "positive"
        value = item["observed_loss"]
        assert item["future_loss"] == {"lower": value, "upper": value}
        assert Q(item["swapped_future_loss"]["lower"]) > Q(value)
    partition = "partition-posterior"
    blind = "overlap-blind"
    changes = result["recognition_controls"]
    assert set(changes) == {partition, blind}
    for name, row in changes.items():
        assert row["strict_reversal"] and row["scale"] == 8
        assert row["row_mismatches"] == examples[name]["row_mismatches"]
        assert {row["trial_sign"], row["optimized_sign"]} == {"negative", "positive"}
    a, b = changes[partition], changes[blind]
    assert a["recognition"] == ["1/2", "0", "1/2"]
    assert (
        Q(a["trial_penalty"])
        == 4
        < Q(a["observed_loss"])
        == 16
        < Q(a["future_loss"]["lower"])
    )
    assert b["recognition"] == ["3/4", "1/4"]
    assert b["future_loss"] == {"lower": "1", "upper": "1"}
    assert 1 < Q(b["observed_loss"]) == Q(729, 256) < Q(b["trial_penalty"]) == 256


def test_relabeling_a_perfect_sensor_preserves_both_comparisons():
    thresholds = import_module("specs.ontology-bridge.thresholds")

    def reorder(values, order):
        return [values[j] for j in order]

    for swap in (False, True):
        original = thresholds.balanced_control(2, swap=swap)
        baseline = thresholds.compare(original)
        for order in permutations(range(4)):
            case = copy.deepcopy(original)
            inputs = case["inputs"]
            inputs["preference"] = reorder(inputs["preference"], order)
            inputs["channel"] = [reorder(row, order) for row in inputs["channel"]]
            gain = case["posterior_gain"]
            gain["reports"] = reorder(gain["reports"], order)
            result = thresholds.compare(case)
            assert result.penalty_factor == baseline.penalty_factor
            assert result.independent_gap() == baseline.independent_gap()
            assert result.gap() == baseline.gap()
            row = thresholds.thresholds(case)
            assert row["row_mismatches"] == _expected_row_witnesses(case)
            assert row["optimized_sign"] == ("positive" if swap else "zero")


def test_uniform_pooling_requires_preference_preservation():
    thresholds = import_module("specs.ontology-bridge.thresholds")
    for width in range(2, 9):
        case = thresholds.balanced_control(width)
        row = thresholds.thresholds(case)
        factor = str(width ** row["scale"])
        assert row["observed_loss"] == row["trial_penalty"] == factor
        assert row["future_loss"] == {"lower": factor, "upper": factor}
        assert row["trial_sign"] == row["optimized_sign"] == "zero"
        assert not row["strict_reversal"]
        assert len(row["row_mismatches"]) == 2 * width
        result = thresholds.compare(case)
        assert result.penalty_factor == width
        assert result.independent_gap().sign() == "unresolved"
        assert result.gap() == (1, 1)

        # Exchange one preference from each cell. All trial products
        # are unchanged because the trial report law is still uniform.
        prefs = case["inputs"]["preference"]
        prefs[0], prefs[-1] = prefs[-1], prefs[0]
        assert case == thresholds.balanced_control(width, swap=True)
        changed = thresholds.compare(case)
        assert changed.penalty_factor is None
        assert changed.gap() == changed.independent_gap()
        assert changed.gap().sign() == "positive"
        row = thresholds.thresholds(case)
        assert row["trial_sign"] == "zero" and row["optimized_sign"] == "positive"

    with pytest.raises(ValueError, match="Boolean preference"):
        thresholds.balanced_control(2, swap=1)
    for invalid in (True, 1, 2.0, 9):
        with pytest.raises(ValueError, match="cell width"):
            thresholds.balanced_control(invalid)


def test_lossless_pooling_can_still_lose_observed_kl(exchange):
    minima = import_module("specs.ontology-bridge.minima")
    thresholds = import_module("specs.ontology-bridge.thresholds")
    # Within the first cell the two fine states now report the same bit.
    # Recognition still distinguishes them. Both future optima have
    # irrational report odds, but exp(2 * gap) is exactly 1/2.
    case = minima.recognition_control(exchange["examples"]["partition-posterior"])
    case["inputs"]["channel"] = [["1", "0"], ["1", "0"], ["0", "1"]]
    one = {"ratio": "1", "denominator": 1}
    costs = case["costs"]
    costs["components"].update(candidate_information=one, predictive_information=one)
    costs["coarse_minus_fine"].update(EFE=one, GFE={"ratio": "1/2", "denominator": 2})
    for level in ("fine", "coarse"):
        costs[level]["EFE"] = {"ratio": "9/8", "denominator": 2}
    costs["fine"]["GFE"] = {"ratio": "3486784401/262144", "denominator": 8}
    costs["coarse"]["GFE"] = {"ratio": "59049/2048", "denominator": 4}
    case["posterior_gain"] = {
        "reports": [
            {"mass": "1/2", "posterior": ["1/2", "1/2", "0"]},
            {"mass": "1/2", "posterior": ["0", "0", "1"]},
        ],
        "mean_kl": {"ratio": "16", "denominator": 4},
    }

    compared = minima.compare(case)
    band = compared.independent_gap()
    assert band.lower < Q(1, 2) < band.upper
    assert compared.scale == 2 and compared.gap() == (Q(1, 2), Q(1, 2))
    row = thresholds.thresholds(case)
    assert not row["row_mismatches"]
    assert row["future_loss"] == {"lower": "1", "upper": "1"}
    assert row["optimized_sign"] == "negative" and row["observed_loss"] == "2"


def test_blind_recognition_control_keeps_the_future_problem(exchange):
    thresholds = import_module("specs.ontology-bridge.thresholds")
    source = exchange["examples"]["overlap-blind"]
    original = copy.deepcopy(source)
    changed = thresholds.blind_control(source)
    assert source == original
    assert changed["inputs"] == {**original["inputs"], "recognition": ["3/4", "1/4"]}
    assert changed["costs"]["coarse"] == original["costs"]["coarse"]
    assert changed["posterior_gain"] == original["posterior_gain"]
    assert changed["costs"]["coarse_minus_fine"]["GFE"] == {
        "denominator": 8,
        "ratio": "65536/729",
    }
    comparison = thresholds.compare(changed)
    assert comparison.scale == 4 and comparison.gap() == (Q(16, 27), Q(16, 27))
    changed["costs"]["components"]["observed_kl"]["ratio"] = "1"
    with pytest.raises(ValueError, match="product mismatch"):
        thresholds.thresholds(changed)
    with pytest.raises(ValueError):
        thresholds.blind_control(exchange["examples"]["overlap-revealing"])


def test_recognition_control_reverses_the_fixed_sign_without_changing_future(exchange):
    minima = import_module("specs.ontology-bridge.minima")
    source = exchange["examples"]["partition-posterior"]
    original = copy.deepcopy(source)
    changed = minima.recognition_control(source)
    assert source == original
    assert changed["inputs"] == {**source["inputs"], "recognition": ["1/2", "0", "1/2"]}
    assert changed["costs"]["coarse"] == source["costs"]["coarse"]
    assert changed["costs"]["coarse_minus_fine"]["GFE"] == {
        "ratio": "1/4",
        "denominator": 8,
    }
    comparison = minima.compare(changed)
    assert comparison.scale == 2 and comparison.gap().lower > Q(117, 100)
    assert comparison.gap().upper < Q(119, 100)
    assert comparison.gap().sign() == "positive"
    assert comparison.coarse.interval == (Q(18), Q(18))
    changed["costs"]["fine"]["VFE"] = source["costs"]["fine"]["VFE"]
    with pytest.raises(ValueError, match="product mismatch"):
        minima.compare(changed)


def test_minimum_intervals_refuse_to_guess_ties():
    interval = import_module("specs.ontology-bridge.minima").Interval
    eps = Q(1, 10**32)
    assert interval(1 - eps, 1 + eps).sign() == "unresolved"
    assert interval(Q(1), 1 + eps).sign() == "unresolved"
    assert interval(1 - eps, Q(1)).sign() == "unresolved"
    assert interval(1 - 2 * eps, 1 - eps).sign() == "negative"
    assert interval(1 + eps, 1 + 2 * eps).sign() == "positive"
    with pytest.raises(ValueError, match="interval"):
        interval(Q(2), Q(1)).sign()
    with pytest.raises(ValueError, match="interval"):
        interval(Q(0), Q(1)).sign()


def test_rounding_cannot_pass_as_an_exact_optimum(exchange):
    optimize = import_module("specs.ontology-bridge.optimize")
    x = probes._resolution_inputs(exchange["examples"]["overlap-asymmetric"])
    p = optimize.problem(x, "coarse")
    witness = optimize.solve(p)
    with pytest.raises(ValueError, match="spread"):
        optimize.verify(p, witness.law, Q(0))
    with pytest.raises(ValueError, match="spread"):
        optimize.verify(p, p.prediction, optimize.TOLERANCE)
    with pytest.raises(ValueError, match="support"):
        optimize.verify(p, (Q(1), Q(0)), Q(0))
    with pytest.raises(ValueError, match="candidate law"):
        optimize.verify(p, (Q(1), Q(1)), Q(0))
    with pytest.raises(ValueError, match="budget"):
        optimize.verify(p, witness.law, Q(1))
    with pytest.raises(ValueError, match="power budget"):
        optimize.exponents(((Q(1, 65), Q(64, 65)),))
    with pytest.raises(ValueError, match="resolution"):
        optimize.problem(x, "middle")


def test_product_verifier_refuses_inexact_or_unnormalized_problems():
    optimize = import_module("specs.ontology-bridge.optimize")
    fair = (Q(1, 2), Q(1, 2))
    identity = ((Q(1), Q(0)), (Q(0), Q(1)))
    p = optimize.Problem(fair, identity, fair)
    # The displacement is real but smaller than one floating-point ulp.
    delta = Q(1, 10**20)
    near = (fair[0] + delta, fair[1] - delta)
    assert float(near[0]) == float(near[1])
    with pytest.raises(ValueError, match="spread"):
        optimize.verify(p, near, Q(0))
    for bad in (
        p._replace(prediction=(0.5, 0.5)),
        p._replace(preference=(0.5, 0.5)),
        p._replace(prediction=(Q(1), Q(1))),
        p._replace(preference=(Q(-1), Q(2))),
        p._replace(sensor=((1.0, 0.0), identity[1])),
        p._replace(sensor=((Q(0), Q(0)), identity[1])),
        p._replace(sensor=(identity[0],)),
        p._replace(sensor=((Q(1),), identity[1])),
    ):
        with pytest.raises(ValueError, match="normalized rational"):
            optimize.verify(bad, near, Q(0))
    with pytest.raises(ValueError, match="unsupported report"):
        optimize.verify(p._replace(preference=identity[0]), fair, Q(0))
    sparse = optimize.Problem(identity[0], identity, identity[0])
    optimize.verify(sparse, identity[0], Q(0))


def test_portable_exchange_replays_every_example_and_all_checks():
    result = replay.audit()
    assert result["status"] == "ok"
    assert "formalism_audit" not in result
    assert result["live_check"] is None
    assert result["examples"].keys() == replay.CASES
    assert result["verified_products"] == 112
    assert result["joint_policy"]["optimal_trial_mass"] == {
        "fine": "3/7",
        "coarse": "3/5",
    }
    assert result["optimum_improvement"] == {"ratio": "9/8", "denominator": 1}
    blind = result["examples"]["overlap-blind"]
    assert blind["information_gain"]["ratio"] == "1"
    assert blind["coarse_minus_fine"]["GFE"]["ratio"] != "1"


def test_replay_does_not_ignore_a_rejected_audit(tmp_path, capsys):
    path = tmp_path / "audit.json"
    path.write_bytes(b'{"complete":false,"complete":true}')
    assert replay.main(["--formalism-audit", str(path)]) == 1
    output = capsys.readouterr()
    assert not output.out
    assert "duplicate key complete" in json.loads(output.err)["message"]


@pytest.fixture
def replay_checkout(tmp_path):
    """Copy only the actual positioning and formalism inputs, including projections."""
    paths = set(_source_paths(ROOT, _input_paths(ROOT)).values())
    paths.update(ROOT / name for name in formalism_audit._DIGEST_PATHS)
    paths.update(target for _, target in formal_projection_pairs(ROOT))
    paths.add(fep_all_projection_path(ROOT))
    for source in paths:
        target = tmp_path / source.relative_to(ROOT)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source.read_bytes())
    return tmp_path


def _audit_receipt(root, monkeypatch):
    """Simulate only the compiler. Use the actual producer and receipt validator."""
    stdout = _complete_axiom_stdout()
    with monkeypatch.context() as patch:
        patch.setattr(formalism_audit, "find_executable", lambda *_: "/bin/lake")
        patch.setattr(formalism_audit, "_check_mathlib_built", lambda _: (True, ""))
        patch.setattr(
            formalism_audit,
            "_probe_lean_version",
            lambda *_args, **_kwargs: (LEAN_VERSION, ""),
        )
        patch.setattr(
            formalism_audit,
            "run_process_group",
            lambda args, **kw: subprocess.CompletedProcess(args, 0, stdout, ""),
        )
        result = formalism_audit.run_formalism_audit(root)
    assert result.complete, result.failure_reason
    return formalism_audit.write_formalism_audit_receipt(root / "audit.json", result)


@pytest.mark.parametrize(
    "change, restore", [("proof", False), ("proof", True), ("statement", False)]
)
def test_replay_refuses_a_valid_audit_of_another_revision(
    replay_checkout, monkeypatch, change, restore
):
    root = replay_checkout
    source = root / "src/fep_formal/formal/state_resolution.lean"
    projection = root / "lean/FepSketches/state_resolution.lean"
    original = source.read_bytes()
    # Split a rewrite or change the conclusion of the same linked theorem.
    # The compiler output fixture still covers exactly the same names.
    if change == "proof":
        changed = original.replace(
            b"  rw [observed, observed, discarded,",
            b"  rw [observed, observed]\n  rw [discarded,",
            1,
        )
    else:
        changed = original.replace(
            b"-discarded q p C := by", b"-discarded q p C + 0 := by", 1
        )
    assert changed != original

    def install(proof):
        source.write_bytes(proof)
        projection.write_bytes(proof)

    install(changed)
    receipt = _audit_receipt(root, monkeypatch)
    install(original)

    def validate_other_version(path, project):
        assert project == root and source.read_bytes() == original
        install(changed)
        snapshot, errors = formalism_audit._validated_formalism_audit(path, project)
        assert snapshot is not None and not errors
        assert (
            "FEP.StateResolution.observed_gap"
            in snapshot.payload["evidence_declarations"]
        )
        if restore:
            install(original)
        return snapshot, errors

    monkeypatch.setattr(replay, "_validated_formalism_audit", validate_other_version)
    with pytest.raises(ValueError, match="formalism sources changed during replay"):
        replay.audit(root, formalism_audit=receipt)
    assert (root / replay.FIXTURE).read_bytes() == (ROOT / replay.FIXTURE).read_bytes()


@pytest.mark.parametrize(
    "relative",
    ["specs/ontology-bridge/links.yaml", "specs/openai-math-methods/positioning.yaml"],
)
def test_replay_retains_the_validated_input_bytes(
    replay_checkout, monkeypatch, relative
):
    def change_after_validation(root):
        result = build_mathematical_positioning(root)
        path = root / relative
        path.write_bytes(path.read_bytes() + b"\n")
        return result

    monkeypatch.setattr(
        replay, "build_mathematical_positioning", change_after_validation
    )
    with pytest.raises(ValueError, match="owner changed during replay"):
        replay.audit(replay_checkout)


@pytest.mark.parametrize("filename", ["state_resolution.lean", "fep_all.lean"])
def test_replay_rechecks_projection_after_evidence_join(
    replay_checkout, monkeypatch, filename
):
    receipt = _audit_receipt(replay_checkout, monkeypatch)
    projection = replay_checkout / "lean/FepSketches" / filename
    join = replay._linked_evidence

    def change_after_join(index, snapshot):
        evidence = join(index, snapshot)
        # Text mode normalizes both encodings to the very same lines.
        text = projection.read_text(encoding="utf-8")
        newline = "\n" if b"\r\n" in projection.read_bytes() else "\r\n"
        projection.write_text(text, encoding="utf-8", newline=newline)
        assert projection.read_text(encoding="utf-8") == text
        return evidence

    monkeypatch.setattr(replay, "_linked_evidence", change_after_join)
    with pytest.raises(ValueError, match="owner changed during replay"):
        replay.audit(replay_checkout, formalism_audit=receipt)


def test_policy_comparison_requires_common_future_and_the_stated_past_odds(exchange):
    cases = copy.deepcopy(exchange["examples"])
    cases["partition-mismatch"]["inputs"]["preference"].reverse()
    with pytest.raises(ValueError, match="uncontrolled partition"):
        probes._compare_cases(cases)
    cases = copy.deepcopy(exchange["examples"])
    # This leaves the stored gaps unchanged. The comparison must still
    # refuse a different absolute VFE in the supplied experiment.
    cases["partition-mismatch"]["costs"]["fine"]["VFE"]["ratio"] = "4"
    with pytest.raises(ValueError, match="fine policy odds"):
        probes._compare_cases(cases)


@pytest.mark.parametrize(
    "path, value",
    [
        (("inputs", "joint"), ["1/4", "1/4", "1/2"]),
        (("inputs", "recognition"), ["2/4", "0", "1/2"]),
        (("inputs", "prediction"), [0.25, "1/4", "1/2"]),
        (("inputs", "grouping"), [["1/2", "1/2"]] * 2),
        (("inputs", "preference"), ["1", "0", "0"]),
        (("inputs", "channel"), [["1/2", "1/2"]] * 3),
        (("costs", "fine", "VFE", "ratio"), "1"),
        (("costs", "coarse", "GFE", "denominator"), True),
        (("costs", "coarse_minus_fine", "EFE", "denominator"), 1000001),
        (("costs", "components", "state_kl_loss", "ratio"), "1"),
        (("posterior_gain", "reports", 1, "posterior"), ["6/13", "3/13", "4/13"]),
        (("posterior_gain", "mean_kl", "ratio"), "1"),
    ],
)
def test_independent_replay_refuses_bad_inputs_and_products(exchange, path, value):
    case = copy.deepcopy(exchange["examples"]["overlap-asymmetric"])
    node = case
    for key in path[:-1]:
        node = node[key]
    node[path[-1]] = value
    with pytest.raises(ValueError):
        probes._replay_case(case)


def test_independent_replay_rejects_null_output_updates(exchange):
    case = copy.deepcopy(exchange["examples"]["null-cell"])
    case["posterior_gain"]["reports"][1]["posterior"] = ["1", "0"]
    with pytest.raises(ValueError, match="posterior"):
        probes._replay_case(case)


def test_vocabulary_drift_is_not_accepted_as_another_binding(exchange):
    policy = load_yaml(ROOT / "specs/ontology-bridge/links.yaml")

    def review(edit):
        raw = json.dumps(edit).encode()
        policy["exchange_sha256"] = hashlib.sha256(raw).hexdigest()
        _ontology_exchange(policy, raw)

    for name, value in (("GeneralizedFreeEnergy", None), ("ExpectedFreeEnergy", None)):
        edit = copy.deepcopy(exchange)
        edit["gnn"]["declared"][name] = value
        with pytest.raises(PositioningError, match="GNN binding drift"):
            review(edit)
    edit = copy.deepcopy(exchange)
    edit["terms"]["term-risk"]["status"] = "retired"
    with pytest.raises(PositioningError, match="term drift"):
        review(edit)


def test_declared_lexical_matches_do_not_extend_the_proof_selection(model, exchange):
    index = inspect_ontology(model)
    declared = exchange["gnn"]["declared"]
    assert index["gnn_declared_count"] == len(declared) == 64
    assert index["gnn_vocabulary_sha256"] == exchange["gnn"]["vocabulary_sha256"]
    assert index["gnn_labels"] == {
        **{k: v if v is not None else "unresolved" for k, v in declared.items()},
        "GeneralizedFreeEnergy": "absent",
    }
    statuses = {}
    for label, target in index["gnn_labels"].items():
        result = inspect_ontology(model, label)
        linked = target in index["links"]
        status = (
            target
            if target in ("absent", "unresolved")
            else "linked"
            if linked
            else "outside-selection"
        )
        assert result["gnn_match"] == {
            "label": label,
            "status": status,
            "term_id": declared.get(label),
        }
        assert result["gnn_labels"] == {label: target}
        assert (
            set(result["links"])
            == set(result["vocabulary"])
            == ({target} if linked else set())
        )
        statuses[status] = statuses.get(status, 0) + 1
    assert statuses == {
        "linked": 9,
        "outside-selection": 8,
        "unresolved": 47,
        "absent": 1,
    }
    assert inspect_ontology(model, "term-prior")["gnn_match"] is None
    assert inspect_ontology(model, "Action")["declaration_count"] == 0
    with pytest.raises(PositioningError, match="unknown ontology selector"):
        inspect_ontology(model, "action")


def test_expanded_policy_belief_and_free_energy_terms_have_reviewed_links(model):
    index = inspect_ontology(model)
    expanded = {
        "term-action-planning",
        "term-belief-updating",
        "term-free-energy",
        "term-outcome",
        "term-policy-posterior",
        "term-policy-prior",
        "term-policy-selection",
        "term-prediction",
    }
    assert len(index["vocabulary"]) == 27
    assert index["declaration_count"] == 95
    assert expanded <= index["links"].keys()
    known = model.as_dict()["theorem_analysis"]["declarations"]
    for term in sorted(expanded):
        link = index["links"][term]
        assert link["scope"].strip() and link["topics"]
        assert link["declarations"]
        for declaration in link["declarations"]:
            assert declaration in known
    assert inspect_ontology(model, "Action")["links"] == {}
    assert inspect_ontology(model, "term-free-energy")["declaration_count"] == 3


def test_live_check_fails_closed_on_missing_and_symlinked_owners(exchange, tmp_path):
    outsider = tmp_path / "outside"
    outsider.write_text("not a valid pin")
    root = tmp_path / "checkout"
    root.mkdir()
    with pytest.raises(ValueError, match="missing"):
        replay._check_live(root, exchange)
    (root / ".github").mkdir()
    (root / replay.OWNERS[0]).symlink_to(outsider)
    with pytest.raises(ValueError, match="symlink"):
        replay._check_live(root, exchange)
    assert outsider.read_text() == "not a valid pin"


@pytest.mark.parametrize("status", ["draft", "retired"])
def test_live_check_requires_publication_outside_the_link_selection(
    reader_roots, status
):
    _, ontology, _, exchange = reader_roots
    del exchange["terms"]["term-action"]
    assert replay._check_live(ontology, exchange)["resolved"] == 5

    # Rebuild the complete provenance chain so the only discrepancy is the
    # lifecycle of a uniquely resolved term outside the linked selection.
    terms = json.loads((ontology / "ontology.source.json").read_bytes())["terms"]
    action = next(row for row in terms if row["id"] == "term-action")
    action["status"] = status
    source, export, bridge = reader._documents(terms, exchange["gnn"]["declared"])
    bridge["terms"]["Action"]["status"] = status
    releases = json.loads((ontology / "releases.json").read_bytes())
    releases["releases"][0]["artifacts"] = [export["source"], bridge["export"]]
    for name, document in (
        ("ontology.source.json", source),
        ("ontology.json", export),
        (replay._BRIDGE, bridge),
        ("releases.json", releases),
    ):
        reader._write(ontology, name, document)
        exchange["owners_sha256"][name] = reader._digest(document)
    with pytest.raises(ValueError, match="unpublished GNN target: Action"):
        replay._check_live(ontology, exchange)


@pytest.mark.parametrize(
    "side, name",
    [
        ("ontology", "scripts/ontology.py"),
        ("gnn", replay._VOCABULARY),
        ("gnn", "src/gnn/main.py"),
        ("fep", replay.PIN),
        ("fep", "src/fep_formal/new_owner.py"),
    ],
)
def test_live_owners_remain_bound_after_the_join(reader_roots, side, name):
    fep, ontology, gnn, exchange = reader_roots
    bindings = replay._Bindings()
    replay._check_live(
        ontology, exchange, fep_root=fep, gnn_root=gnn, bindings=bindings
    )
    bindings.check()
    path = {"fep": fep, "ontology": ontology, "gnn": gnn}[side] / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(b"changed")
    with pytest.raises(ValueError, match="changed during replay"):
        bindings.check()


def test_reviewed_assignments_and_null_definitions(model, exchange):
    # Check the public assignments separately so a provenance refresh cannot
    # hide a change to any term's witnesses, topics, role or scope.
    assignments = json.dumps(
        inspect_ontology(model)["links"],
        ensure_ascii=False,
        sort_keys=True,
        separators=(",", ":"),
    ).encode()
    assert (
        hashlib.sha256(assignments).hexdigest()
        == "6917de1d6939fad93e6059d963b5de6ccbca9ad578304e1e03fd7ef5db6df184"
    )
    policy = ROOT / "specs/ontology-bridge/links.yaml"
    assert (
        hashlib.sha256(policy.read_bytes()).hexdigest()
        == "19f589dce4b3bf62144d2697921b3757fd6ea498d56e651fce3043a145b3be61"
    )
    row = inspect_ontology(model, "term-bayesian-surprise")
    assert row["vocabulary"] == {
        "term-bayesian-surprise": exchange["terms"]["term-bayesian-surprise"]
    }
    assert row["vocabulary"]["term-bayesian-surprise"]["definitions"] == {
        "primary": None,
        "secondary": None,
    }
    assert row["declaration_count"] == 2
    assert inspect_ontology(model, "LikelihoodMapping")["vocabulary"][
        "term-likelihood"
    ]["aliases"] == ["Likelihood Mapping", "Likelihood Matrix"]


@pytest.mark.parametrize(
    "mutation",
    [
        "raw",
        "owner",
        "empty",
        "label",
        "vocabulary",
        "missing",
        "aliased",
        "repeated-alias",
        "invalid-date",
        "compact-date",
        "utf16",
        "unresolved",
        "sentinel",
        "duplicate",
        "owner-count",
        "owner-digest",
        "release",
        "extra",
        "drop-declared",
        "unselected-target",
        "vocabulary-digest",
        "bad-gnn",
    ],
)
def test_installed_vocabulary_rejects_changed_provenance_or_term_shape(
    exchange, mutation
):
    policy = load_yaml(ROOT / "specs/ontology-bridge/links.yaml")
    x = copy.deepcopy(exchange)
    if mutation == "owner":
        x["owners_sha256"]["ontology.json"] = "a" * 64
    elif mutation == "label":
        x["terms"]["term-entropy"]["term"] = "Risk"
    elif mutation == "missing":
        del x["terms"]["term-likelihood"]
    elif mutation == "vocabulary":
        x["terms"]["term-ambiguity"]["definitions"]["secondary"] = 42
    elif mutation == "aliased":
        x["terms"]["term-prior"]["aliases"] = "Prior"
    elif mutation == "repeated-alias":
        x["terms"]["term-prior"]["aliases"] = ["Z", "A", "Z"]
    elif mutation == "invalid-date":
        x["release"]["date"] = "2023-02-29"
    elif mutation == "compact-date":
        x["release"]["date"] = "20230525"
    elif mutation == "unresolved":
        x["gnn"]["declared"]["GeneralizedFreeEnergy"] = None
    elif mutation == "sentinel":
        x["gnn"]["declared"]["GeneralizedFreeEnergy"] = "absent"
    elif mutation == "owner-count":
        del x["owners_sha256"]["scripts/functional_projection.py"]
    elif mutation == "owner-digest":
        x["owners_sha256"]["scripts/formal_exchange.py"] = "short"
    elif mutation == "release":
        x["release"] = ["v5", "date", "label"]
    elif mutation == "extra":
        x["unreviewed"] = True
    elif mutation == "drop-declared":
        del x["gnn"]["declared"]["Action"]
    elif mutation == "unselected-target":
        x["gnn"]["declared"]["Time"] = "unresolved"
    elif mutation == "vocabulary-digest":
        x["gnn"]["vocabulary_sha256"] = None
    elif mutation == "bad-gnn":
        x["gnn"] = []
    raw = json.dumps(x).encode("utf-16" if mutation == "utf16" else "utf-8")
    if mutation == "empty":
        raw = b"{}"
    if mutation == "duplicate":
        raw = b'{"terms":1,"terms":2}'
    if mutation != "raw":
        policy["exchange_sha256"] = hashlib.sha256(raw).hexdigest()
    with pytest.raises(PositioningError):
        _ontology_exchange(policy, raw)
