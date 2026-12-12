"""Run the decision bridge compiler in the project's prepared native CI lane."""

import runpy
from pathlib import Path

import pytest

from tests._support.lake import lake_executable

CHECKER = (
    Path(__file__).resolve().parents[1]
    / "specs"
    / "finite-map-information"
    / "check_mathlib_bridge.py"
)


def test_adaptive_menu_proofs_in_full_bridge() -> None:
    checker = runpy.run_path(str(CHECKER))
    core = checker["CORE_MODULES"]
    assert core.index("ReadingSchedule") < core.index("PaidReading")
    names = set(checker["BRIDGES"]["MathlibReadingHorizon"])
    assert {
        "FEP.ReadingHorizon.Menu.optimal_attains",
        "FEP.ReadingHorizon.Menu.linear_envelope",
        "FEP.ReadingHorizon.Menu.bellman",
        "FEP.ReadingHorizon.Menu.value_concave",
        "FEP.ReadingHorizon.Menu.value_homogeneous",
        "FEP.ReadingHorizon.TicketMenu.score_scale",
        "FEP.ReadingHorizon.TicketMenu.optimal_scaled",
        "FEP.ReadingHorizon.GroupTarget.adaptivity_gap",
        "FEP.ReadingHorizon.GroupTarget.price_tie",
    } <= names


@pytest.mark.serial_lean
def test_native_empirical_decision_bridge() -> None:
    lake_executable(missing="raise", context="native empirical decision bridges")
    # The checker resolves the installed pin, including the direct binary
    # behind CI's elan proxy.
    runpy.run_path(str(CHECKER))["check"]()


@pytest.mark.serial_lean
def test_native_deficiency_certificate_and_alternate_witness(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import importlib
    import json

    from fep_formal.methods import ChannelDeficiencyCertificate

    lake_executable(missing="raise", context="serialized deficiency certificates")
    monkeypatch.syspath_prepend(str(CHECKER.parent))
    replay = importlib.import_module("replay_deficiency")
    document = CHECKER.with_name("rectangular-deficiency.json").read_bytes()
    verified = ChannelDeficiencyCertificate.from_json(document)
    alternate = json.loads(document)
    alternate["postprocessor"] = [[6, 4, 6], [6, 4, 6]]
    alternate["source"] = [[2, 2], [2, 2]]
    alternate["payoffs"] = [[3, 3, 1], [4, 4, 6]]
    with replay.replay_compiler() as compile_checked:
        alternate_bytes = json.dumps(
            dict(reversed(alternate.items())), indent=1
        ).encode()
        variant = ChannelDeficiencyCertificate.from_json(alternate_bytes)
        for certificate, original in ((verified, document), (variant, alternate_bytes)):
            source = compile_checked(certificate, original)
            assert (
                "theorem attained : worstRowError source target post.kernel" in source
            )
            assert "theorem verified : IsLeast (errorSet source target)" in source
            assert "native_decide" not in source
        # Both records certify 3/8. A different valid witness has distinct
        # tickets, so Lean's independent archive decoder must still reject it.
        with pytest.raises(ValueError, match="error:"):
            compile_checked(verified, alternate_bytes)
        # A forged mathematical claim must also fail the kernel calculation
        # independently of the document check.
        forged_record = json.loads(document)
        forged_record["distance"] = {"numerator": 1, "denominator": 4}
        forged_bytes = json.dumps(forged_record).encode()
        source_with_forged_document = replay.proof_source(verified, forged_bytes)
        forged_source = source_with_forged_document.replace(
            "def distance : ℚ := 3 / 8", "def distance : ℚ := 1 / 4"
        )
        assert forged_source != source_with_forged_document
        monkeypatch.setattr(replay, "proof_source", lambda *_: forged_source)
        with pytest.raises(ValueError, match="[Dd]ecide") as error:
            compile_checked(verified, forged_bytes)
        assert "guard failed" not in str(error.value).lower()


@pytest.mark.serial_lean
def test_native_deficiency_interval(monkeypatch: pytest.MonkeyPatch) -> None:
    import importlib
    import json

    from fep_formal.methods import (
        ChannelDeficiencyIntervalCertificate,
        channel_deficiency_bounds,
    )

    lake_executable(missing="raise", context="serialized deficiency intervals")
    monkeypatch.syspath_prepend(str(CHECKER.parent))
    replay = importlib.import_module("replay_deficiency")
    document = CHECKER.with_name("rectangular-deficiency-interval.json").read_bytes()
    strict = ChannelDeficiencyIntervalCertificate.from_json(document)
    fit = channel_deficiency_bounds(strict.source, strict.target, max_pivots=15)
    closed = ChannelDeficiencyIntervalCertificate(
        strict.source,
        strict.target,
        fit.postprocessor,
        fit.payoffs,
        fit.lower_bound,
        fit.upper_bound,
    )
    assert (
        strict.lower_bound
        < closed.lower_bound
        == closed.upper_bound
        < strict.upper_bound
    )
    with replay.replay_compiler(interval=True) as compile_checked:
        strict_source = compile_checked(strict, document)
        assert (
            "theorem bounded : sInf (errorSet source target) ∈ Set.Icc" in strict_source
        )
        assert "import MathlibDeficiencyMinimum" in strict_source
        assert "theorem optimal_in_interval" in strict_source
        assert "theorem verified" not in strict_source
        assert "theorem verified : IsLeast" in compile_checked(
            closed, closed.to_json().encode()
        )
        # The byte document and typed lower endpoint agree on the forgery.
        # The JSON guard succeeds, so the kernel must refute its arithmetic.
        fake = json.loads(document)
        fake["lower_bound"] = {"numerator": 1, "denominator": 2}
        fake_bytes = json.dumps(fake).encode()
        generated = replay.proof_source(strict, fake_bytes)
        forged = generated.replace("def lower : ℚ := 1 / 3", "def lower : ℚ := 1 / 2")
        assert forged != generated
        monkeypatch.setattr(replay, "proof_source", lambda *_: forged)
        with pytest.raises(ValueError, match="[Dd]ecide"):
            compile_checked(strict, fake_bytes)


def test_deficiency_minimum_uses_the_full_native_audit():
    """Both primal transport and its failure controls belong to the full checker."""
    checker = runpy.run_path(str(CHECKER))
    module = "MathlibDeficiencyMinimum"
    assert module not in checker["FINITE_BRIDGES"]
    expected = set(checker["BRIDGES"][module])
    assert {
        f"FEP.DeficiencyCertificate.{name}"
        for name in (
            "compose_error",
            "compose_intervals",
            "deficiency_triangle",
            "experimentDistance_eq_zero_iff",
            "experimentDistance_triangle",
            "split_merge_replay",
            "crossed_bit_chain",
        )
    } <= expected


def test_deficiency_duality_is_separate_from_ticket_replay():
    checker = runpy.run_path(str(CHECKER))
    module = "MathlibDeficiencyDuality"
    assert module not in checker["FINITE_BRIDGES"]
    assert {
        f"FEP.DeficiencyCertificate.{name}"
        for name in (
            "deficiency_saddle",
            "deficiency_max_min",
            "payoff_duality",
            "zero_width_payoff",
            "rectangular_dual",
            "blind_bit_dual",
        )
    } <= set(checker["BRIDGES"][module])


def test_randomized_rule_risk_is_audited_on_the_full_path():
    checker = runpy.run_path(str(CHECKER))
    module = "MathlibRandomization"
    assert module not in checker["FINITE_BRIDGES"]
    assert {
        f"FEP.DeficiencyCertificate.{name}"
        for name in (
            "native_risk_eq",
            "native_risk_finite",
            "native_randomization_value",
            "randomization_criterion",
            "blackwell_criterion",
            "point_prior_is_insufficient",
            "rectangular_risk_gap",
        )
    } <= set(checker["BRIDGES"][module])


def test_posterior_order_uses_the_three_formal_comparison_controls():
    checker = runpy.run_path(str(CHECKER))
    module = "MathlibPosteriorOrder"
    assert module not in checker["FINITE_BRIDGES"]
    assert {
        f"FEP.DeficiencyCertificate.{name}"
        for name in (
            "posterior_comparison",
            "posterior_equivalence",
            "split_bit_posterior_law",
            "fair_bits_equal_information",
            "fair_bits_incomparable",
            "point_prior_obstruction",
        )
    } <= set(checker["BRIDGES"][module])
