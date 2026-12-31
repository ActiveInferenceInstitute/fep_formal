"""Public consumer and axiom boundary for the sensor and control extensions."""

from pathlib import Path

import pytest

from fep_formal.verification.formalism_audit import parse_axiom_output
from tests._support.agency_review import AGENCY_OWNERS
from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lean_compile_probe, run_lean_probe


@pytest.mark.serial_lean
def test_agency_import_and_axioms(tmp_path: Path) -> None:
    names = tuple(AGENCY_OWNERS)
    source = tmp_path / "AgencyConsumer.lean"
    source.write_text(
        "module\nimport FepSketches.agency_witness\n"
        + "".join(f"#print axioms {name}\n" for name in names),
        encoding="utf-8",
    )
    result = run_lean_probe(
        source,
        cwd=Path(__file__).resolve().parents[1] / "lean",
        import_root=tmp_path,
        executable=lake_executable(),
    )
    output = result.stdout + result.stderr
    assert result.returncode == 0 and "warning:" not in output.lower(), output
    records, errors = parse_axiom_output(output, expected=names)
    assert not errors, errors
    for name, axioms in records.items():
        assert set(axioms) <= {"Classical.choice", "propext", "Quot.sound"}, name


@pytest.mark.serial_lean
def test_finite_decision_bridge(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = Path(__file__).resolve().parents[1]
    source = root / "specs" / "mathematical-foundations"
    lake = lake_executable()
    monkeypatch.setenv("LEAN_PATH", str(tmp_path))
    names = tuple(
        "FEP.AgencyDecision." + name
        for name in ("minimum_eq", "gain_eq", "lost_value", "preserves_iff")
    )
    for module in (
        "BinaryObservation",
        "JointRiskMargins",
        "FiniteActions",
        "AgencyDecision",
    ):
        result = run_lean_compile_probe(
            source / f"{module}.lean",
            import_root=source,
            output_path=tmp_path / f"{module}.olean",
            cwd=root / "lean",
            executable=lake,
        )
        output = result.stdout + result.stderr
        assert result.returncode == 0 and "warning:" not in output.lower(), output
    consumer = tmp_path / "DecisionBridge.lean"
    consumer.write_text(
        "import AgencyDecision\n"
        + "".join(f"#print axioms {name}\n" for name in names),
        encoding="utf-8",
    )
    result = run_lean_probe(
        consumer, import_root=tmp_path, cwd=root / "lean", executable=lake
    )
    output = result.stdout + result.stderr
    assert result.returncode == 0 and "warning:" not in output.lower(), output
    records, errors = parse_axiom_output(output, expected=names)
    assert not errors, errors
    for name, axioms in records.items():
        assert set(axioms) <= {"Classical.choice", "propext", "Quot.sound"}, name


@pytest.mark.serial_lean
def test_sparse_feedback_paths(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Compile the independent path-law bridge and inspect every exported proof."""
    root = Path(__file__).resolve().parents[1]
    source = root / "specs/mathematical-foundations"
    lake = lake_executable()
    names = tuple(
        "FEP.FeedbackPaths." + name
        for name in (
            "pair_support",
            "run_support",
            "pair_kl",
            "run_kl",
            "tilted_support",
            "path_regret",
            "partial_lower_bound",
            "hidden_regret",
            "sufficient_iff",
            "none_mass",
            "some_mass",
            "censoring_identity",
            "censoring_floor",
            "independent_retention",
            "regret_interval",
            "random_logging",
            "identifies",
            "readout_mean",
            "history_mean",
            "passive_statistic",
            "passive_external",
            "passive_invisible",
            "decode_run",
            "deterministic_map",
            "undo_map",
            "decoded_exact",
            "postprocess",
            "retention_bounds",
            "retention_lower",
            "extract_iff",
            "intact_mass",
            "patch_extraction",
            "patch_bound",
        )
    )
    names += tuple(
        "FEP.FeedbackImpact." + name
        for name in (
            "output",
            "endpoints",
            "attenuate",
            "contraction",
            "revealed_bound",
            "monotone",
            "signal_eq",
            "signal_endpoints",
            "singular_atom",
            "atom_rate",
            "rate_zero",
            "rate_derivative",
            "signal_derivative",
            "weak_response",
            "linear_zero_iff",
            "curvature_zero_iff",
            "flat_iff",
            "linear_floor",
            "mixed_bound",
            "quadratic_bound",
            "common_atom",
            "linear_exact",
            "weak_limit",
            "total_effect",
            "path_flat_iff",
        )
    )
    names += tuple(
        "FEP.FeedbackLoop." + name
        for name in (
            "emitted_mean",
            "trace_mean",
            "report_mean",
            "marginal",
            "trace_support",
            "chain",
            "total_scale",
            "emission",
            "decomposition",
            "exposure",
            "regret_cap",
            "hidden_eq",
            "silent_iff",
            "support_budget",
            "certifies",
            "uniform_curvature",
            "weak_cap",
            "link_exact",
            "retry_supported",
            "retry_full",
            "retry_visible",
            "retry_peak",
        )
    )
    names += tuple(
        "FEP.FeedbackTesting." + name
        for name in (
            "sample_support",
            "sample_kl",
            "tangent",
            "binary_floor",
            "necessary",
            "most_powerful",
            "episode_limit",
            "weak_limit_test",
            "retry_limit",
            "threshold_certificate",
            "lift_threshold",
            "ignore_one",
            "possible_mono",
            "sample_boundary",
        )
    )
    names += tuple(
        "FEP.RetryCounts." + name
        for name in (
            "below",
            "above_target",
        )
    )
    names += tuple(
        "FEP.RetryDecision." + name
        for name in (
            "bin_step",
            "inner_step",
            "count_step",
            "fact_eq",
            "through_eq",
            "tally_eq",
            "law_mass",
            "tag_mean",
            "local_ratio",
            "cons_mean",
            "count_mean",
            "likelihood",
            "bet_unit",
            "cutoff",
            "payoff",
            "at_size",
            "feasible_iff",
            "exact_minimum",
            "power_interval",
            "power_63",
            "power_64",
        )
    )
    names += tuple(
        "FEP.FeedbackDependence." + name
        for name in (
            "read_copy",
            "replay_mean",
            "repeat_marginals",
            "independent_marginals",
            "robust_iff",
            "one_mean",
            "one_threshold",
            "robust_retry",
        )
    )
    names += tuple(
        "FEP.Regeneration." + name
        for name in (
            "recover",
            "diagonal_mean",
            "copies_admissible",
            "sample_cons",
            "blocks",
            "reliable_iff",
            "exact_blocks",
        )
    )
    names += tuple(
        "FEP.RobustThreshold." + name
        for name in (
            "bracket",
            "coin",
            "calibrate",
            "rule_unit",
            "threshold",
            "compression",
            "drift",
            "transport",
            "advantage",
            "indistinguishable",
            "sample_drift",
            "approximate",
            "approximate_blocks",
        )
    )
    names += tuple(
        "FEP.MaskLoss." + name
        for name in ("gap", "nonneg", "lossless", "crossing", "retry_pair")
    )
    names += tuple(
        "FEP.Recorder." + name
        for name in (
            "forced_one",
            "banned_zero",
            "interval",
            "fill_bounds",
            "fill_respects",
            "fill_mass",
            "recovery_iff",
            "retry_budget",
        )
    )
    names += tuple(
        "FEP.PrivateObserver." + name
        for name in (
            "advance_nonneg",
            "dual",
            "mass",
            "conserve",
            "conditional",
            "cons_observed",
            "unroll",
            "filter_exact",
            "public_memory",
            "no_test",
            "identifies_optimum",
            "decoded",
            "first",
            "second",
            "identified_after_delay",
            "witness",
        )
    )
    names += tuple(
        "FEP.JetEvidence." + name
        for name in (
            "single",
            "small",
            "bounded_product",
            "product_error",
            "raw",
            "safe",
            "posterior",
            "control",
        )
    )
    names += tuple(
        "FEP.Curve." + name
        for name in (
            "piece_nonneg",
            "stochastic",
            "split_mass",
            "bounded",
            "regroup",
            "exact_mean",
            "sufficient",
            "cut_bounds",
            "cut_threshold",
            "strict_loss",
            "necessary",
            "universal_iff",
            "finite_choices",
            "score_iff",
            "minimal",
            "refine",
            "authority",
            "blend_mean",
            "scaled_loss",
            "frontier",
            "blend_optimal",
        )
    )
    names += tuple(
        "FEP.FourReports." + name
        for name in (
            "joint",
            "census",
            "four",
            "minimum",
            "construction",
            "arithmetic",
            "integer_total",
            "equality_on_list",
            "benefit_sum",
            "point",
            "strict_votes",
            "mark",
            "on_tape",
            "forced_accept",
            "mandatory_subset",
            "impossible_four",
            "sharp_lower",
            "sharp_upper",
            "best",
            "five_is_minimum",
        )
    )
    monkeypatch.setenv("LEAN_PATH", str(tmp_path))
    for module in (
        "FeedbackPaths",
        "FeedbackImpact",
        "FeedbackLoop",
        "FeedbackTesting",
        "RetryCounts",
        "RetryDecision",
        "FeedbackDependence",
        "Regeneration",
        "RobustThreshold",
        "MaskLoss",
        "Recorder",
        "Curve",
        "Counts",
        "Sharp",
        "PrivateObserver",
        "JetEvidence",
    ):
        result = run_lean_compile_probe(
            source / f"{module}.lean",
            import_root=source,
            output_path=tmp_path / f"{module}.olean",
            cwd=root / "lean",
            executable=lake,
        )
        output = result.stdout + result.stderr
        assert result.returncode == 0 and "warning:" not in output.lower(), output
    probe = tmp_path / "SparseRecords.lean"
    probe.write_text(
        "import Sharp\nimport PrivateObserver\nimport JetEvidence\n"
        + "".join(f"#print axioms {n}\n" for n in names),
        encoding="utf-8",
    )
    result = run_lean_probe(
        probe, import_root=tmp_path, cwd=root / "lean", executable=lake
    )
    output = result.stdout + result.stderr
    assert result.returncode == 0 and "warning:" not in output.lower(), output
    records, errors = parse_axiom_output(output, expected=names)
    assert not errors, errors
    for name, axioms in records.items():
        assert set(axioms) <= {"Classical.choice", "propext", "Quot.sound"}, name
