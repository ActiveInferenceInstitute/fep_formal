"""Compile the empirical decision bridges against an already-built pinned workspace."""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

from fep_formal.lean_source import LEAN_IMPORT_RE, lean_code_without_comments
from fep_formal.verification._subprocess import run_process_group
from fep_formal.verification._toolchain import (
    find_executable,
    lake_version_matches_pin,
    lean_version_matches_pin,
    read_toolchain_pin,
    subprocess_env,
)
from fep_formal.verification.formalism_audit import parse_axiom_output

SLICE = Path(__file__).resolve().parent
LEAN_ROOT = SLICE.parents[1] / "lean"
CORE_MODULES = (
    "FiniteMAP",
    "RandomizedDecision",
    "ChannelComposition",
    "ChannelComparison",
    "ChannelRegret",
    "EmpiricalRisk",
    "ReadingSchedule",
    "PaidReading",
)
FINITE_BRIDGES = {
    "MathlibEmpiricalLaw": (
        "FEP.EmpiricalDecision.jointLaw_apply",
        "FEP.EmpiricalDecision.real_expectedRisk",
    ),
    "MathlibTicketKernel": (
        "FEP.TicketExperiment.finiteKernel_apply",
        "FEP.TicketExperiment.equivalent_finiteKernel",
        "FEP.TicketExperiment.finiteKernel_compose",
    ),
}
BRIDGES = {
    **FINITE_BRIDGES,
    "MathlibDecisionRisk": (
        "FEP.EmpiricalDecision.prior_singleton",
        "FEP.EmpiricalDecision.avgRisk_eq_expectedRisk",
        "FEP.EmpiricalDecision.fixed_avgRisk",
        "FEP.EmpiricalDecision.rowOptimal_avgRisk",
        "FEP.EmpiricalDecision.rowOptimal_avgRisk_le_policy",
        "FEP.EmpiricalDecision.bayesRisk_mono_garbling",
        "FEP.EmpiricalDecision.FourByThree.worked_avgRisks",
    ),
    "MathlibBayesRisk": (
        "FEP.EmpiricalDecision.bayesRisk_eq_rowOptimal",
        "FEP.EmpiricalDecision.bayesRisk_eq_countRisk",
        "FEP.EmpiricalDecision.bayesRisk_erased_eq_countRisk",
        "FEP.EmpiricalDecision.FourByThree.worked_bayesRisks",
    ),
    "MathlibClassConditional": (
        "FEP.EmpiricalDecision.classConditional_of_pos",
        "FEP.EmpiricalDecision.classConditional_of_zero",
        "FEP.EmpiricalDecision.truth_mul_classConditional",
        "FEP.EmpiricalDecision.classConditional_reconstructs_atom",
        "FEP.EmpiricalDecision.classConditional_compProd",
        "FEP.EmpiricalDecision.classConditional_avgRisk",
        "FEP.EmpiricalDecision.classConditional_bayesRisk",
        "FEP.EmpiricalDecision.classConditional_policyRisk",
        "FEP.EmpiricalDecision.FourByThree.worked_classConditional",
    ),
    "MathlibChannelComparison": (
        "FEP.TicketExperiment.nativeKernel_compose",
        "FEP.TicketExperiment.equivalent_nativeKernel",
        "FEP.TicketExperiment.bayesRisk_le_of_postprocessing",
    ),
    "MathlibApproximateSimulation": (
        "FEP.ApproximateSimulation.expectation_le_add_totalVariation",
        "FEP.ApproximateSimulation.expectation_le_add_range_mul_tv",
        "FEP.ApproximateSimulation.payoff_gap_le_error_mul_range",
        "FEP.ApproximateSimulation.payoffLowerBound_le",
        "FEP.ApproximateSimulation.avgRisk_le_add_integral_totalVariation",
        "FEP.ApproximateSimulation.bayesRisk_le_add_integral_totalVariation",
        "FEP.ApproximateSimulation.bayesRisk_le_of_approximatePostprocessing",
        "FEP.ApproximateSimulation.ticket_bayesRisk_le_of_rowTV",
        "FEP.ApproximateSimulation.FairBit.sharp_half",
    ),
    "MathlibDeficiencyCertificate": (
        "FEP.DeficiencyCertificate.rowTVQ_cast",
        "FEP.DeficiencyCertificate.payoffLowerQ_cast",
        "FEP.DeficiencyCertificate.interval_post_attains",
        "FEP.DeficiencyCertificate.interval_lower_le",
        "FEP.DeficiencyCertificate.interval_of_certificate",
        "FEP.DeficiencyCertificate.interval_optimal_of_eq",
        "FEP.DeficiencyCertificate.checked_post_attains",
        "FEP.DeficiencyCertificate.optimal_of_certificate",
    ),
    "MathlibDeficiencyMinimum": (
        "FEP.DeficiencyCertificate.post_mem",
        "FEP.DeficiencyCertificate.post_compact",
        "FEP.DeficiencyCertificate.tv_triangle",
        "FEP.DeficiencyCertificate.tv_le_one",
        "FEP.DeficiencyCertificate.tv_post",
        "FEP.DeficiencyCertificate.row_le_error",
        "FEP.DeficiencyCertificate.error_nonneg",
        "FEP.DeficiencyCertificate.error_le_one",
        "FEP.DeficiencyCertificate.error_eq_zero_iff",
        "FEP.DeficiencyCertificate.compose_error",
        "FEP.DeficiencyCertificate.optimal_post",
        "FEP.DeficiencyCertificate.deficiency_attained",
        "FEP.DeficiencyCertificate.deficiency_le_error",
        "FEP.DeficiencyCertificate.deficiency_nonneg",
        "FEP.DeficiencyCertificate.deficiency_eq_zero_iff",
        "FEP.DeficiencyCertificate.deficiency_triangle",
        "FEP.DeficiencyCertificate.experimentDistance_comm",
        "FEP.DeficiencyCertificate.experimentDistance_eq_zero_iff",
        "FEP.DeficiencyCertificate.experimentDistance_triangle",
        "FEP.DeficiencyCertificate.ticket_deficiency",
        "FEP.DeficiencyCertificate.exists_optimal_postprocessor",
        "FEP.DeficiencyCertificate.interval_contains_attained_minimum",
        "FEP.DeficiencyCertificate.deficiency_self",
        "FEP.DeficiencyCertificate.experimentDistance_self",
        "FEP.DeficiencyCertificate.experimentDistance_nonneg",
        "FEP.DeficiencyCertificate.compose_intervals",
        "FEP.DeficiencyCertificate.complementary_bits",
        "FEP.DeficiencyCertificate.crossed_bit_chain",
        "FEP.DeficiencyCertificate.unit_cap",
        "FEP.DeficiencyCertificate.split_merge_replay",
    ),
    "MathlibDeficiencyDuality": (
        "FEP.DeficiencyCertificate.test_le",
        "FEP.DeficiencyCertificate.testers_mem",
        "FEP.DeficiencyCertificate.testers_compact",
        "FEP.DeficiencyCertificate.post_convex",
        "FEP.DeficiencyCertificate.testers_convex",
        "FEP.DeficiencyCertificate.game_convex",
        "FEP.DeficiencyCertificate.game_concave",
        "FEP.DeficiencyCertificate.deficiency_saddle",
        "FEP.DeficiencyCertificate.game_le_error",
        "FEP.DeficiencyCertificate.positive_event_tv",
        "FEP.DeficiencyCertificate.game_max_error",
        "FEP.DeficiencyCertificate.deficiency_game_value",
        "FEP.DeficiencyCertificate.deficiency_max_min",
        "FEP.DeficiencyCertificate.game_best_response",
        "FEP.DeficiencyCertificate.gap_upper",
        "FEP.DeficiencyCertificate.tester_width",
        "FEP.DeficiencyCertificate.exists_optimal_tester",
        "FEP.DeficiencyCertificate.payoff_duality",
        "FEP.DeficiencyCertificate.zero_width_payoff",
        "FEP.DeficiencyCertificate.constant_payoff",
        "FEP.DeficiencyCertificate.checked_primal_dual",
        "FEP.DeficiencyCertificate.rectangular_dual",
        "FEP.DeficiencyCertificate.blind_bit_dual",
    ),

    "MathlibRandomization": (
        "FEP.DeficiencyCertificate.actionCost_nonneg",
        "FEP.DeficiencyCertificate.decisionRisk_nonneg",
        "FEP.DeficiencyCertificate.avgRisk_by_signal",
        "FEP.DeficiencyCertificate.native_risk_eq",
        "FEP.DeficiencyCertificate.native_risk_finite",
        "FEP.DeficiencyCertificate.native_risk_real",
        "FEP.DeficiencyCertificate.risk_gap_le_deficiency",
        "FEP.DeficiencyCertificate.testLoss_valid",
        "FEP.DeficiencyCertificate.weighted_testLoss",
        "FEP.DeficiencyCertificate.testLoss_risk",
        "FEP.DeficiencyCertificate.target_risk_le_identity",
        "FEP.DeficiencyCertificate.attaining_decision",
        "FEP.DeficiencyCertificate.native_randomization_value",
        "FEP.DeficiencyCertificate.randomization_criterion",
        "FEP.DeficiencyCertificate.blackwell_criterion",
        "FEP.DeficiencyCertificate.decisionRisk_eq_selected",
        "FEP.DeficiencyCertificate.point_decisionRisk",
        "FEP.DeficiencyCertificate.bit_randomization",
        "FEP.DeficiencyCertificate.point_prior_is_insufficient",
        "FEP.DeficiencyCertificate.rectangular_risk_gap",
    ),

    "MathlibPosteriorOrder": (
        "FEP.DeficiencyCertificate.posteriorMean_fallback",
        "FEP.DeficiencyCertificate.simplexSet_convex",
        "FEP.DeficiencyCertificate.simulation_coupling",
        "FEP.DeficiencyCertificate.coupling_simulation",
        "FEP.DeficiencyCertificate.coupling_convex_order",
        "FEP.DeficiencyCertificate.decisionTest_convex",
        "FEP.DeficiencyCertificate.decisionTest_mean",
        "FEP.DeficiencyCertificate.convex_order_simulation",
        "FEP.DeficiencyCertificate.posterior_comparison",
        "FEP.DeficiencyCertificate.posterior_equivalence",
        "FEP.DeficiencyCertificate.split_bit_equivalent",
        "FEP.DeficiencyCertificate.split_bit_posterior_law",
        "FEP.DeficiencyCertificate.bitDeviation_convex",
        "FEP.DeficiencyCertificate.fair_bits_equal_information",
        "FEP.DeficiencyCertificate.fair_bits_separation",
        "FEP.DeficiencyCertificate.fair_bits_incomparable",
        "FEP.DeficiencyCertificate.point_prior_obstruction",
    ),

    "MathlibRepeatedObservation": (
        "FEP.RepeatedObservation.forget_pair",
        "FEP.RepeatedObservation.bayesRisk_pair_le",
        "FEP.RepeatedObservation.bayesRisk_copy_eq",
        "FEP.RepeatedObservation.bayesRisk_repeat_deterministic",
        "FEP.RepeatedObservation.bayesRisk_of_rowwise",
        "FEP.RepeatedObservation.HalfErasure.risk_of_single_ambiguous_reading",
        "FEP.RepeatedObservation.HalfErasure.one_risk",
        "FEP.RepeatedObservation.HalfErasure.two_risk",
    ),
    "MathlibReadingHorizon": (
        "FEP.ReadingHorizon.independent_atom",
        "FEP.ReadingHorizon.forget_last",
        "FEP.ReadingHorizon.schedule_risk_antitone",
        "FEP.ReadingHorizon.copies_succ_risk",
        "FEP.ReadingHorizon.independent_risk",
        "FEP.ReadingHorizon.fresh_risk",
        "FEP.ReadingHorizon.fresh_common_rate",
        "FEP.ReadingHorizon.copied_risk",
        "FEP.ReadingHorizon.fresh_risk_antitone",
        "FEP.ReadingHorizon.copied_common_rate",
        "FEP.ReadingHorizon.Menu.score_stop",
        "FEP.ReadingHorizon.Menu.score_buy",
        "FEP.ReadingHorizon.Menu.tree_finite",
        "FEP.ReadingHorizon.Menu.optimal_attains",
        "FEP.ReadingHorizon.Menu.value_le_score",
        "FEP.ReadingHorizon.Menu.value_zero_weights",
        "FEP.ReadingHorizon.Menu.linear_envelope",
        "FEP.ReadingHorizon.Menu.value_homogeneous",
        "FEP.ReadingHorizon.Menu.value_concave",
        "FEP.ReadingHorizon.Menu.horizon_zero",
        "FEP.ReadingHorizon.Menu.bellman",
        "FEP.ReadingHorizon.Menu.cost_nonneg",
        "FEP.ReadingHorizon.Menu.value_nonneg",
        "FEP.ReadingHorizon.Menu.empty_menu",
        "FEP.ReadingHorizon.Menu.singleton_menu",
        "FEP.ReadingHorizon.Menu.pair_menu",
        "FEP.ReadingHorizon.Menu.binary_report",
        "FEP.ReadingHorizon.TicketMenu.toPolicy_surjective",
        "FEP.ReadingHorizon.TicketMenu.score_scale",
        "FEP.ReadingHorizon.TicketMenu.optimal_scaled",
        "FEP.ReadingHorizon.GroupTarget.adaptive_cost",
        "FEP.ReadingHorizon.GroupTarget.committed_cost",
        "FEP.ReadingHorizon.GroupTarget.adaptivity_gap",
        "FEP.ReadingHorizon.GroupTarget.price_tie",
    ),
}


def imports(source: bytes) -> list[str]:
    return [
        m.group().split()[-1]
        for m in LEAN_IMPORT_RE.finditer(lean_code_without_comments(source.decode()))
    ]


def check_project_sources(workspace: Path, native_imports: tuple[str, ...]) -> None:
    """An alternate workspace may differ on modules outside this build."""
    pending = [name for name in native_imports if name.startswith("FepSketches.")]
    checked = set()
    while pending:
        name = pending.pop()
        if name in checked:
            continue
        checked.add(name)
        relative = Path(*name.split(".")).with_suffix(".lean")
        source = (LEAN_ROOT / relative).read_bytes()
        if source != (workspace / relative).read_bytes():
            raise ValueError(f"The selected Lean workspace differs at {relative}")
        pending.extend(dep for dep in imports(source) if dep.startswith("FepSketches."))


def audit(module: str, evidence: str) -> None:
    records, errors = parse_axiom_output(evidence, expected=BRIDGES[module])
    if errors:
        raise ValueError("\n".join(errors))
    for theorem, axioms in records.items():
        if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axioms for {theorem}: {axioms}")


def check_package(checkout: Path, revision: str) -> None:
    if not (checkout / ".git").exists():
        raise ValueError(
            f"Missing {checkout}. Prepare the project with fep-formal setup."
        )
    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=checkout, text=True
    )
    if head.strip() != revision:
        raise ValueError(f"{checkout} does not match its manifest revision")
    changes = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"],
        cwd=checkout,
        text=True,
    )
    if changes:
        raise ValueError(f"{checkout} contains tracked changes:\n{changes}")


@contextmanager
def pinned_compiler(modules: tuple[str, ...]) -> Iterator[Callable[[Path], str]]:
    """Compile local Lean sources in a fresh import directory using the checked pin."""
    native_imports = tuple(
        dict.fromkeys(
            dep
            for module in modules
            for dep in imports((SLICE / f"{module}.lean").read_bytes())
            if dep.startswith(("FepSketches.", "Mathlib."))
        )
    )
    workspace = Path(os.environ.get("FEP_FORMAL_DIR", LEAN_ROOT)).resolve()
    # An alternate build directory must represent the same inputs as this checkout.
    for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json"):
        if (workspace / name).read_bytes() != (LEAN_ROOT / name).read_bytes():
            raise ValueError(f"The selected Lean workspace differs at {name}")
    if workspace != LEAN_ROOT:
        check_project_sources(workspace, native_imports)

    # Lake can materialize missing Git packages even for an environment query.
    # Check the installed revisions before invoking it.
    manifest = json.loads((LEAN_ROOT / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        checkout = workspace / manifest["packagesDir"] / package["name"]
        check_package(checkout, package["rev"])

    lake = find_executable("lake", workspace)
    if not lake:
        raise ValueError("Install the Lean toolchain named in lean/lean-toolchain.")
    env = subprocess_env(workspace)
    env["PATH"] = str(Path(lake).parent) + os.pathsep + env["PATH"]

    def run(*args: str) -> str:
        result = run_process_group([lake, *args], cwd=workspace, env=env, timeout=300)
        if result.returncode:
            raise ValueError(
                result.stdout + result.stderr or f"Lake exited with {result.returncode}"
            )
        return result.stdout

    pin = read_toolchain_pin(LEAN_ROOT) or ""
    lake_version = run("--version")
    if not lake_version_matches_pin(lake_version, pin):
        raise ValueError(
            f"Lake differs from lean/lean-toolchain: {lake_version.strip()}"
        )
    version = run("--wfail", "env", "lean", "--version")
    if not lean_version_matches_pin(version, pin):
        raise ValueError(
            f"Compiler differs from lean/lean-toolchain: {version.strip()}"
        )
    run(
        "--no-cache",
        "--no-build",
        "--fail-fast",
        "--wfail",
        "build",
        *(f"+{m}:olean" for m in native_imports),
    )

    with TemporaryDirectory(prefix="fep-decision-risk-") as output:
        env["LEAN_PATH"] = output

        def compile_source(path: Path) -> str:
            return run(
                "--wfail",
                "env",
                "lean",
                "-DwarningAsError=true",
                "-R",
                str(path.parent),
                "-o",
                str(Path(output) / f"{path.stem}.olean"),
                str(path),
            )

        yield compile_source


def check(*, finite: bool = False) -> None:
    bridges = FINITE_BRIDGES if finite else BRIDGES
    modules = (*CORE_MODULES, *bridges)
    with pinned_compiler(modules) as compile_source:
        for module in modules:
            evidence = compile_source(SLICE / f"{module}.lean")
            if module in bridges:
                audit(module, evidence)
                print(evidence, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--finite",
        action="store_true",
        help="check only the finite law and ticket-kernel modules",
    )
    args = parser.parse_args()
    try:
        check(finite=args.finite)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"Mathlib decision bridge check failed: {error}")
