"""Portable installed and canonical-checkout mathematical-method contracts."""

from __future__ import annotations

import base64
import copy
import csv
import hashlib
import io
import json
import math
import os
import shutil
import subprocess
import sys
from pathlib import Path, PureWindowsPath

import pytest
import yaml

from fep_formal import __version__, cli
from fep_formal.catalogue.relations import EdgeKind
from fep_formal.methods import (
    BoundaryProbeError,
    PositioningError,
    SourceOrigin,
    analyze_topic,
    bernoulli_fisher,
    build_mathematical_positioning,
    classical_mds,
    cross_corpus_embedding,
    export_mathematical_positioning,
    extended_kl,
    finite_kl_totalized,
    inspect_family,
    inspect_theorem,
    inspect_topic,
    mathematical_positioning_bytes,
    mathematical_positioning_drift,
    package_resource_drift,
    positioning_neighbors,
)
from fep_formal.methods import model as model_module
from tests._support.agency_review import AGENCY_OWNERS, check_agency_statements
from tests._support.fast_relaxation_review import fast_relaxation_theorem_extension
from tests._support.feedback_review import NEW_THEOREMS as FEEDBACK_THEOREMS
from tests._support.feedback_review import feedback_extension
from tests._support.finite_math_review import finite_math_extension
from tests._support.lean_module_contract import (
    exact_information_review,
    finite_rate_distortion_theorem_extension,
    gaussian_kernel_action_theorem_extension,
    next_cohort_review,
    obligation_theorem_extension,
    primary_alignment_theorem_extension,
    proof_performance_theorem_extension,
)
from tests._support.resolution_review import RESOLUTION_OWNERS, before_resolution
from tests._support.series_review import SERIES_MODULES, series_extension

ROOT = Path(__file__).resolve().parents[1]


def test_delayed_control_owner(packaged):
    check_agency_statements(packaged.as_dict()["theorem_analysis"]["declarations"])


def test_exact_statement_analysis_preserves_all_reviewed_contracts(packaged):
    data = packaged.as_dict()
    declarations = data["theorem_analysis"]["declarations"]
    # The module migration exports eight existing support proofs; reviewed
    # scientific statements and their semantic dispositions stay unchanged.
    exposed_support = {
        "FEP.LinearGaussianSemigroup.LinearGaussianParameters.finOneState_measurable",
        "FEP.ScalarGaussianSemigroup.ScalarOUParameters.stationaryVariance_pos",
        "FEP.PosteriorConvergence.observation_stronglyMeasurable",
        "FEP.ContinuousTimeMarkov.boolBlanketRefreshTime_pos",
        "FEP.FinitePosteriorLearning.nonidentifiablePredictive_pos",
        "FEPComposed.FiniteScientificImplications.scaledLogisticProbability_lt_one",
        "FEPComposed.FiniteScientificImplications.scaledLogisticProbability_pos",
        "FEPComposed.FiniteScientificImplications.symmetricFalseEvidence",
    }
    variational_extension = {
        "FEP.ControlledMarkov.boltzmannPosterior_eq_zero_iff",
        "FEP.ControlledMarkov.boltzmannPosterior_pos_iff",
        "FEP.ControlledMarkov.log_boltzmannPosterior",
        "FEP.EFEPolicy.controlPosterior_relativeSupport",
        "FEP.EFEPolicy.efeControl_scaled_objective_eq_kl_sub_logPartition",
        "FEP.EFEPolicy.efeControlObjective_eq_kl_sub_logPartition_of_relativeSupport",
        "FEP.EFEPolicy.efeControlObjective_optimizer_value",
        "FEP.EFEPolicy.efeControlObjective_sub_eq_kl_of_relativeSupport",
        "FEP.EFEPolicy.efeControlObjective_eq_optimizer_iff_of_relativeSupport",
        "FEP.EFEPolicy.boltzmann_control_posterior_minimizes_efe_of_relativeSupport",
        "FEP.EFEPolicy.efeControlObjective_optimizer_lt_of_relativeSupport",
        "FEP.EFEPolicy.boltzmann_control_posterior_maximizes_efe_of_negative_precision",
        "FEP.EFEPolicy.efeControlObjective_lt_optimizer_of_negative_precision",
        "FEP.EFEPolicy.sparseGibbs_partition",
        "FEP.EFEPolicy.sparseGibbs_posterior_mass",
        "FEP.EFEPolicy.sparseGibbs_supported_strict_gap",
        "FEP.EFEPolicy.sparseGibbs_negative_precision_strict_gap",
        "FEP.EFEPolicy.zeroReference_unsupported_candidate_beats_posterior",
        "FEP.EFEPolicy.zeroPrecision_prior_not_minimizer",
        "FEP.PathThermodynamics.markovPathLaw_sum_snoc",
        "FEP.PathThermodynamics.markovPathLaw_sum_coordinate",
        "FEP.PathThermodynamics.markovPathLaw_sum_stage",
        "FEP.PathThermodynamics.markovPathLaw_map_coordinate",
        "FEP.PathThermodynamics.markovPathLaw_map_stage",
        "FEP.PathThermodynamics.entropyProduction_markov_marginal_decomposition",
        "FEP.PathThermodynamics.kernelPower_predictive_pos",
        "FEP.PathThermodynamics.entropyProduction_markov_stationary_horizon",
        "FEP.PathThermodynamics.pathwiseEntropyProduction_markov_reversible",
        "FEP.PathThermodynamics.entropyProduction_markov_reversible_KL_drop",
        "FEP.PathThermodynamics.biasedCycle_entropyProduction_horizon",
        "FEP.PathThermodynamics.biasedCycle_entropyProduction_horizon_pos",
        "FEPComposed.fep099_markov_path_KL_drop_reduction",
    }
    # Pin the optional leaf's exact theorem inventory separately from the
    # prior declarations; new category names must not hide baseline drift.
    category_extension = {
        "FEPComposed.FiniteKernelCategory.finKernCat_id_comp",
        "FEPComposed.FiniteKernelCategory.finKernCat_comp_id",
        "FEPComposed.FiniteKernelCategory.finKernCat_assoc",
        "FEPComposed.FiniteKernelCategory.bool_predictive_identity",
        "FEPComposed.FiniteKernelCategory.bool_flip_true",
        "FEPComposed.FiniteKernelCategory.bool_flip_false",
        "FEPComposed.FiniteKernelCategory.bool_predictive_composition",
        "FEPComposed.FiniteKernelCategory.bool_predictive_flip_twice",
    }
    assert {
        name
        for name, record in declarations.items()
        if record["source_owner"]
        == "src/fep_formal/formal/compositions/finite_kernel_category.lean"
    } == category_extension
    assert len(variational_extension) == 32
    measure_entropy_extension = {
        "FEP.VariationalDuality.nativeKL_tilted_gap",
        "FEP.VariationalDuality.nativeEntropy_le_klDiv",
        "FEP.VariationalDuality.nativeCgf_le_klDiv",
    }
    assert len(measure_entropy_extension) == 3
    assert (
        exposed_support
        | variational_extension
        | measure_entropy_extension
        | category_extension
        <= declarations.keys()
    )
    assert {
        declarations[name]["source_owner"] for name in measure_entropy_extension
    } == {"src/fep_formal/formal/variational_duality.lean"}
    # The seven reviewed additions must resolve to their actual existing owner,
    # while the full historical declaration count below stays unchanged.
    scalar_bridges = {
        "FEPComposed.fep031_energyGibbs_is_topicProbability",
        "FEPComposed.fep030_fep031_finite_maxEntropy",
        "FEPComposed.fep030_fin2_entropy_eq_binEntropy",
        "FEPComposed.fep030_finite_binary_entropy_bound",
        "FEPComposed.fep030_fep031_binary_maxEntropy",
        "FEPComposed.fep018_coordinate_derivative_is_fep038",
        "FEPComposed.fep018_fep038_actual_metric_pullback",
    }
    assert scalar_bridges <= declarations.keys()
    assert {declarations[name]["source_owner"] for name in scalar_bridges} == {
        "src/fep_formal/formal/compositions/core.lean"
    }
    information_bridges = exact_information_review(ROOT)["new_theorem_owners"]
    assert information_bridges.keys() <= declarations.keys()
    assert {
        name: declarations[name]["source_owner"] for name in information_bridges
    } == {
        name: "src/fep_formal/formal/"
        + module.removeprefix("FepSketches.").replace(".", "/")
        + ".lean"
        for name, module in information_bridges.items()
    }
    # Bind the finite-weight KL extension separately; retain the historical seal.
    finite_weight_kl_helpers = {
        "FEP.FiniteInformation.finiteWeightMeasure_singleton",
        "FEP.FiniteInformation.finiteWeightMeasure_withDensity_ratio",
        "FEP.FiniteInformation.klDiv_finiteWeightMeasure",
        "FEP.FiniteInformation.finiteWeightMeasure_probability",
    }
    assert finite_weight_kl_helpers <= declarations.keys()
    assert {
        declarations[name]["source_owner"] for name in finite_weight_kl_helpers
    } == {"src/fep_formal/formal/finite_information.lean"}
    finite_rate_distortion_extension = finite_rate_distortion_theorem_extension(
        declarations, ROOT
    )
    fast_relaxation_extension = fast_relaxation_theorem_extension(declarations, ROOT)
    obligation_extension = obligation_theorem_extension(declarations, ROOT)
    primary_alignment_extension = primary_alignment_theorem_extension(
        declarations, ROOT
    )
    new_primary = next(iter(primary_alignment_extension))
    old_primary = "fep_fep063.FEP063.fep063_finiteChannel_klDataProcessing"
    for mutation in (
        "missing_new",
        "moved_new",
        "changed_new_statement",
        "changed_old_statement",
    ):
        tampered = dict(declarations)
        if mutation == "missing_new":
            tampered.pop(new_primary)
        elif mutation == "moved_new":
            tampered[new_primary] = {
                **tampered[new_primary],
                "source_owner": "unapproved.py",
            }
        else:
            selected = (
                new_primary if mutation == "changed_new_statement" else old_primary
            )
            tampered[selected] = {**tampered[selected], "statement": "unapproved type"}
        with pytest.raises(AssertionError):
            primary_alignment_theorem_extension(tampered, ROOT)

    from tests._support.landauer_epoch import theorem_extension

    math_extension = finite_math_extension(declarations)
    feedback = feedback_extension(before_resolution(declarations))
    assert math_extension.isdisjoint(feedback)
    series = series_extension(declarations)
    landauer_extension = theorem_extension(declarations)
    kernel_action_extension = gaussian_kernel_action_theorem_extension(declarations)
    for selected in sorted(kernel_action_extension):
        for mutation in ("missing", "owner", "statement"):
            changed = {name: dict(value) for name, value in declarations.items()}
            if mutation == "missing":
                del changed[selected]
            else:
                field = "source_owner" if mutation == "owner" else "statement"
                changed[selected][field] = "unapproved"
            with pytest.raises(AssertionError):
                gaussian_kernel_action_theorem_extension(changed)
    proof_performance_extension = proof_performance_theorem_extension(declarations)
    # Preserve the original 77 exact additions and the seven composed bridges.
    for selected in sorted(next_cohort_review()["new_theorems"]):
        assert selected in proof_performance_extension
        for mutation in ("missing", "moved", "changed_statement"):
            tampered = dict(declarations)
            if mutation == "missing":
                tampered.pop(selected)
            else:
                field = "source_owner" if mutation == "moved" else "statement"
                tampered[selected] = {**tampered[selected], field: "unapproved"}
            with pytest.raises(AssertionError):
                proof_performance_theorem_extension(tampered)
    for selected in (
        "FEP.EmpiricalRisk.BetaDensity.normalized_posterior",
        "FEP.GaussianPrecisionConditioning.FinitePrecision.residual_cross_block",
        "FEP.NessFlow.ForwardDifference.negative_forwardDiv_tendsto_carrier",
    ):
        assert selected in proof_performance_extension
        for mutation in ("missing", "moved", "changed_statement"):
            tampered = dict(declarations)
            if mutation == "missing":
                tampered.pop(selected)
            else:
                field = "source_owner" if mutation == "moved" else "statement"
                tampered[selected] = {**tampered[selected], field: "unapproved"}
            with pytest.raises(AssertionError):
                proof_performance_theorem_extension(tampered)

    from tests._support.lean_module_contract import (
        OBSERVATION_TRANSPORT_THEOREM_OWNERS,
        PAIRED_READ_THEOREM_OWNERS,
        TERMINAL_COARSE_THEOREM_OWNERS,
    )

    transport_owners = (
        TERMINAL_COARSE_THEOREM_OWNERS
        | OBSERVATION_TRANSPORT_THEOREM_OWNERS
        | PAIRED_READ_THEOREM_OWNERS
    )
    assert {name: declarations[name]["source_owner"] for name in transport_owners} == {
        name: "src/fep_formal/formal/"
        + module.removeprefix("FepSketches.").replace(".", "/")
        + ".lean"
        for name, module in transport_owners.items()
    }
    factorized_vector_law = "FEP.GnnFactorized.vectorLaw_pi_iff"
    factorized_statement = declarations[factorized_vector_law]
    assert (
        factorized_statement["source_owner"]
        == "src/fep_formal/formal/gnn_denotation_factorized.lean"
    )
    assert factorized_statement["statement"] == (
        "theorem vectorLaw_pi_iff {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}\n"
        "    [∀ i, Fintype (X i)] (v : (i : I) → X i → ℝ) (hnonneg : ∀ i x, 0 ≤ v i x) :\n"
        "    VectorLaw (fun x : (i : I) → X i => ∏ i, v i (x i)) ↔ ∏ i, ∑ y, v i y = 1"
    )
    assert (
        len(
            declarations.keys()
            - transport_owners.keys()
            - AGENCY_OWNERS.keys()
            - exposed_support
            - variational_extension
            - measure_entropy_extension
            - category_extension
            - scalar_bridges
            - information_bridges.keys()
            - finite_weight_kl_helpers
            - fast_relaxation_extension
            - finite_rate_distortion_extension
            - obligation_extension
            - primary_alignment_extension
            - proof_performance_extension
            - kernel_action_extension
            - landauer_extension
            - math_extension
            - feedback
            - RESOLUTION_OWNERS.keys()
            - series
            - {factorized_vector_law}
        )
        == 2196
    )
    assert "not a certified" not in data["theorem_analysis"]["analysis_boundary"]
    assert (
        "neither a certified translation"
        in data["theorem_analysis"]["analysis_boundary"]
    )
    for topic in data["topics"]:
        result = analyze_topic(packaged, topic["id"])
        primary = result["primary"]
        assert primary["qualified_name"] == topic["primary_theorem_qualified"]
        assert primary["statement"] in model_module.BODIES[topic["id"]]
        assert (
            hashlib.sha256(primary["statement"].encode()).hexdigest()
            == primary["statement_sha256"]
        )
        assert ":= by" not in primary["statement"]
        for field in (
            "invariant",
            "assumption_review",
            "non_vacuity",
            "acceptance_probe",
            "disposition",
        ):
            assert (
                result["maintained_semantic_analysis"][field]
                == topic["semantic_review"][field]
            )
        assert [row["qualified_name"] for row in result["supporting"]] == topic[
            "reviewed_theorems_qualified"
        ]["supporting_theorems"]
        assert [row["qualified_name"] for row in result["boundary"]] == topic[
            "reviewed_theorems_qualified"
        ]["boundary_theorems"]
    fisher = analyze_topic(packaged, "fep-038")["primary"]
    assert [row["names"] for row in fisher["binders"]] == [["p"], ["hp0"], ["hp1"]]
    assert [row["type_source"] for row in fisher["binders"]] == ["ℝ", "0 < p", "p < 1"]
    assert fisher["binders"][0]["visibility"] == "implicit"
    assert fisher["conclusion"] == "fep038_fisherInformation p = 1 / (p * (1 - p))"
    unique = analyze_topic(packaged, "fep-005")["primary"]
    assert unique["conclusion"].startswith("∃! k : BlkPart,")
    with pytest.raises(PositioningError, match="fully qualified"):
        inspect_theorem(packaged, "fep038_fisherInformation_eq")
    with pytest.raises(PositioningError, match="unknown topic"):
        analyze_topic(packaged, "fep-999")


def test_finite_math_extension_rejects_missing_moved_or_changed_types(packaged):
    declarations = packaged.as_dict()["theorem_analysis"]["declarations"]
    name = "FEP.DecisionRisk.finiteKL_eq_iff_common_reverse"
    row = declarations[name]
    changed = dict(declarations)
    del changed[name]
    with pytest.raises(AssertionError):
        finite_math_extension(changed)
    changed[name] = {**row, "source_owner": "unapproved.lean"}
    with pytest.raises(AssertionError):
        finite_math_extension(changed)
    changed[name] = {
        **row,
        "statement": "unapproved type",
        "statement_sha256": hashlib.sha256(b"unapproved type").hexdigest(),
    }
    with pytest.raises(AssertionError):
        finite_math_extension(changed)


def test_feedback_review_rejects_owner_and_statement_drift(packaged):
    declarations = before_resolution(
        packaged.as_dict()["theorem_analysis"]["declarations"]
    )
    feedback = feedback_extension(declarations)
    assert len(feedback) == 84
    for owner, names in FEEDBACK_THEOREMS.items():
        earlier = next(
            name
            for name, row in declarations.items()
            if row["source_owner"] == owner and name not in feedback
        )
        for name in (earlier, names[0]):
            changed = dict(declarations)
            original = changed.pop(name)
            with pytest.raises(AssertionError):
                feedback_extension(changed)
            for substitution in (
                {"source_owner": "moved.lean"},
                {"statement_sha256": "0" * 64},
                {
                    "statement": "altered statement",
                    "statement_sha256": hashlib.sha256(
                        b"altered statement"
                    ).hexdigest(),
                },
                {"namespace_variable_context": ["variable (extra : True)"]},
            ):
                changed[name] = {**original, **substitution}
                with pytest.raises(AssertionError):
                    feedback_extension(changed)
        extra = names[0] + "_unreviewed"
        with pytest.raises(AssertionError):
            feedback_extension(
                {
                    **declarations,
                    extra: {**declarations[names[0]], "qualified_name": extra},
                }
            )


def test_theorem_import_context_retains_meta_imports_and_ignores_comments():
    from fep_formal.methods import model as model_module

    source = (
        "module\n"
        "import Mathlib.Data.Nat.Basic\n"
        "public import Mathlib.Tactic.Ring\n"
        "meta import Lean.Elab.Tactic.Omega\n"
        "public meta import Lean.Meta.Tactic.NormCast\n"
        "/- public meta import Fake.CommentOnly -/\n"
        "namespace Example\n"
        "theorem actual : True := by trivial\n"
        "end Example\n"
    )
    records = json.loads(
        model_module._cached_theorem_analysis((), (("formal/specimen.lean", source),))
    )

    assert records["Example.actual"]["import_context"] == [
        "Mathlib.Data.Nat.Basic",
        "Mathlib.Tactic.Ring",
        "Lean.Elab.Tactic.Omega",
        "Lean.Meta.Tactic.NormCast",
    ]
    assert records["Example.actual"]["statement"] == "theorem actual : True"


def test_lean_signature_parser_retains_scopes_nested_binders_and_comment_offsets():
    source = """namespace Outer
variable {α : Type*} [MeasurableSpace α]
section Local
variable (ambient : α)
theorem first (x : α) (h : ∀ y : α, y = x) :
  ∀ z : α, z = x := by
  -- Fake.second is only a comment.
  exact h
end Local
theorem second (x : α) : x = x := by rfl
end Outer
namespace Other
theorem second : True := by trivial
end Other
"""
    rows = model_module._theorem_sources(source, "specimen.lean")
    first, second = rows["Outer.first"], rows["Outer.second"]
    assert first["conclusion"] == "∀ z : α, z = x"
    assert first["binders"][1]["type_source"] == "∀ y : α, y = x"
    assert len(first["context_binders"]) == 3
    assert len(second["context_binders"]) == 2
    assert rows["Other.second"]["context_binders"] == []
    assert first["statement"] in source
    duplicate = (
        source + "namespace Outer\ntheorem first : True := by trivial\nend Outer\n"
    )
    with pytest.raises(PositioningError, match="ambiguous Lean theorem"):
        model_module._theorem_sources(duplicate, "duplicate.lean")
    with pytest.raises(PositioningError, match="proof delimiter"):
        model_module._theorem_sources(
            "theorem unfinished (x : ℝ) : x = x", "invalid.lean"
        )


def test_proof_mentions_stop_before_private_and_attribute_prefixed_declarations(
    packaged,
):
    source = """namespace Example
variable (h : True)
include h
theorem first : True := by trivial
@[simp]
private theorem hidden : True := by
  exact Other.later
@[simp] protected def hiddenDefinition : Bool := true
theorem last : True := by trivial
end Example
"""
    records = model_module._theorem_sources(source, "fixture.lean")
    assert set(records) == {"Example.first", "Example.last"}
    assert records["Example.first"]["proof_source"] == "by trivial"
    assert "Other.later" not in records["Example.first"]["proof_source"]
    attributed = model_module._theorem_sources(
        "namespace Example\n@[a_theorem_attribute] theorem first : True := by trivial\nend Example\n",
        "attribute.lean",
    )
    assert attributed["Example.first"]["statement"] == "theorem first : True"
    actual = inspect_theorem(
        packaged, "FEP.GaussianPrecisionConditioning.internalConditionalKernel_variance"
    )
    assert actual["line_coordinate_kind"] == "formal_resource_file"
    fisher = analyze_topic(packaged, "fep-038")["primary"]
    assert fisher["line_coordinate_kind"] == "canonical_topic_body_literal"
    directives = [
        record["preceding_scope_directives"]
        for record in packaged.as_dict()["theorem_analysis"]["declarations"].values()
        if record["source_owner"].endswith("decision_risk.lean")
    ]
    assert "include h" in records["Example.first"]["source_context"]
    assert any(
        any(row["directive"] == "omit" for row in values) for values in directives
    )


def test_jacobi_pivots_match_full_scan_after_row_and_column_changes():
    from decimal import Decimal
    from random import Random

    from fep_formal.methods.probes import _JacobiPivots

    # Frequent exact ties, including an earlier column regaining first place.
    rng = Random(841)
    for n in (2, 3, 8, 17):
        rows = [[Decimal(0)] * n for _ in range(n)]
        pivots = _JacobiPivots(rows)
        for _ in range(100):
            expected = max(
                ((abs(rows[i][j]), i, j) for i in range(n) for j in range(i + 1, n)),
                key=lambda item: item[0],
            )
            assert pivots.largest() == expected
            _, p, q = expected
            for i in range(n):
                for j in (p, q):
                    rows[i][j] = rows[j][i] = Decimal(rng.randrange(-3, 4))
            rows[p][q] = rows[q][p] = Decimal(0)
            pivots.rotated(p, q)


def test_classical_mds_exact_distances_rank_zero_and_repeated_eigenspaces():
    two = classical_mds([[0, 0], [1, 1]])
    assert two["distances"][0][1] == math.sqrt(2)
    assert two["positive_rank"] == 1
    assert two["normalized_stress"] < 1e-14
    assert math.dist(*two["coordinates"]) == pytest.approx(math.sqrt(2), abs=1e-14)
    assert all(row[1] == 0 for row in two["coordinates"])
    for vectors in ([[1, 0]], [[1, 0], [1, 0], [1, 0]]):
        result = classical_mds(vectors)
        assert result["positive_rank"] == 0
        assert result["coordinates"] == [[0.0, 0.0]] * len(vectors)
        assert result["normalized_stress"] == 0
        assert result["explained_positive_inertia"] == 0
    triangle = classical_mds([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    assert triangle == classical_mds([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    assert triangle["positive_rank"] == 2
    assert triangle["eigenambiguity"][0]["multiplicity"] == 2
    assert triangle["normalized_stress"] < 1e-14
    assert sum(point[0] for point in triangle["coordinates"]) == pytest.approx(
        0, abs=1e-14
    )
    assert triangle["coordinates"][0][0] > 0
    from decimal import ROUND_UP, localcontext

    with localcontext() as ambient:
        ambient.prec = 4
        ambient.rounding = ROUND_UP
        ambient.Emin, ambient.Emax = -5, 5
        assert triangle == classical_mds([[1, 0, 0], [0, 1, 0], [0, 0, 1]])


@pytest.mark.parametrize(
    "vectors", [[], [[]], [[0], [0, 1]], [[True]], [[2]], [[float("nan")]], [[0.0]]]
)
def test_classical_mds_refuses_empty_malformed_or_nonbinary_carriers(vectors):
    with pytest.raises(BoundaryProbeError):
        classical_mds(vectors)


@pytest.fixture(scope="module")
def packaged():
    return build_mathematical_positioning()


def test_cross_corpus_assignments_keep_exact_features_source_passports_and_boundaries(
    packaged,
):
    from decimal import Decimal

    data = packaged.as_dict()
    cross = cross_corpus_embedding(packaged)
    assert len(cross["rows"]) == 34
    assert len(cross["coordinates"]) == 30
    assert [row["family"] for row in cross["rows"][:22]] == [
        row["family"] for row in data["family_positions"]
    ]
    assert all(
        row["evidence_status"] == "reviewed_source_statement_uncompiled"
        for row in cross["rows"][22:]
    )
    assert (
        cross["input_sha256"]["positioning.yaml"]
        == data["source_sha256"]["inputs/positioning.yaml"]
    )
    vectors = cross["vectors"]
    for i, row in enumerate(vectors):
        for j, other in enumerate(vectors):
            assert cross["projection"]["squared_distances"][i][j] == sum(
                a != b for a, b in zip(row, other, strict=True)
            )
    solver = cross["projection"]["eigensolver"]
    assert solver["converged"]
    assert Decimal(solver["offdiagonal_residual"]) <= Decimal(solver["residual_limit"])
    assert cross["projection"]["positive_rank"] > 2
    assert 0 < cross["projection"]["normalized_stress"] < 1
    assert "not assigned" in cross["assignment_boundary"]
    assert "no relation edge" in cross["relation_boundary"]
    untouched = data["authored_relations"]
    cross["rows"].clear()
    assert len(cross_corpus_embedding(packaged)["rows"]) == 34
    assert packaged.as_dict()["authored_relations"] == untouched
    policy = model_module.load_yaml(ROOT / "specs/openai-math-methods/positioning.yaml")
    policy.pop("cross_corpus")
    assert model_module._cross_corpus_model(policy, {}) is None


@pytest.mark.parametrize(
    "case",
    [
        "coordinate-duplicate",
        "coordinate-unknown",
        "family-missing",
        "family-duplicate",
        "family-domain-drift",
        "result-duplicate",
        "result-empty",
        "source-hash",
        "source-url",
        "source-escape",
        "pin",
        "status",
        "schema-bool",
    ],
)
def test_cross_corpus_refuses_malformed_rosters_and_false_source_identities(case):
    policy = copy.deepcopy(
        model_module.load_yaml(ROOT / "specs/openai-math-methods/positioning.yaml")
    )
    table = policy["cross_corpus"]
    if case == "coordinate-duplicate":
        table["coordinates"].append(table["coordinates"][0])
    elif case == "coordinate-unknown":
        table["upstream_results"][0]["features"].append("domain:unknown")
    elif case == "family-missing":
        table["fep_family_features"].pop()
    elif case == "family-duplicate":
        table["fep_family_features"].append(table["fep_family_features"][0])
    elif case == "family-domain-drift":
        table["fep_family_features"][0]["features"].remove("domain:analysis")
    elif case == "result-duplicate":
        table["upstream_results"].append(table["upstream_results"][0])
    elif case == "result-empty":
        table["upstream_results"].clear()
    elif case == "source-hash":
        table["upstream_results"][0]["source_sha256"] = "not-a-hash"
    elif case == "source-url":
        table["upstream_results"][0]["source_url"] = (
            "https://github.com/openai/math/blob/main/source.tex"
        )
    elif case == "source-escape":
        table["upstream_results"][0]["source_path"] = "../source.tex"
    elif case == "pin":
        table["upstream_pin"]["commit"] = "main"
    elif case == "status":
        table["upstream_results"][0]["status"] = "locally_verified"
    else:
        table["schema_version"] = True
    with pytest.raises(PositioningError):
        model_module._validate_cross_corpus(table, policy)


def test_repository_source_paths_are_posix_identities_on_every_host(monkeypatch):
    policy = model_module.load_yaml(ROOT / "specs/openai-math-methods/positioning.yaml")
    table = policy["cross_corpus"]
    path = table["upstream_results"][0]["source_path"]
    assert str(PureWindowsPath(path)) != path
    monkeypatch.setattr(model_module, "Path", PureWindowsPath)
    model_module._validate_cross_corpus(table, policy)
    for invalid in (
        path.replace("/", "\\"),
        "/" + path,
        "../" + path,
        "./" + path,
        "C:/" + path,
        "C:" + path,
    ):
        altered = copy.deepcopy(table)
        altered["upstream_results"][0]["source_path"] = invalid
        altered["upstream_results"][0]["source_url"] = (
            table["upstream_pin"]["repository_url"]
            + "/blob/"
            + table["upstream_pin"]["commit"]
            + "/"
            + invalid
        )
        with pytest.raises(PositioningError, match="source URL/path"):
            model_module._validate_cross_corpus(altered, policy)


def test_installed_and_checkout_models_preserve_canonical_values_and_explicit_origins(
    packaged,
):
    checkout = build_mathematical_positioning(ROOT)
    package_data, checkout_data = packaged.as_dict(), checkout.as_dict()
    assert packaged.origin is SourceOrigin.INSTALLED_PACKAGE
    assert checkout.origin is SourceOrigin.CHECKOUT
    for field in (
        "topics",
        "authored_relations",
        "family_positions",
        "continuous_scope",
        "feature_embedding",
    ):
        assert package_data[field] == checkout_data[field]
    package_hashes, checkout_hashes = (
        package_data["source_sha256"],
        checkout_data["source_sha256"],
    )
    assert set(package_hashes) - set(checkout_hashes) == {"data/topics.yaml"}
    assert {key: package_hashes[key] for key in checkout_hashes} == checkout_hashes
    assert package_data["counts"]["topics"] == len(packaged.metadata.topic_ids) == 168
    assert package_data["package_version"] == __version__
    assert package_data["counts"]["families"] == 22
    assert any(edge.kind is EdgeKind.FORMAL_PAIRING for edge in packaged.graph.edges)
    assert package_data["authored_relations"] == yaml.safe_load(
        (ROOT / "config/formalism_relations.yaml").read_text()
    )
    assert [row["semantic_review"] for row in package_data["topics"]] == yaml.safe_load(
        (ROOT / "config/theorem_maturity.yaml").read_text()
    )["topics"]
    assert all(not Path(name).is_absolute() for name in package_data["source_sha256"])


@pytest.mark.parametrize(
    "owner",
    [
        "catalogue/registry.py",
        "catalogue/schema.py",
        "formal/manifest.py",
        "verification/_jsonutil.py",
    ],
)
def test_foreign_checkout_refuses_changed_source_defining_python(tmp_path, owner):
    """Hashing a foreign owner never licenses applying different imported code."""
    for source in model_module._source_paths(
        ROOT, model_module._input_paths(ROOT)
    ).values():
        target = tmp_path / source.relative_to(ROOT)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source.read_bytes())
    assert build_mathematical_positioning(tmp_path).origin is SourceOrigin.CHECKOUT
    changed = tmp_path / "src/fep_formal" / owner
    # If accidentally executed, this is a real failure, not a harmless comment.
    changed.write_bytes(
        changed.read_bytes() + b"\nraise RuntimeError('foreign owner executed')\n"
    )
    with pytest.raises(PositioningError, match="disagree with imported runtime"):
        build_mathematical_positioning(tmp_path)


@pytest.mark.parametrize(
    "validator", ["catalogue/semantics.py", "verification/_jsonutil.py"]
)
def test_previously_imported_validator_cannot_be_rebound_to_changed_owner_bytes(
    tmp_path,
    validator,
):
    """Use a real copied package, cached import, and subsequent executable mutation."""
    source_root = tmp_path / "isolated-source"
    copied = source_root / "fep_formal"
    shutil.copytree(
        ROOT / "src/fep_formal",
        copied,
        ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
    )
    probe = f"""
import pathlib, sys
sys.path.insert(0, {str(source_root)!r})
import importlib
importlib.import_module("fep_formal." + {validator.removesuffix(".py").replace("/", ".")!r})
owner = pathlib.Path({str(copied / validator)!r})
owner.write_bytes(owner.read_bytes() + b"\\nraise RuntimeError('changed validator executed')\\n")
from fep_formal.methods import PositioningError, build_mathematical_positioning
try:
    build_mathematical_positioning()
except PositioningError as error:
    assert {validator!r} in str(error)
    assert 'disagree with imported runtime' in str(error)
else:
    raise AssertionError('cached validator was labeled with changed owner bytes')
"""
    subprocess.run(
        [sys.executable, "-I", "-c", probe],
        cwd=tmp_path,
        check=True,
        capture_output=True,
        text=True,
    )


def test_exact_query_index_replays_and_detaches_every_row(packaged):
    source = packaged.as_dict()
    for topic in source["topics"]:
        assert inspect_topic(packaged, topic["id"]) == topic
    for family in source["family_positions"]:
        key = family["family"]
        actual = inspect_family(packaged, key)
        assert actual == {
            **family,
            "topic_ids": [
                row["id"] for row in source["topics"] if row["family"] == key
            ],
        }
    for name, statement in source["theorem_analysis"]["declarations"].items():
        actual = inspect_theorem(packaged, name)
        assert actual == statement
        actual["binders"].clear()
    sample = inspect_topic(packaged, "fep-038")
    sample["semantic_review"].clear()
    sample_name = sample["primary_theorem_qualified"]
    assert (
        inspect_theorem(packaged, sample_name)
        == source["theorem_analysis"]["declarations"][sample_name]
    )
    assert inspect_topic(packaged, "fep-038")["semantic_review"]
    assert model_module.inspect_ontology(packaged) == source["ontology"]
    assert packaged.as_dict() == source
    with pytest.raises(PositioningError, match="unknown fully qualified"):
        inspect_theorem(packaged, "zzzzzzzzzz")


def test_detached_views_and_exact_queries_do_not_mutate_retained_model(packaged):
    data = packaged.as_dict()
    data["topics"].clear()
    assert len(packaged.as_dict()["topics"]) == 168
    topic = inspect_topic(packaged, "fep-038")
    assert topic["primary_theorem_qualified"].startswith("fep_fep038.FEP038.")
    assert (
        topic["mathematical_context"]["classification_scope"]
        == "inherited_family_context"
    )
    family = inspect_family(packaged, "core-information-geometry")
    assert "fep-038" in family["topic_ids"]
    assert positioning_neighbors(packaged, family["family"], 2)
    for operation, identity in (
        (inspect_topic, "fep-999"),
        (inspect_family, "unknown"),
        (positioning_neighbors, "unknown"),
    ):
        with pytest.raises(PositioningError):
            operation(packaged, identity)


@pytest.mark.parametrize(
    "failure",
    [
        "duplicate_key",
        "invalid_yaml",
        "unknown_family",
        "unknown_domain",
        "unknown_topic",
        "missing_topic",
        "dangling_witness",
        "maturity_drift",
        "bool_schema",
    ],
)
def test_package_resources_refuse_malformed_or_drifting_inputs(
    tmp_path, monkeypatch, failure
):
    paths = {}
    for name, source in model_module._input_paths(None).items():
        target = tmp_path / name
        target.write_bytes(source.read_bytes())
        paths[name] = target
    policy_path = paths["positioning.yaml"]
    if failure == "duplicate_key":
        policy_path.write_text("schema_version: 1\nschema_version: 1\n")
    elif failure == "invalid_yaml":
        policy_path.write_text("families: [unterminated\n")
    elif failure in {"unknown_family", "unknown_domain", "bool_schema"}:
        document = yaml.safe_load(policy_path.read_text())
        if failure == "unknown_family":
            document["families"][0]["family"] = "unknown-family"
        elif failure == "unknown_domain":
            document["families"][0]["domains"].append("unreviewed-domain")
        else:
            document["schema_version"] = True
        policy_path.write_text(yaml.safe_dump(document))
    elif failure in {"unknown_topic", "missing_topic"}:
        path = paths["catalogue_metadata.yaml"]
        document = yaml.safe_load(path.read_text())
        if failure == "unknown_topic":
            document["topics"][0]["id"] = "fep-999"
        else:
            document["topics"].pop()
        path.write_text(yaml.safe_dump(document))
    elif failure == "dangling_witness":
        path = paths["formalism_relations.yaml"]
        document = yaml.safe_load(path.read_text())
        document["edges"][0]["witness"] = "Imagined.Native.theorem"
        path.write_text(yaml.safe_dump(document))
    else:
        path = paths["theorem_maturity.yaml"]
        document = yaml.safe_load(path.read_text())
        document["topics"][0]["invariant"] = (
            "Changed interpretation without catalogue refresh."
        )
        path.write_text(yaml.safe_dump(document))
    monkeypatch.setattr(model_module, "_input_paths", lambda _root: paths)
    with pytest.raises(ValueError):
        build_mathematical_positioning()


def test_package_copies_have_exact_read_only_canonical_parity(tmp_path):
    assert package_resource_drift(ROOT) == ()
    for name, owner in model_module.RESOURCE_OWNERS.items():
        source, generated = tmp_path / owner, tmp_path / "src/fep_formal/data" / name
        source.parent.mkdir(parents=True, exist_ok=True)
        generated.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes((ROOT / owner).read_bytes())
        generated.write_bytes(source.read_bytes())
    assert package_resource_drift(tmp_path) == ()
    target = tmp_path / "src/fep_formal/data/positioning.yaml"
    target.write_bytes(target.read_bytes() + b"\n")
    before = (target.stat().st_mtime_ns, target.read_bytes())
    assert package_resource_drift(tmp_path) == (target,)
    assert (target.stat().st_mtime_ns, target.read_bytes()) == before


def test_full_export_and_exact_freshness_refuse_byte_drift_without_repair(
    packaged, tmp_path
):
    output = tmp_path / "analysis"
    paths = export_mathematical_positioning(packaged, output)
    assert {
        "positioning.json",
        "positioning.md",
        "ontology-trace.json",
        "formal-exchange.json",
        "visual-model.json",
        "mathematical-map.html",
    } <= {path.name for path in paths}
    assert len([path for path in paths if path.suffix == ".svg"]) == 13
    assert mathematical_positioning_drift(packaged, output) == ()
    html = output / "mathematical-map.html"
    data = html.read_bytes()
    html.write_bytes(data + b" ")
    before = html.stat().st_mtime_ns
    assert html in mathematical_positioning_drift(packaged, output)
    assert html.read_bytes() == data + b" " and html.stat().st_mtime_ns == before
    assert "installed_package" in (output / "positioning.md").read_text()
    missing = tmp_path / "absent"
    assert mathematical_positioning_drift(packaged, missing)
    assert not missing.exists()


def test_ontology_export_is_the_reviewed_source_snapshot(packaged, tmp_path):
    """Recompute the assignment digest from the public pair alone."""
    output = tmp_path / "trace"
    # Alter a detached search result before exporting. Both the selected and
    # expanded vocabulary must remain intact in their respective products.
    data = packaged.as_dict()
    assert len(data["ontology"]["gnn_labels"]) == 65
    data["ontology"]["gnn_labels"].clear()
    data["ontology"]["links"].clear()
    export_mathematical_positioning(packaged, output)
    path = output / "ontology-trace.json"
    exchange = (output / "formal-exchange.json").read_bytes()
    assert (
        exchange
        == (ROOT / "specs/ontology-bridge/fixtures/formal-exchange.json").read_bytes()
    )
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    visual = json.loads((output / "visual-model.json").read_bytes())
    assert visual["ontology"]["trace_sha256"] == digest
    page = (output / "mathematical-map.html").read_text(encoding="utf-8")
    assert f"Trace SHA-256 <code>{digest}</code>" in page
    markdown = (output / "positioning.md").read_text(encoding="utf-8")
    for name in ("ontology-trace.json", "formal-exchange.json"):
        assert page.count(f'href="{name}" download') == 1
        assert markdown.count(f"]({name})") == 1
    trace = json.loads(path.read_bytes())
    assert trace["schema"] == "fep-formal/ontology-trace/v1"
    policy = trace["policy"]
    assert policy == yaml.safe_load(
        (ROOT / "specs/ontology-bridge/links.yaml").read_bytes()
    )
    assert hashlib.sha256(exchange).hexdigest() == policy["exchange_sha256"]
    assert len(policy["gnn_labels"]) == 13
    assert trace["analysis_boundary"] == data["theorem_analysis"]["analysis_boundary"]
    expected = {
        name for row in policy["links"].values() for name in row["declarations"]
    }
    assert trace["declarations"].keys() == expected
    bindings = {}
    for name, row in trace["declarations"].items():
        source = data["theorem_analysis"]["declarations"][name]
        assert row == {key: source[key] for key in row}
        bindings[name] = [
            row["source_owner"],
            row["statement"],
            row["namespace_variable_context"],
        ]
    assert trace["owners_sha256"] == {
        owner: hashlib.sha256((ROOT / owner).read_bytes()).hexdigest()
        for owner, _, _ in bindings.values()
    }
    digest = policy.pop("bindings_sha256")
    body = json.dumps(
        {"policy": policy, "declarations": bindings},
        sort_keys=True,
        separators=(",", ":"),
    ).encode()
    assert hashlib.sha256(body).hexdigest() == digest
    assert trace["joint_policy"] == data["ontology"]["experiments"]["joint_policy"]
    assert trace["experiment_scope"] == data["ontology"]["experiments"]["scope"]
    for key, term in (
        ("VFE", "term-variational-free-energy"),
        ("EFE", "term-expected-free-energy"),
        ("GFE", "term-generalized-free-energy"),
    ):
        assert trace["illustrations"][key] in policy["links"][term]["declarations"]
    for product in (path, output / "formal-exchange.json"):
        product.write_bytes(product.read_bytes() + b" ")
    before = path.stat().st_mtime_ns
    assert set(mathematical_positioning_drift(packaged, output)) == {
        path,
        output / "formal-exchange.json",
    }
    assert path.stat().st_mtime_ns == before


def test_standalone_projection_does_not_inherit_download_links(packaged):
    from fep_formal.methods.projection import render_markdown
    from fep_formal.methods.visualization import projection_bytes

    products = mathematical_positioning_bytes(packaged)
    visual = json.loads(products[Path("visual-model.json")])
    assert visual["ontology"]["trace_sha256"]
    standalone = projection_bytes(visual)
    page = standalone[Path("mathematical-map.html")].decode()
    markdown = render_markdown(json.loads(products[Path("positioning.json")]))
    for name in ("ontology-trace.json", "formal-exchange.json"):
        assert Path(name) not in standalone
        assert f'href="{name}"' not in page and f"]({name})" not in markdown
    assert 'id="ontology-data"' not in page


def test_representation_is_deterministic_and_contains_all_contracts(packaged):
    products = mathematical_positioning_bytes(packaged)
    assert products == mathematical_positioning_bytes(packaged)
    markdown = products[Path("positioning.md")].decode()
    for topic in packaged.as_dict()["topics"]:
        review = topic["semantic_review"]
        for field in (
            "invariant",
            "assumption_review",
            "non_vacuity",
            "acceptance_probe",
        ):
            assert review[field] in markdown


def test_markdown_fences_exact_namespace_context_and_rejects_raw_brackets(
    packaged, tmp_path
):
    import importlib.util

    from fep_formal.methods.projection import render_markdown

    spec = importlib.util.spec_from_file_location(
        "methods_markdown_hygiene", ROOT / "docs/md_hygiene.py"
    )
    assert spec is not None and spec.loader is not None
    hygiene = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(hygiene)
    data = packaged.as_dict()
    markdown = render_markdown(data)
    contexts = [
        data["theorem_analysis"]["declarations"][topic["primary_theorem_qualified"]][
            "namespace_variable_context"
        ]
        for topic in data["topics"]
    ]
    context = next(values for values in contexts if "[" in "\n".join(values))
    exact_context = "\n".join(context)
    fenced = f"Namespace variable context:\n\n```lean\n{exact_context}\n```"
    assert fenced in markdown
    assert "Source-grounded semantic analysis: Source-grounded" not in markdown
    path = tmp_path / "positioning.md"
    path.write_text(markdown, encoding="utf-8")
    assert hygiene.lint_file(path, max_line=None, strict=True) == []
    path.write_text(
        markdown.replace(fenced, "Namespace variable context: " + exact_context, 1),
        encoding="utf-8",
    )
    assert any(
        "orphan bracket" in issue
        for issue in hygiene.lint_file(path, max_line=None, strict=True)
    )


def test_boundary_probes_preserve_support_and_float_range_failures():
    assert bernoulli_fisher(0.5) == 4
    for parameter in (0.0, 1.0, math.nan, 1e-320):
        with pytest.raises(BoundaryProbeError):
            bernoulli_fisher(parameter)
    assert finite_kl_totalized((1, 0), (0, 1)) == 1
    assert extended_kl((1, 0), (0, 1)) == math.inf
    expected = -math.log(1e-320)
    assert finite_kl_totalized((1, 0), (1e-320, 1)) == pytest.approx(expected)
    assert extended_kl((1, 0), (1e-320, 1)) == pytest.approx(expected)


def test_cli_methods_branch_is_portable_and_explicit_roots_fail_closed(
    tmp_path, monkeypatch, capsys
):
    monkeypatch.delenv("FEP_FORMAL_PROJECT_ROOT", raising=False)
    monkeypatch.setattr(cli, "project_root", lambda: tmp_path)
    assert cli.main(["methods", "inspect", "--topic", "fep-038"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["source_origin"] == "installed_package"
    assert payload["package_version"] == __version__
    assert payload["result"]["id"] == "fep-038"
    assert cli.main(["methods", "analyze", "fep-038"]) == 0
    analysis = json.loads(capsys.readouterr().out)["result"]
    assert analysis["primary"]["binders"][1]["type_source"] == "0 < p"
    assert cli.main(["methods", "theorem", analysis["primary"]["qualified_name"]]) == 0
    assert json.loads(capsys.readouterr().out)["result"] == analysis["primary"]
    assert cli.main(["methods", "embedding"]) == 0
    assert len(json.loads(capsys.readouterr().out)["result"]["rows"]) == 34
    assert cli.main(["methods", "neighbors", "unknown"]) == 1
    assert json.loads(capsys.readouterr().out)["status"] == "error"
    assert cli.main(["--project-root", str(tmp_path), "methods", "inspect"]) == 1
    assert json.loads(capsys.readouterr().out)["status"] == "error"
    assert "FEP_FORMAL_PROJECT_ROOT" not in os.environ


def test_map_value_cli_reads_joint_counts_without_a_catalogue(tmp_path, capsys):
    # The explicit root has no catalogue owners. Input-driven commands still work.
    command = ["--project-root", str(tmp_path), "methods", "map-value", "--counts"]
    assert cli.main([*command, "[[7, 1], [2, 5]]"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["status"] == "ok"
    assert report["source_origin"] == "numerical-input"
    assert report["result"] == {
        "total_count": 15,
        "fixed_success_count": 9,
        "observed_success_count": 12,
        "common_optimal_classes": [],
        "gain": {"numerator": 1, "denominator": 5},
    }

    assert cli.main([*command, "[[2, 2], [0, 4], [0, 0]]"]) == 0
    tied = json.loads(capsys.readouterr().out)["result"]
    assert tied["common_optimal_classes"] == [1]
    assert tied["gain"] == {"numerator": 0, "denominator": 1}


@pytest.mark.parametrize(
    "invalid", ["[", "1", "[1, 2]", "[[1.5]]", "[[true]]", "[[1], []]"]
)
def test_map_value_cli_returns_structured_input_errors(invalid, capsys):
    assert cli.main(["methods", "map-value", "--counts", invalid]) == 1
    assert json.loads(capsys.readouterr().out)["status"] == "error"


def test_cli_checks_a_supplied_channel_witness_without_a_checkout(tmp_path, capsys):
    command = [
        "--project-root",
        str(tmp_path),
        "methods",
        "check-garbling",
        "--source",
        "[[3,1,0],[0,2,2]]",
        "--target",
        "[[14,10],[4,20]]",
        "--postprocessor",
    ]
    assert cli.main([*command, "[[2,1],[1,2],[0,3]]"]) == 0
    passed = json.loads(capsys.readouterr().out)
    assert passed["source_origin"] == "numerical-input"
    assert passed["result"]["matches"] is True
    assert passed["result"]["first_mismatch"] is None
    assert passed["result"]["simulated_counts"] == [[7, 5], [2, 10]]

    assert cli.main([*command, "[[1,2],[1,2],[0,3]]"]) == 0
    rejected = json.loads(capsys.readouterr().out)
    assert rejected["status"] == "ok"
    assert rejected["result"]["matches"] is False
    assert rejected["result"]["first_mismatch"] == {
        "input_index": 0,
        "output_index": 0,
        "expected": {"numerator": 7, "denominator": 12},
        "simulated": {"numerator": 1, "denominator": 3},
    }

    assert cli.main([*command, "[[0,0],[0,0],[0,0]]"]) == 1
    assert json.loads(capsys.readouterr().out)["status"] == "error"


def test_decision_value_cli_reports_exact_loss_reduction(tmp_path, capsys):
    command = [
        "--project-root",
        str(tmp_path),
        "methods",
        "decision-value",
        "--counts",
        "[[7, 1], [2, 5]]",
        "--losses",
    ]
    assert cli.main([*command, "[[0, 2, 1], [6, 0, 1]]"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["source_origin"] == "numerical-input"
    assert report["result"] == {
        "total_count": 15,
        "fixed_loss_sum": 15,
        "observed_loss_sum": 10,
        "common_optimal_actions": [],
        "gain": {"numerator": 1, "denominator": 3},
    }
    assert cli.main([*command, "[[0, 1], [1, 0]]"]) == 0
    assert json.loads(capsys.readouterr().out)["result"]["gain"] == {
        "numerator": 1,
        "denominator": 5,
    }


def test_decision_value_cli_distinguishes_observation_resolutions(capsys):
    command = [
        "methods",
        "decision-value",
        "--counts",
        "[[5, 0], [0, 3], [1, 5]]",
        "--losses",
        "[[0, 4, 1], [6, 0, 1]]",
        "--groups",
    ]
    assert cli.main([*command, "[2, 2, 7]"]) == 0
    result = json.loads(capsys.readouterr().out)["result"]
    assert result["group_labels"] == [2, 7]
    assert result["grouped_loss_sum"] == 12
    assert result["group_gain"] == {"numerator": 1, "denominator": 7}
    assert result["refinement_gain"] == {"numerator": 4, "denominator": 7}
    assert result["gain"] == {"numerator": 5, "denominator": 7}

    for invalid in ("[0, false, 1]", "[0, 1]", "null"):
        assert cli.main([*command, invalid]) == 1
        assert json.loads(capsys.readouterr().out)["status"] == "error"


def test_decision_value_cli_evaluates_and_validates_a_noisy_signal(capsys):
    command = [
        "methods",
        "decision-value",
        "--counts",
        "[[4,1],[1,4]]",
        "--losses",
        "[[0,1],[1,0]]",
        "--channel",
    ]
    assert cli.main([*command, "[[3,1],[1,3]]"]) == 0
    value = json.loads(capsys.readouterr().out)["result"]
    assert value["output_counts"] == [[13, 7], [7, 13]]
    assert value["scaled_channel_loss_sum"] == 14
    assert value["channel_risk"] == {"numerator": 7, "denominator": 20}
    assert (
        value["channel_gain"]
        == value["refinement_gain"]
        == {
            "numerator": 3,
            "denominator": 20,
        }
    )
    assert value["common_optimal_actions_by_output"] == [[], []]

    assert cli.main([*command, "[[3,1],[1,2]]"]) == 1
    assert json.loads(capsys.readouterr().out)["status"] == "error"
    with pytest.raises(SystemExit) as error:
        cli.main([*command, "[[3,1],[1,3]]", "--groups", "[0,1]"])
    assert error.value.code == 2


@pytest.mark.parametrize("losses", ["[", "[[1, 2]]", "[[2, 3], [1, false]]"])
def test_decision_value_cli_reports_invalid_losses(losses, capsys):
    assert (
        cli.main(
            ["methods", "decision-value", "--counts", "[[2, 1]]", "--losses", losses]
        )
        == 1
    )
    assert json.loads(capsys.readouterr().out)["status"] == "error"


def test_installed_wheel_methods_run_without_checkout_or_sibling_imports(tmp_path):
    """Build real wheel bytes and exercise public API/CLI in an isolated interpreter."""
    uv = shutil.which("uv")
    assert uv is not None
    dist = tmp_path / "dist"
    subprocess.run(
        [uv, "build", "--out-dir", str(dist)],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    )
    wheel = next(dist.glob("fep_formal-*.whl"))
    environment = tmp_path / "venv"
    clean_env = {
        key: value
        for key, value in os.environ.items()
        if key not in {"PYTHONPATH", "PYTHONHOME", "VIRTUAL_ENV"}
        and not key.startswith("FEP_FORMAL_")
    }
    subprocess.run(
        [uv, "venv", "--python", sys.executable, str(environment)],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    scripts = environment / ("Scripts" if os.name == "nt" else "bin")
    python = scripts / ("python.exe" if os.name == "nt" else "python")
    subprocess.run(
        [uv, "pip", "install", "--python", str(python), str(wheel)],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    output = tmp_path / "installed-analysis"
    probe = f"""
import json, pathlib, sys, fep_formal
from fep_formal.methods import build_mathematical_positioning, inspect_topic, export_mathematical_positioning, mathematical_positioning_drift
from fep_formal.methods import finite_expectation, log_partition, exponential_tilt, gibbs_duality_diagnostics
from fep_formal.methods import check_channel_garbling, finite_channel_decision_value, finite_decision_value, finite_grouped_decision_value, finite_map_value, load_packaged_formalism_query
from fep_formal.methods import channel_deficiency, check_channel_deficiency, check_channel_separation, find_channel_garbling
assert pathlib.Path(fep_formal.__file__).resolve().is_relative_to(pathlib.Path({str(environment)!r}).resolve())
assert not any(p and pathlib.Path(p).is_relative_to(pathlib.Path({str(ROOT)!r})) for p in sys.path)
model = build_mathematical_positioning()
assert model.origin.value == 'installed_package'
assert load_packaged_formalism_query().as_dict() == model.as_dict()
from fep_formal.methods import inspect_ontology
links = inspect_ontology(model, 'ExpectedFreeEnergy')
assert set(links['links']) == {{'term-expected-free-energy'}}
assert links['vocabulary']['term-expected-free-energy']['term'] == 'Expected Free Energy'
assert len(inspect_ontology(model)['vocabulary']) == 27
assert inspect_ontology(model)['experiments']['verified_products'] == 112
assert inspect_ontology(model, example='null-cell')['calculation']['derived']['bayes_reverse'][1] is None
assert inspect_ontology(model, 'GeneralizedFreeEnergy')['gnn_labels'] == dict(GeneralizedFreeEnergy='absent')
assert len(model.metadata.topic_ids) == 168
assert inspect_topic(model, 'fep-038')['primary_theorem_qualified'].startswith('fep_fep038.FEP038.')
assert finite_expectation((0.25, 0.75), (0.0, 4.0)) == 3.0
assert log_partition((0.25, 0.75), (0.0, 0.0)) == 0.0
assert exponential_tilt((0.25, 0.75), (0.0, 0.0)) == (0.25, 0.75)
assert finite_map_value([[7, 1], [2, 5]]).gain.as_integer_ratio() == (1, 5)
assert finite_decision_value([[7, 1], [2, 5]], [[0, 2, 1], [6, 0, 1]]).gain.as_integer_ratio() == (1, 3)
grouped = finite_grouped_decision_value([[5, 0], [0, 3], [1, 5]], [[0, 4, 1], [6, 0, 1]], [0, 0, 1])
assert (grouped.fixed_loss_sum, grouped.grouped_loss_sum, grouped.observed_loss_sum) == (14, 12, 4)
assert grouped.group_gain + grouped.refinement_gain == grouped.gain
channel = finite_channel_decision_value([[4,1],[1,4]], [[0,1],[1,0]], [[3,1],[1,3]])
assert channel.channel_risk.as_integer_ratio() == (7, 20)
assert check_channel_garbling([[1,0],[0,1]], [[3,1],[1,3]], [[6,2],[2,6]]).matches
source, target = [[3,1],[1,3]], [[5,3],[3,5]]
witness = find_channel_garbling(source, target).postprocessor
assert check_channel_garbling(source, target, witness).matches
approximate = channel_deficiency([[5,3],[3,5]], [[3,1],[1,3]])
assert approximate.distance.as_integer_ratio() == (1, 8)
assert check_channel_deficiency([[5,3],[3,5]], [[3,1],[1,3]], approximate.postprocessor, approximate.payoffs).is_optimal
certificate = find_channel_garbling(target, source).separation
assert check_channel_separation(target, source, certificate.payoffs).separates
diagnostic = gibbs_duality_diagnostics((0.25, 0.75), (0.25, 0.75), (0.0, 0.0))
assert abs(diagnostic['duality_gap']) < 1e-14
assert diagnostic['identity_within_roundoff'] is True
root = pathlib.Path({str(output)!r})
paths = export_mathematical_positioning(model, root)
assert mathematical_positioning_drift(model, root) == ()
print(json.dumps({{'topics':len(model.metadata.topic_ids), 'artifacts':len(paths)}}))
"""
    subprocess.run(
        [str(python), "-I", "-c", probe],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    if os.name != "nt":
        alias = tmp_path / "environment-alias"
        alias.symlink_to(environment, target_is_directory=True)
        alias_probe = probe.replace(str(environment), str(alias)).replace(
            str(output), str(tmp_path / "alias-analysis")
        )
        subprocess.run(
            [str(alias / "bin/python"), "-I", "-c", alias_probe],
            cwd=tmp_path,
            env=clean_env,
            check=True,
            capture_output=True,
            text=True,
        )
    console = scripts / ("fep-formal.exe" if os.name == "nt" else "fep-formal")
    result = subprocess.run(
        [str(console), "methods", "inspect", "--family", "core-information-geometry"],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    assert json.loads(result.stdout)["source_origin"] == "installed_package"
    found = subprocess.run(
        [
            str(console),
            "methods",
            "find-garbling",
            "--source",
            "[[1],[1]]",
            "--target",
            "[[1,0],[0,1]]",
        ],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    assert json.loads(found.stdout)["result"]["separation"]["separates"] is True
    gibbs_result = subprocess.run(
        [
            str(console),
            "methods",
            "gibbs",
            "--candidate",
            "[0.25, 0.75]",
            "--reference",
            "[0.25, 0.75]",
            "--potential",
            "[0.0, 0.0]",
        ],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    gibbs_report = json.loads(gibbs_result.stdout)
    assert gibbs_report["source_origin"] == "numerical-input"
    assert gibbs_report["result"]["identity_within_roundoff"] is True
    assert abs(gibbs_report["result"]["duality_gap"]) < 1e-14
    decision = subprocess.run(
        [str(console), "methods", "map-value", "--counts", "[[7, 1], [2, 5]]"],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    assert json.loads(decision.stdout)["result"]["gain"] == {
        "numerator": 1,
        "denominator": 5,
    }
    cost = subprocess.run(
        [
            str(console),
            "methods",
            "decision-value",
            "--counts",
            "[[7, 1], [2, 5]]",
            "--losses",
            "[[0, 2, 1], [6, 0, 1]]",
        ],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    assert json.loads(cost.stdout)["result"]["gain"] == {
        "numerator": 1,
        "denominator": 3,
    }
    grouped = subprocess.run(
        [
            str(console),
            "methods",
            "decision-value",
            "--counts",
            "[[5,0],[0,3],[1,5]]",
            "--losses",
            "[[0,4,1],[6,0,1]]",
            "--groups",
            "[0,0,1]",
        ],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    assert json.loads(grouped.stdout)["result"]["refinement_gain"] == {
        "numerator": 4,
        "denominator": 7,
    }
    before = {
        path.relative_to(output): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in output.rglob("*")
        if path.is_file()
    }
    subprocess.run(
        [str(console), "methods", "check", "--output-root", str(output)],
        cwd=tmp_path,
        env=clean_env,
        check=True,
        capture_output=True,
        text=True,
    )
    after = {
        path.relative_to(output): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in output.rglob("*")
        if path.is_file()
    }
    assert before == after


@pytest.fixture
def installed_query_record(tmp_path, monkeypatch):
    """Real filesystem/stdlib distribution metadata for the integrity boundary.

    Full canonical joins and cold installed imports have their separate tests.
    This fixture narrows only the consumed-file roster, never the hash checks.
    """
    from importlib import metadata

    package = tmp_path / "fep_formal"
    data = package / "data"
    data.mkdir(parents=True)
    resource = data / "formalism_relations.yaml"
    resource.write_text(
        "schema_version: 2\nedges: [{source: fep-013, target: fep-002, kind: conceptual, rationale: original}]\n"
    )
    owner = package / "owner.py"
    owner.write_text("# fixture-owned Python bytes\n")
    metadata_root = tmp_path / "fep_formal-1.0.dist-info"
    metadata_root.mkdir()
    (metadata_root / "METADATA").write_text(
        "Metadata-Version: 2.4\nName: fep_formal\nVersion: 1.0\n"
    )
    record = metadata_root / "RECORD"
    rows = []
    for path in (owner, resource):
        raw = path.read_bytes()
        rows.append(
            (
                path.relative_to(tmp_path).as_posix(),
                "sha256="
                + base64.urlsafe_b64encode(hashlib.sha256(raw).digest())
                .rstrip(b"=")
                .decode(),
                str(len(raw)),
            )
        )
    rows.append((record.relative_to(tmp_path).as_posix(), "", ""))
    output = io.StringIO()
    csv.writer(output, lineterminator="\n").writerows(rows)
    record.write_text(output.getvalue())
    monkeypatch.setattr(
        metadata, "distribution", lambda name: metadata.PathDistribution(metadata_root)
    )
    monkeypatch.setattr(model_module, "files", lambda name: package)
    monkeypatch.setattr(model_module, "_input_paths", lambda root: {})
    monkeypatch.setattr(
        model_module, "_source_paths", lambda root, inputs: {"fixture": resource}
    )
    return package, resource, owner, record, rows


def test_installed_query_record_binds_actual_resource_and_python_bytes(
    installed_query_record,
):
    _package, resource, owner, record, _ = installed_query_record
    before = {path: path.read_bytes() for path in (resource, owner, record)}
    binding = model_module._installed_query_binding()
    assert len(binding[1]) == 2
    assert {row[0] for row in binding[1]} == {
        "fep_formal/owner.py",
        "fep_formal/data/formalism_relations.yaml",
    }
    assert before == {path: path.read_bytes() for path in before}


@pytest.mark.parametrize(
    "corruption",
    [
        "resource_omission",
        "coherent_rationale",
        "restored_mtime",
        "missing_resource",
        "missing_record",
        "malformed_record",
        "duplicate_member",
        "missing_member",
        "bad_hash",
        "bad_size",
        "extra_python",
        "foreign_distribution",
        "foreign_member_path",
        "distribution_missing",
    ],
)
def test_installed_query_record_refuses_actual_corruption(
    installed_query_record, monkeypatch, tmp_path, corruption
):
    from importlib import metadata

    package, resource, _owner, record, rows = installed_query_record
    if corruption in {"resource_omission", "coherent_rationale", "restored_mtime"}:
        before = resource.stat()
        raw = resource.read_bytes()
        if corruption == "resource_omission":
            resource.write_text("schema_version: 2\nedges: []\n")
        elif corruption == "coherent_rationale":
            resource.write_bytes(raw.replace(b"original", b"modified"))
        else:
            resource.write_bytes(raw.replace(b"original", b"Original"))
            os.utime(resource, ns=(before.st_atime_ns, before.st_mtime_ns))
            assert (
                resource.stat().st_size == before.st_size
                and resource.stat().st_mtime_ns == before.st_mtime_ns
            )
    elif corruption == "missing_resource":
        resource.unlink()
    elif corruption == "missing_record":
        record.unlink()
    elif corruption == "malformed_record":
        record.write_text("single-field\n")
    elif corruption in {"duplicate_member", "missing_member", "bad_hash", "bad_size"}:
        changed = [list(row) for row in rows]
        if corruption == "duplicate_member":
            changed.append(list(changed[1]))
        elif corruption == "missing_member":
            changed.pop(1)
        elif corruption == "bad_hash":
            changed[1][1] = "sha256=invalid"
        else:
            changed[1][2] = "0"
        output = io.StringIO()
        csv.writer(output, lineterminator="\n").writerows(changed)
        record.write_text(output.getvalue())
    elif corruption == "extra_python":
        (package / "unrecorded.py").write_text("# not in the installed record\n")
    elif corruption == "foreign_member_path":
        foreign = tmp_path / "foreign-resource.yaml"
        foreign.write_bytes(resource.read_bytes())
        monkeypatch.setattr(
            model_module, "_source_paths", lambda root, inputs: {"fixture": foreign}
        )
    elif corruption == "foreign_distribution":
        foreign = tmp_path / "foreign/fep_formal-1.0.dist-info"
        foreign.mkdir(parents=True)
        (foreign / "RECORD").write_bytes(record.read_bytes())
        monkeypatch.setattr(
            metadata, "distribution", lambda name: metadata.PathDistribution(foreign)
        )
    else:

        def missing(name):
            raise metadata.PackageNotFoundError(name)

        monkeypatch.setattr(metadata, "distribution", missing)
    with pytest.raises(PositioningError):
        model_module._installed_query_binding()


@pytest.mark.parametrize("missing_member", [False, True])
def test_installed_query_record_accepts_directory_alias_without_weakening_record(
    installed_query_record, monkeypatch, tmp_path, missing_member
):
    package, resource, owner, record, rows = installed_query_record
    alias = tmp_path / "package-alias"
    try:
        alias.symlink_to(package, target_is_directory=True)
    except OSError as exc:
        pytest.skip(f"directory aliases are unavailable: {exc}")
    monkeypatch.setattr(model_module, "files", lambda name: alias)
    # Formal resource discovery resolves paths, while package/Python discovery
    # can retain the caller's alias. Both must identify the same RECORD owner.
    monkeypatch.setattr(
        model_module,
        "_source_paths",
        lambda root, inputs: {"fixture": resource.resolve()},
    )
    if missing_member:
        output = io.StringIO()
        csv.writer(output, lineterminator="\n").writerows(
            row for row in rows if row[0] != "fep_formal/data/formalism_relations.yaml"
        )
        record.write_text(output.getvalue())
    before = {path: path.read_bytes() for path in (resource, owner, record)}
    if missing_member:
        with pytest.raises(PositioningError, match="RECORD"):
            model_module._installed_query_binding()
    else:
        binding = model_module._installed_query_binding()
        assert {row[0] for row in binding[1]} == {
            "fep_formal/owner.py",
            "fep_formal/data/formalism_relations.yaml",
        }
    assert before == {path: path.read_bytes() for path in before}


@pytest.mark.parametrize("race", [False, True])
def test_installed_query_reuses_model_and_rechecks_binding(
    installed_query_record, packaged, monkeypatch, race
):
    from fep_formal.methods import load_packaged_formalism_query

    _package, resource, _owner, _record, _rows = installed_query_record
    calls = []

    def analyze():
        calls.append(True)
        if race:
            before = resource.stat()
            resource.write_bytes(resource.read_bytes() + b" ")
            os.utime(resource, ns=(before.st_atime_ns, before.st_mtime_ns))
        return packaged

    monkeypatch.setattr(model_module, "build_mathematical_positioning", analyze)
    before = dict(os.environ)
    if race:
        with pytest.raises(PositioningError):
            load_packaged_formalism_query()
    else:
        assert load_packaged_formalism_query() is packaged
    assert calls == [True] and dict(os.environ) == before


def test_series_review_rejects_ownership_and_signature_drift(packaged):
    declarations = packaged.as_dict()["theorem_analysis"]["declarations"]
    series = series_extension(declarations)
    assert len(series) == 151 + 204 + 128 + 152
    for namespace, names, _ in SERIES_MODULES.values():
        name = f"{namespace}.{names[0]}"
        assert name in series
        changed = dict(declarations)
        original = changed.pop(name)
        with pytest.raises(AssertionError):
            series_extension(changed)
        for substitution in (
            {"source_owner": "unreviewed.lean"},
            {"namespace": "FEPComposed.Unreviewed"},
            {"qualified_name": name + "_unreviewed"},
            {"statement_sha256": "0" * 64},
            {
                "statement": "altered statement",
                "statement_sha256": hashlib.sha256(b"altered statement").hexdigest(),
            },
            {"namespace_variable_context": ["variable (extra : True)"]},
        ):
            changed[name] = {**original, **substitution}
            with pytest.raises(AssertionError):
                series_extension(changed)
        extra = name + "_unreviewed"
        for owner in (original["source_owner"], "unreviewed.lean"):
            with pytest.raises(AssertionError):
                series_extension(
                    {
                        **declarations,
                        extra: {
                            **original,
                            "qualified_name": extra,
                            "source_owner": owner,
                        },
                    }
                )


def test_ordered_context_tracks_closing_scopes_and_keeps_exact_offsets():
    source = """public import Core.One
meta import Core.Two
/- include ignored
import Masked -/
namespace Outer.Inner
variable (α : Type)
section Nested
variable {x :
  α} (h : x = x)
include h
@[simp]
theorem first : x = x := by exact h
omit h
theorem second : True := by trivial
end Nested
theorem third : True := by trivial
end Inner
theorem last : True := by trivial
"""
    rows = model_module._theorem_sources(source, "scope.lean", shared_context=True)
    first, second, third, last = rows.values()
    assert [row["source_line"] for row in rows.values()] == [12, 14, 16, 18]
    assert first["namespace_variable_context"] == [
        "(α : Type)",
        "{x :\n  α} (h : x = x)",
    ]
    assert second["namespace_variable_context"] == first["namespace_variable_context"]
    assert third["namespace_variable_context"] == ["(α : Type)"]
    assert last["namespace_variable_context"] == []
    assert last["qualified_name"] == "last"
    assert first["proof_source"] == "by exact h"
    assert [v["source"] for v in first["preceding_scope_directives"]] == ["include h"]
    assert [v["source"] for v in second["preceding_scope_directives"]] == [
        "include h",
        "omit h",
    ]
    for row in rows.values():
        assert row["import_context"] == ["Core.One", "Core.Two"]
    first["preceding_scope_directives"][0]["source"] = "changed"
    assert second["preceding_scope_directives"][0]["source"] == "include h"


def test_many_headers_share_one_mask_and_one_variable_scan(monkeypatch):
    """Guard the amount of repeated parsing independently of host speed."""
    source = (
        "section\nvariable (x : Nat)\n"
        + "".join(f"theorem t{i} : x = x := by rfl\n" for i in range(120))
        + "end\n"
    )
    masks = []
    variables = []
    header = model_module._theorem_header_in_mask
    groups = model_module._variable_groups

    def observe_header(masked, start):
        masks.append(masked)
        return header(masked, start)

    def observe_group(value):
        variables.append(value)
        return groups(value)

    monkeypatch.setattr(model_module, "_theorem_header_in_mask", observe_header)
    monkeypatch.setattr(model_module, "_variable_groups", observe_group)
    rows = model_module._theorem_sources(source, "width.lean", shared_context=True)
    assert len(rows) == len(masks) == 120
    assert all(
        row["namespace_variable_context"] == ["(x : Nat)"] for row in rows.values()
    )
    assert all(mask is masks[0] for mask in masks)
    assert variables == ["(x : Nat)"]


@pytest.mark.parametrize("modifier", ["noncomputable", "private", "partial"])
def test_long_blank_prefix_respects_modifier_word_boundaries(modifier):
    padding = "\n" * 512 + " " * 48
    theorem = "theorem name : True := by trivial"
    with pytest.raises(PositioningError, match="unsupported multiline"):
        model_module._theorem_sources(modifier + padding + theorem, "modifier.lean")
    rows = model_module._theorem_sources(
        "α" + modifier + padding + theorem, "prefix.lean"
    )
    assert rows["name"]["statement"] == "theorem name : True"
