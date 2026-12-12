"""Public feedback theorems added to the four foundations since 0bbe6d57."""

from __future__ import annotations

import hashlib
import json

NEW_THEOREMS = {
    "src/fep_formal/formal/decision_risk.lean": (
        "FEP.DecisionRisk.bayesReverse_decoderSupport",
        "FEP.DecisionRisk.conditionalKL_zero_iff_on_support",
        "FEP.DecisionRisk.erasedBit_forbidden_report",
        "FEP.DecisionRisk.erasedBit_information_loss",
        "FEP.DecisionRisk.erasedBit_unused_row",
        "FEP.DecisionRisk.extendedGarbledLogLoss_decomposition",
        "FEP.DecisionRisk.extendedGarbledLogLoss_eq_iff",
        "FEP.DecisionRisk.extendedPosteriorLogLoss_decomposition",
        "FEP.DecisionRisk.extendedPosteriorLogLoss_eq_of_support",
        "FEP.DecisionRisk.extendedPosteriorLogLoss_eq_top_iff",
        "FEP.DecisionRisk.extendedPosteriorLogLoss_minimum",
        "FEP.DecisionRisk.finiteKL_kernel_balance",
        "FEP.DecisionRisk.garbledLogLoss_eq_iff",
        "FEP.DecisionRisk.garbledLogLoss_gap",
        "FEP.DecisionRisk.garbling_recovery_le_information_loss",
        "FEP.DecisionRisk.mutualInformation_eq_iff_recovery",
        "FEP.DecisionRisk.mutualInformation_eq_mean_row_KL",
        "FEP.DecisionRisk.mutualInformation_garbling_gap",
        "FEP.DecisionRisk.posteriorLogLoss_bayesReverse",
        "FEP.DecisionRisk.posteriorLogLoss_eq_conditionalCrossEntropy",
        "FEP.DecisionRisk.posteriorLogLoss_eq_conditionalEntropy",
        "FEP.DecisionRisk.posteriorLogLoss_eq_minimum_iff",
        "FEP.DecisionRisk.posteriorLogLoss_minimum",
        "FEP.DecisionRisk.posteriorLogLoss_regret",
        "FEP.DecisionRisk.predictive_support_pair",
        "FEP.DecisionRisk.revealingBit_decoder_regret",
        "FEP.DecisionRisk.reverse_support_pair",
    ),
    "src/fep_formal/formal/efe_policy_selection.lean": (
        "FEP.EFEPolicy.extendedControlObjective_eq_of_supported",
        "FEP.EFEPolicy.extendedControlObjective_gap",
        "FEP.EFEPolicy.extendedControlObjective_ne_top_iff",
        "FEP.EFEPolicy.hardPolicyObjective_eq",
        "FEP.EFEPolicy.hardPolicyObjective_value",
        "FEP.EFEPolicy.hardPolicyPartition_pos_iff",
        "FEP.EFEPolicy.hardPolicyPartition_zero",
        "FEP.EFEPolicy.hardPolicyPosterior_eq_of_fullSupport",
        "FEP.EFEPolicy.hardPolicyPosterior_masked_prior",
        "FEP.EFEPolicy.hardPolicyPosterior_minimizes",
        "FEP.EFEPolicy.hardPolicyPosterior_pos_iff",
        "FEP.EFEPolicy.hardPolicyPosterior_supported",
        "FEP.EFEPolicy.hardPolicyWeight_nonneg",
        "FEP.EFEPolicy.hardPolicyWeight_pos_iff",
        "FEP.EFEPolicy.hardPolicy_infeasible",
        "FEP.EFEPolicy.penalizedPolicy_of_infeasible",
        "FEP.EFEPolicy.policyAllowed_iff_ne_top",
        "FEP.EFEPolicy.policyFeasible_iff_finite",
        "FEP.EFEPolicy.resetOrReveal_allowed",
        "FEP.EFEPolicy.resetOrReveal_infeasible",
        "FEP.EFEPolicy.resetOrReveal_optimum",
        "FEP.EFEPolicy.resetOrReveal_scores",
        "FEP.EFEPolicy.tendsto_hardPolicyPosterior",
        "FEP.EFEPolicy.tendsto_penalizedPartition",
    ),
    "src/fep_formal/formal/policy_tree.lean": (
        "FEP.PolicyTrees.feedback_path_information",
        "FEP.PolicyTrees.filterSum_sub",
        "FEP.PolicyTrees.filterValue_fallback_independent",
        "FEP.PolicyTrees.filterValue_nonneg",
        "FEP.PolicyTrees.filter_information_balance",
        "FEP.PolicyTrees.filter_information_bounds",
        "FEP.PolicyTrees.filter_information_deterministic_le_entropy",
        "FEP.PolicyTrees.filter_information_static",
        "FEP.PolicyTrees.filter_information_telescope",
        "FEP.PolicyTrees.information_eq_entropy_sub_sensed_mean",
        "FEP.PolicyTrees.predictive_entropy_change",
        "FEP.PolicyTrees.resetOnTrue_information",
    ),
    "src/fep_formal/formal/perception_action_loop.lean": (
        "FEP.PerceptionActionLoop.Forecast.finalBelief_support",
        "FEP.PerceptionActionLoop.Forecast.forecast_support",
        "FEP.PerceptionActionLoop.Forecast.mean_transcriptVFE_balance",
        "FEP.PerceptionActionLoop.Forecast.mean_transcriptVFE_eq_iff",
        "FEP.PerceptionActionLoop.Forecast.mean_transcriptVFE_gap",
        "FEP.PerceptionActionLoop.Forecast.pathKernel_support",
        "FEP.PerceptionActionLoop.Forecast.pathLaw_KL",
        "FEP.PerceptionActionLoop.Forecast.pathLaw_KL_balance",
        "FEP.PerceptionActionLoop.Forecast.predictionLoss_of_reset",
        "FEP.PerceptionActionLoop.Forecast.predictionLoss_total_nonneg",
        "FEP.PerceptionActionLoop.Forecast.predictionLoss_total_zero_iff",
        "FEP.PerceptionActionLoop.Forecast.reports_KL_step",
        "FEP.PerceptionActionLoop.Forecast.reports_support",
        "FEP.PerceptionActionLoop.Forecast.resetObserver_loss",
        "FEP.PerceptionActionLoop.Forecast.step_balance",
        "FEP.PerceptionActionLoop.Forecast.total_terminal_eq_mean",
        "FEP.PerceptionActionLoop.Forecast.transcript_KL_balance",
        "FEP.PerceptionActionLoop.Forecast.transcript_KL_eq_iff",
        "FEP.PerceptionActionLoop.Forecast.transcript_KL_le",
        "FEP.PerceptionActionLoop.Forecast.transcript_logScore_balance",
        "FEP.PerceptionActionLoop.Forecast.update_support",
    ),
}

# SHA-256 by owner, first the baseline and then the additions.
_STATEMENT_DIGESTS = {
    "src/fep_formal/formal/decision_risk.lean": (
        "fa7cc6aa0f92a7aeff7aa2a87f340ad6005ab1bd85a9f420b794485f156f2709",
        "75aa23f98c026518ee441116c2e576d45eb1fe30d0b2c4ffbaead6a5c1c11352",
    ),
    "src/fep_formal/formal/efe_policy_selection.lean": (
        "65d7325bad2e11e881c3d466fad2b1aa1eb112956d76ed7c5526b90879207ada",
        "84a7614cd7cb537c4879d450ae1f76944ca000405edbe35ca7c6167b23f02e54",
    ),
    "src/fep_formal/formal/policy_tree.lean": (
        "706d2b5d4e3c4559262f9de72bec33cc1cefbd7cfe5851e63cb38ac33753fe1c",
        "82ce423d528ed4164c02a0182cc1117ca77f12b4c8c0cc280f1261198790c724",
    ),
    "src/fep_formal/formal/perception_action_loop.lean": (
        "43c5cbd7dbfbd49419eb6a717dbd8204097e243e312d8aabe9b739beae385ed5",
        "2c78c68221b796acdddcc1c77528219607fe4eef16a1bbc50a2c1586ef11314e",
    ),
}


def _statement_digest(records: dict) -> str:
    """Bind exact source statements and their enclosing variable declarations."""
    signatures = {}
    for name, row in records.items():
        assert row["qualified_name"] == name
        assert (
            hashlib.sha256(row["statement"].encode()).hexdigest()
            == row["statement_sha256"]
        )
        signatures[name] = (row["statement"], row["namespace_variable_context"])
    return hashlib.sha256(json.dumps(signatures, sort_keys=True).encode()).hexdigest()


def feedback_extension(declarations: dict) -> set[str]:
    """Check each owner's earlier statements separately from the exact additions."""
    assert NEW_THEOREMS.keys() == _STATEMENT_DIGESTS.keys()
    additions = set()
    for owner, names in NEW_THEOREMS.items():
        assert len(names) == len(set(names))
        assert additions.isdisjoint(names)
        owned = {
            name: row
            for name, row in declarations.items()
            if row["source_owner"] == owner
        }
        assert set(names) <= owned.keys(), owner
        earlier = {name: owned[name] for name in owned.keys() - set(names)}
        added = {name: owned[name] for name in names}
        assert (_statement_digest(earlier), _statement_digest(added)) == (
            _STATEMENT_DIGESTS[owner]
        ), owner
        additions.update(names)
    return additions
