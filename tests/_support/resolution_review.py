"""Exact public statement boundary for finite information and state resolution."""

from tests._support.feedback_review import _statement_digest

_MODULES = {
    ("decision_risk", "FEP.DecisionRisk"): (
        "weightedDirac_klDiv_ne_top_iff",
        "mutualInformation_eq_mean_posterior_KL",
        "lintegral_posterior_klDiv_eq_mutualInformation",
    ),
    ("compositions.finite_policy_action", "FEPComposed.FinitePolicyAction"): (
        "fep002_vfe_eq_ofReal_iff",
        "fep002_vfe_ne_top_iff",
        "fep041_expectedInformationGain_eq_epistemicValue",
    ),
    ("state_resolution", "FEP.StateResolution"): (
        "observed_eq_variationalFreeEnergy",
        "observed_eq_joint_log_ratio",
        "predictiveCost_eq_expectedFreeEnergy",
        "generalized_at_prediction",
        "predictiveCost_eq_rowCost_add_KL",
        "generalized_certificate",
        "generalized_sub_le_residual",
        "generalized_fixed_point_gap",
        "generalized_fixed_point_strict",
        "observed_gap",
        "discarded_eq_zero_iff",
        "within_nonneg",
        "within_le_conditionalEntropy",
        "within_identity",
        "pooled_gap",
        "pooled_bounds",
        "policy_regret_le",
        "optimal_of_pooled_margin",
        "within_eq_zero_iff",
        "ambiguity_gap",
        "predictive_gap",
        "within_cascade",
        "generalized_gap",
        "grouping_gap",
        "read_back",
        "partition_gap",
    ),
    ("generalized_inference", "FEP.GeneralizedInference"): (
        "generalized_expansion",
        "dampedStep_pos_iff",
        "damped_identity",
        "damped_descent",
        "damped_support",
        "damped_rate",
        "exists_minimizer",
        "minimizer_support",
        "minimizer_is_fixed_point",
        "existsUnique_fixed_point",
        "damped_optimum_rate",
        "marginalProduct_spec",
        "generalized_sub_le_product_bound",
        "policyTilt_pos_iff",
        "exists_policy_fixed_points",
        "total_comparison",
        "total_gap",
        "total_minimum",
        "policyTilt_at_prediction",
        "total_sub_le_product_bound",
        "total_damped_rate",
        "policyTilt_common_future",
        "common_future_minimum",
        "common_future_bound",
        "grouped_total_gap",
        "grouped_total_lower_bound",
    ),
}
RESOLUTION_OWNERS = {
    f"{namespace}.{name}": f"FepSketches.{module}"
    for (module, namespace), names in _MODULES.items()
    for name in names
}


def before_resolution(declarations: dict) -> dict:
    """Check all new signatures before replaying the old owner digests."""
    reviewed = {}
    for name, module in RESOLUTION_OWNERS.items():
        assert name in declarations, name
        owner = module.removeprefix("FepSketches.").replace(".", "/")
        row = declarations[name]
        assert row["source_owner"] == f"src/fep_formal/formal/{owner}.lean"
        reviewed[name] = row
    assert _statement_digest(reviewed) == (
        "668b3ba50d6a093cc36584adbfd948d3412580fa9ed026a60cee00b893fc7740"
    )
    return {name: row for name, row in declarations.items() if name not in reviewed}
