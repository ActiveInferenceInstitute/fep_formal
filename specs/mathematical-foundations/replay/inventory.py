"""The selected suites are policy. Imports, declaration names and line numbers are data."""

from collections import defaultdict
from pathlib import Path

from lean_source import parse, read_file

# Entry points are independent check programs, not a duplicate build order.
ROOTS = {
    "geometry": ("SharpCalibration", "GeometricCalibration"),
    "design": (
        "FiniteActions",
        "DecisionSufficiency",
        "PosteriorSeparation",
        "PosteriorThresholds",
        "BinaryTestCount",
        "PosteriorDesign",
        "UnboundedTests",
        "DecisionCertificates",
        "DecisionFrontier",
    ),
    "feedback": (
        "AdaptiveRecovery",
        "MixtureRecovery",
        "Replanning",
        "DiscountedControl",
    ),
    "observations": (
        "PolicyDistortion",
        "ReportSelection",
        "ReportSufficiency",
        "StochasticReport",
        "StochasticComposition",
        "PreferenceCorrection",
        "RefinementCascade",
        "ObservationLimit",
    ),
    "resolution": ("ResolutionToReturn",),
    "purchase": ("JointRiskMargins", "SelectiveReport"),
    "capacity": ("CapacityReport", "MixtureReport", "SimplexReport"),
    "robustness": (
        "SwitchReport",
        "DriftReport",
        "SafeReport",
        "SafeMarginalReport",
        "SafeAsymmetricReport",
        "SafeAsymmetricMarginalReport",
        "RadiusReport",
    ),
}

# These imports predate the decision suite's 337 declarations. Keep them in
# the build and source digest, without inflating its theorem count.
SUPPORT = {"BinaryObservation", "ObservationLoss"}
# Most files have a matching FooChecks.lean. These share a test driver.
SHARED = {
    "DecisionPolicy": "DecisionSufficiency",
    "PolicyStability": "MixtureRecovery",
    "ConditionalRefinement": "PreferenceCorrection",
    "UniversalCorrection": "PreferenceCorrection",
    "AuditBudget": "PosteriorDesign",
    "SquareCalibration": "GeometricCalibration",
}

NUMERICAL = {
    "geometry": ("check_sharp.py", "check_geometric_calibration.py"),
    "design": (
        "check_binary_observation.py",
        "check_joint_risk_margins.py",
        "check_decision_sufficiency.py",
        "check_posterior_tests.py",
        "check_decision_certificates.py",
        "decision-design/test_menu.py",
        "decision-design/test_frontier.py",
    ),
    "feedback": (
        "check_adaptive_recovery.py",
        "check_mixture_recovery.py",
        "check_replanning.py",
        "check_discounted_control.py",
    ),
    "observations": (
        "check_preference_correction.py",
        "check_refinement_cascade.py",
        "check_observation_limit.py",
    ),
    "resolution": ("check_resolution_to_return.py",),
    "purchase": ("check_joint_risk_margins.py", "check_selective_report.py"),
    "capacity": (
        "check_capacity_report.py",
        "check_mixture_report.py",
        "check_simplex_report.py",
    ),
    "robustness": (
        "check_switch_report.py",
        "check_drift_report.py",
        "check_safe_report.py",
        "check_safe_marginal_report.py",
        "check_safe_asymmetric_report.py",
        "check_safe_asymmetric_marginal_report.py",
        "check_radius_report.py",
    ),
}


def driver(name):
    if name.endswith("Checks"):
        return name
    return SHARED.get(name, name) + "Checks"


def external(name):
    return name == "Std" or name.startswith(("Std.", "FepSketches.", "Mathlib."))


def graph(src: Path, groups):
    """Return topologically ordered source records and the closure of each group."""
    nodes, stack = {}, []
    belongs = defaultdict(list)

    def visit(name, group):
        if name in stack:
            raise ValueError("Import cycle: " + " -> ".join([*stack, name]))
        if group in belongs[name]:
            return
        stack.append(name)
        source = nodes.get(name) or parse(name, read_file(src / f"{name}.lean"))
        for dep in source.imports:
            if not external(dep):
                visit(dep, group)
        nodes[name] = source
        belongs[name].append(group)
        stack.pop()

    for group in groups:
        for root in ROOTS[group]:
            visit(root + "Checks", group)
    return nodes, belongs


def validate_reports(nodes):
    """Match each check module to its expected declarations before invoking Lean."""
    expected = defaultdict(set)
    owners = {}
    for name, source in nodes.items():
        if name in SUPPORT:
            if name == "ObservationLoss":
                expected[name].update(source.declarations)
            continue
        if not name.endswith("Checks") and not source.declarations:
            raise ValueError(f"{name}: no public theorems to audit")
        for decl in source.declarations:
            if decl in owners:
                raise ValueError(f"Duplicate audited declaration: {decl}")
            owners[decl] = name
            expected[driver(name)].add(decl)
    for name, source in nodes.items():
        names = expected[name]
        if name.endswith("Checks") and (
            not names or name.removesuffix("Checks") not in nodes
        ):
            raise ValueError(f"{name}: missing audit target")
        actual = set()
        for report in source.reports:
            # Two original drivers rely on open namespaces. The kernel's
            # fully qualified output is independently checked at runtime.
            matches = {
                n
                for n in names
                if n == report or ("." not in report and n.endswith("." + report))
            }
            if len(matches) != 1:
                raise ValueError(
                    f"{name}: unexpected or ambiguous axiom request {report}"
                )
            decl = matches.pop()
            if decl in actual:
                raise ValueError(f"{name}: duplicate axiom request {decl}")
            actual.add(decl)
        if names != actual:
            raise ValueError(f"{name}: missing axiom requests {sorted(names - actual)}")
    return expected


def inventory(src, groups):
    nodes, belongs = graph(src, groups)
    expected = validate_reports(nodes)
    modules, theorems = [], []
    for name, source in nodes.items():
        row = {"file": name + ".lean", "groups": belongs[name]}
        modules.append(
            {
                "name": name,
                **row,
                "imports": list(source.imports),
                "sha256": source.sha256,
                "reports": sorted(expected[name]),
                "role": "support"
                if name in SUPPORT
                else "checks"
                if name.endswith("Checks")
                else "proof",
            }
        )
        if name not in SUPPORT:
            for decl, line in source.declarations.items():
                theorems.append({"name": decl, "module": name, **row, "line": line})
    # New groups must not be able to mask a loss from the original four.
    original = {"geometry", "design", "feedback", "observations"}
    legacy = [
        t
        for t in theorems
        if original.intersection(t["groups"])
        and driver(t["module"])
        not in {"DecisionFrontierChecks", "JointRiskMarginsChecks"}
    ]
    if original.issubset(groups) and len(legacy) < 337:
        raise ValueError(
            f"Historical decision coverage dropped to {len(legacy)} below 337"
        )
    numerical = defaultdict(list)
    for group in groups:
        for file in NUMERICAL[group]:
            numerical[file].append(group)
    return {
        "schema": "fep-decision-inventory-v1",
        "groups": list(groups),
        "modules": modules,
        "theorems": theorems,
        "numerical": [{"file": k, "groups": v} for k, v in numerical.items()],
    }
