#!/usr/bin/env bash
# Rebuild the source chain from a fresh module directory on the pinned toolchain.
set -euo pipefail
cd "$(dirname "$0")/../../lean"
src=../specs/mathematical-foundations
lake build FepSketches.decision_risk FepSketches.active_inference \
  FepSketches.path_thermodynamics FepSketches.information_geometry FepSketches.policy_tree \
  FepSketches.controlled_markov FepSketches.variational_duality
out=$(mktemp -d "${TMPDIR:-/tmp}/fep-decision.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
for module in BinaryObservation JointRiskMargins SelectiveReport CapacityReport MixtureReport SimplexReport FiniteActions SwitchReport DriftReport SafeReport RadiusReport DecisionSufficiency \
              ObservationLoss PolicyDistortion DecisionPolicy AdaptiveRecovery \
              PolicyStability MixtureRecovery PreferenceCorrection ConditionalRefinement \
              UniversalCorrection PosteriorSeparation PosteriorThresholds BinaryTestCount \
              AuditBudget PosteriorDesign UnboundedTests Replanning \
              SharpCalibration RefinementCascade GeometricCalibration SquareCalibration \
              DecisionCertificates DiscountedControl ObservationLimit; do
  echo "Building $module"
  lean -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
for checks in JointRiskMarginsChecks SelectiveReportChecks CapacityReportChecks MixtureReportChecks SimplexReportChecks FiniteActionsChecks SwitchReportChecks DriftReportChecks SafeReportChecks RadiusReportChecks PolicyDistortionChecks DecisionSufficiencyChecks AdaptiveRecoveryChecks \
              MixtureRecoveryChecks PreferenceCorrectionChecks PosteriorSeparationChecks \
              PosteriorThresholdsChecks BinaryTestCountChecks PosteriorDesignChecks UnboundedTestsChecks \
              ReplanningChecks SharpCalibrationChecks RefinementCascadeChecks \
              GeometricCalibrationChecks DecisionCertificatesChecks \
              DiscountedControlChecks ObservationLimitChecks; do
  lean -DwarningAsError=true "$src/$checks.lean" | tee "$out/$checks.log"
done
python3 - "$src" "$out" <<'PY'
from pathlib import Path
import re
import sys

src, out = map(Path, sys.argv[1:])
expected = set()
for name in ("JointRiskMargins", "SelectiveReport", "SelectiveReportChecks", "CapacityReport", "CapacityReportChecks",
             "MixtureReport", "MixtureReportChecks", "SimplexReport", "SimplexReportChecks",
             "FiniteActions", "SwitchReport", "SwitchReportChecks", "DriftReport", "DriftReportChecks",
             "SafeReport", "SafeReportChecks",
             "RadiusReport", "RadiusReportChecks",
             "DecisionSufficiency", "PolicyDistortion",
             "DecisionPolicy", "AdaptiveRecovery", "PolicyStability", "MixtureRecovery",
             "PreferenceCorrection", "ConditionalRefinement", "UniversalCorrection",
             "PosteriorSeparation", "PosteriorThresholds", "BinaryTestCount",
             "AuditBudget", "PosteriorDesign", "UnboundedTests", "Replanning",
             "SharpCalibration", "RefinementCascade", "RefinementCascadeChecks",
             "PolicyDistortionChecks", "PreferenceCorrectionChecks",
             "GeometricCalibration", "SquareCalibration", "DecisionCertificates",
             "DiscountedControl", "DiscountedControlChecks", "ObservationLimit",
             "ObservationLimitChecks"):
    prefix = name if name.endswith("Checks") else f"FEP.{name}"
    if name == "DiscountedControlChecks":
        prefix = "FEP.DiscountedControl.Memory"
    for theorem in re.findall(r"^theorem (\w+)", (src / f"{name}.lean").read_text(), re.M):
        expected.add(f"{prefix}.{theorem}")
reports = set()
for log in out.glob("*Checks.log"):
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log.read_text()):
        if set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axioms for {name}: {axioms}")
        if name in reports:
            raise SystemExit(f"Duplicate report for {name}")
        reports.add(name)
if not expected or reports != expected:
    raise SystemExit(f"Missing {expected - reports}, unexpected {reports - expected}")
print(f"Checked the axiom reports of {len(reports)} theorems.")
PY
