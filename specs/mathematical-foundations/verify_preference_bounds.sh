#!/usr/bin/env bash
# Compile the four modules in dependency order outside the generated Lean tree.
set -eu -o pipefail
proofs="$(cd "$(dirname "$0")" && pwd -P)"
cd "$proofs/../../lean"
lake --wfail build FepSketches.finite_information
scratch="$(mktemp -d)"
trap 'rm -f "$scratch"/Preference{Channel,Bounds,Thresholds,Costs}.olean; rmdir "$scratch"' EXIT
for module in PreferenceChannel PreferenceBounds PreferenceThresholds PreferenceCosts; do
    LEAN_PATH="$scratch" lake env lean -R "$proofs" -DwarningAsError=true \
        -o "$scratch/$module.olean" "$proofs/$module.lean"
done
python3 -I "$proofs/verify_preference_bounds.py"
