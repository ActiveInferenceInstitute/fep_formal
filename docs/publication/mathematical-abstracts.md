# Reading the mathematical abstracts

The [manuscript](../manuscript/README.md) starts with a catalogue map and four finite or scalar examples. Each plot has an explicit mathematical scope. Curves illustrate equations. Compiled statements and assumptions can be inspected independently in the linked Lean files.

| Page | Reading guide | Mathematical source |
|---|---|---|
| 1 | [Each dot marks a topic](../manuscript/assets/graphical-abstract.png). Rays group topics by family in roster order. A larger red dot marks the final topic on each ray. Ray length measures family membership. It encodes no dependency. The three definitions at right identify what each functional scores. | [Catalogue metadata](../../config/catalogue_metadata.yaml) |
| 2 | [Gaussian descent](../manuscript/assets/atlas-flow.png) compares exact time evolution with a single step. The variational free energy gap is measured above surprisal, with the posterior variance fixed. The ratio assumes a nonzero initial gap. | [Gap decay and Euler descent](../../specs/mathematical-foundations/GaussianFlow.lean) |
| 3 | [Two directions](../manuscript/assets/atlas-fisher.png) perturb a uniform four-state law. Each pair of states shares a report. The reported score is the conditional mean. Equal input energies give different retained energies. | [Energy balance and recovery](../../specs/mathematical-foundations/ObservationLoss.lean) |
| 4 | [Path reversal](../manuscript/assets/atlas-paths.png) swaps the biased transition probabilities on a three-state ring. The full path divergence grows by log two per step. Reflection preserves the complete binary report. | [Hidden path loss](../../specs/mathematical-foundations/observation-loss.md) |
| 5 | [Action ordering](../manuscript/assets/atlas-choice.png) reverses when outcomes are grouped. Both observations have zero ambiguity in this example, so the score is a divergence to preferences. | [Expected free energy balance](../../specs/mathematical-foundations/ObservationLoss.lean) |

## Reading the three functionals on the cover

Start with the [worked examples](../manuscript/02b_background.md) or change the laws in the [interactive example](../../specs/mathematical-foundations/energy-lab.html). Keep track of what the model conditions on.

| Quantity | Vary | Hold fixed | Useful check |
| --- | --- | --- | --- |
| Variational free energy | Beliefs about latent states | Observed data and the model | At the posterior, the gap above surprisal vanishes. |
| Expected free energy | The proposed policy | The predictive mechanism and preferred outcome law | For raw log preferences, convert utility plus information gain to cost by subtracting the score from the log normalizer. |
| Generalized free energy | Candidate beliefs over future states and policies | The extended model, history and habit prior | Setting the candidate to the forecast recovers EFE for the conditional future term in this decomposition. The full functional also includes past and policy terms. |

The diagrams use labels, positions and line styles alongside red highlights. The Gaussian update illustrates an observed-data objective. The ring illustrates information lost by an observation map. The final decision example compares two policies. A repeated symbol or similar curve does not transfer a theorem between these settings.

## Reproducing the images

The [cover generator](../../src/fep_formal/output/graphical_abstract.py) counts the live metadata rows. The [mathematical plotter](../../specs/mathematical-foundations/atlas.py) records hashes of its source, the Lean statements, the independent controls and the bitmap outputs in [atlas.json](../../specs/mathematical-foundations/atlas.json). The numerical check reads seven half-unit samples from the 301 points on the flow graph. It checks the score fields before and after grouping, evaluates the two action comparisons from closed forms and computes the path divergence from the transition bias. The plotter independently enumerates all five-step trajectories with integer weights. Natural logarithms give nats.

From a prepared checkout, verify the tracked assets without overwriting them.

```bash
uv run python scripts/build_graphical_abstract.py --check
uv run python specs/mathematical-foundations/atlas.py --check
uv run python specs/mathematical-foundations/verify_atlas.py
node --test specs/mathematical-foundations/test-flow-mixture.mjs
node --test specs/mathematical-foundations/test-observation-loss.mjs
```

To change the artwork, run the relevant producer without `--check`. Review the artwork, captions and fingerprints together. The cover also has a SHA-256 pin in [manuscript configuration](../manuscript/config.yaml). Rebuild using the [publication runbook](../../scripts/README.md). The pinned template reads the title metadata. The project preamble places the four examples before the contents. The supplementary control uses Poppler to compare all embedded RGB pixels with the tracked files.

```bash
uv run python specs/mathematical-foundations/verify_atlas.py --pdf output/pdf/fep_lean_combined.pdf
```

A passing numerical check establishes the examples and figures. Native Lean compilation, reviewed semantic scope and live provider execution have separate evidence requirements in the [manuscript contract](../manuscript/AGENTS.md).
