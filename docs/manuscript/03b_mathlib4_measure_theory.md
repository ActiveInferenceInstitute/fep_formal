## Mathlib4 and Measure-Theoretic Probability {#sec:mathlib4_and_measure_theoretic_probability}

### What Is Mathlib4? A Short Orientation {#sec:what_is_mathlib4}

Mathlib4 [@mathlib2020] is Lean 4's community mathematical library. This project treats the pinned source as the authority on available definitions and theorem signatures. Lean `{{lean_toolchain}}` and Mathlib `{{mathlib_tag}}` are fixed by the Lake workspace so a later upstream addition cannot be cited as though it existed at the publication pin.

### Core Measure Theory and Stochastic Foundations {#sec:core_measure_theory}

The relevant substrate includes measurable spaces, extended-nonnegative-real-valued measures, probability-measure type classes, Radon--Nikodym derivatives, kernels, integrals, and information-theoretic KL divergence. Preconditions are part of theorem types: finiteness, sigma-finiteness, measurability, and Markov-kernel instances cannot be elided by prose.

At the pin, KL divergence is the native `InformationTheory.klDiv : Measure α → Measure α → ℝ≥0∞`. The extended codomain preserves infinite divergence. A conversion through `.toReal` would map infinity to zero unless finiteness is separately established, so the strengthened catalog statements stay in `ℝ≥0∞`.

### Key Mathlib4 Lemmas Referenced by the Catalog {#sec:key_mathlib4_lemmas_referenced}

The generated coverage report derives the exact import surface. Representative direct dependencies include measure monotonicity and subadditivity, probability mass of the universe, finite-sum order laws, real log/exp facts, metric inequalities, matrix transpose laws, and the following KL declarations:

- `InformationTheory.klDiv_self`;
- `InformationTheory.klDiv_eq_zero_iff` for finite measures;
- `InformationTheory.klDiv_compProd_eq_add` for finite measures and Markov kernels.

The catalog wraps these declarations in topic-local theorems rather than copying their proofs.

The finite information layer uses real sums. The bridge to native KL
requires care at zero mass. For a finite law $p$ and reference $q$,
let $p\ll q$ mean that $q(x)=0$ implies $p(x)=0$. The real sum and
the native divergence of the corresponding discrete measures agree
under this hypothesis, after embedding the real result into the
extended nonnegative reals. If $p$ and $q$ are distinct point masses,
the implemented real KL has value one, the totalized cross-entropy
has value zero and the native KL is infinite. Consequently, rewriting
the first quantity as cross-entropy minus entropy also needs a support
check.

### Coverage Map and Dependency Graph {#sec:coverage_map_and_dependency_graph}

`docs/formalism-coverage.md` reports the area/disposition matrix, per-topic theorem and definition counts, exact imports, and open semantic obligations. Shared imports are library-incidence edges, not proof dependencies among the independently namespaced topics.

#### Coverage by FEP Area {#sec:coverage_by_fep_area}

FEP and Bayesian rows use the measure/probability stack; Active Inference relies heavily on finite sums and order; Information Geometry combines native KL with elementary inner-product and metric facts; Thermodynamics uses real log/exp and ordered algebra. The semantic audit shows where those library facts remain only substrates for the advertised domain concept.

#### FEP and Active Inference ({{areas.FEP.count}} + {{areas.ActiveInference.count}} topics across areas) {#sec:fep_and_active_inference_coverage}

Finite-policy existence, nonnegative aggregation, and basic probability normalization are well supported. The maintained finite carrier now supplies a common probabilistic model, mutual-information epistemic value, both central expected-free-energy decompositions, and support-explicit nonnegativity. The remaining scope boundary is equivalence to alternative measure-valued or generalized-coordinate EFE formulations, not absence of a shared finite model.

#### Geometry, Mechanics, and Thermodynamics ({{areas.InfoGeometry.count}} + {{areas.BayesianMechanics.count}} + {{areas.Thermodynamics.count}} topics) {#sec:geometry_mechanics_thermodynamics_coverage}

The geometry results cover the Bernoulli family, categorical tangent
spaces and selected exponential and Gaussian families. They use
positivity or explicit restrictions to the support wherever a score
divides by probability. The dynamics results include finite generators,
positive-time reachability, entropy dissipation and sampled path laws.
We can compare these to the selected Gaussian transition families in
[@sec:h2_semigroups] at the level of transition kernels. A law on
continuous trajectories would require an additional construction.

### The Import Pattern Strategy {#sec:the_import_pattern_strategy}

Each canonical topic body declares the narrow Mathlib modules it uses. Narrow imports make missing APIs and accidental dependencies visible and keep generated coverage meaningful. `LeanVerifier` passes a body with leading imports through as an independent source unit.

### A Worked Example: KL Divergence and the ELBO {#sec:worked_example_kl_elbo}

For a generative model and variational posterior, the familiar ELBO identity is:

$$
\mathrm{ELBO}(q)=\log p(o)-\KL\!\left(q\,\middle\|\,p(\cdot\mid o)\right).
$$ {#eq:mathlib_elbo}

Equivalently,

$$
F(q)=-\mathrm{ELBO}(q)= -\log p(o)+\KL\!\left(q\,\middle\|\,p(\cdot\mid o)\right).
$$ {#eq:mathlib_vfe_kl}

fep-002 formalizes the algebraic KL remainder in the native extended codomain: surprisal plus `klDiv` is at least surprisal, and equality holds at the posterior under `SigmaFinite`. That row does not derive `p(o)` or the posterior from a joint measure. fep-014 separately proves KL nonnegativity, self-zero, zero characterization, and the composition-product chain rule. The maintained finite model closes the corresponding discrete bridge by constructing predicted evidence and a posterior from normalized kernels, then proving VFE attainment and a support-qualified equality characterization. This layered design avoids pretending that a library theorem alone supplies the generative-model interpretation or that the finite real-valued result automatically lifts to arbitrary measures.

### From a library inequality to an equality criterion {#sec:gap_analysis}

Mathlib's `InformationTheory.klDiv_comp_right_le` states the
data-processing inequality for measure KL under a Markov kernel.
Topic fep-063 works with the finite real divergence and a relative
support hypothesis. In the finite proof, a common channel $K$ sends
$p,q$ to $pK,qK$. The output law $pK$ also satisfies $pK\ll qK$.
For an occupied output $y$ we can therefore form both posteriors,
and the gap in data processing is

$$
D(p\|q)-D(pK\|qK)
   = \sum_{y:(pK)(y)>0}(pK)(y)\,
       D\bigl(p(\cdot\mid y)\|q(\cdot\mid y)\bigr).
$$ {#eq:relative-entropy-contraction-gap}

Each summand is nonnegative. Equality forces agreement of the
posteriors wherever $pK$ places mass. The Bayesian reverse under $q$
then recovers both input laws [@sec:finite_channel_recovery]. The
passage from this finite argument to general spaces would require
suitable conditional laws, almost-everywhere statements and care
with the difference of two potentially infinite divergences.
