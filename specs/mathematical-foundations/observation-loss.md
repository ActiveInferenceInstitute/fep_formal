# Which observations preserve a decision?

A sensor can erase the direction of a current, reverse a policy ranking or
leave a comparison intact. [ObservationLoss.lean](ObservationLoss.lean)
uses one finite reporting channel to distinguish these questions. The
[executable controls](test-observation-loss.mjs) include a counterexample
to using an arbitrary Fisher direction as a certificate.

## Two hypotheses and one sensor

Let p and q be normalized laws on X, with q positive wherever p is
positive. Send both laws through a fixed stochastic matrix K from X to Y.
Use natural logarithms. Define L as the expected KL divergence between the
two posterior laws of X, averaging under the actual report law pK.

```text
L(p,q,K) = Σy (pK)y D(p(·|y) || q(·|y))
D(p || q) = D(pK || qK) + L(p,q,K)
L(p,q,KG) = L(p,q,K) + L(pK,qK,G)
```

Here KG means K followed by G, written `G.comp K` in Lean. Posterior rows
on unused reports may be arbitrary normalized versions. The proof uses
the [finite decision library](../../src/fep_formal/formal/decision_risk.lean).
Without relative support the library's real-valued KL convention cannot
represent infinite divergence, so these identities retain that hypothesis.

The nonnegative losses add. A common reverse channel can recover both
original laws through KG exactly if such a channel exists at each stage,
first for p and q and then for pK and qK. Recovery of the two distributions
does not require reconstructing every hidden state.

## A local test for a global comparison

Consider the line of laws q + u(p − q) at u = 0. The directional score on
the support of q is s(x) = p(x)/q(x) − 1. Its mean under q is zero.
The pushed-forward score is the conditional mean t(y) of s given Y = y.

```text
F_in  = Σx q(x) s(x)²
F_out = Σy (qK)(y) t(y)²
F_in − F_out = Σx,y q(x) K(x,y) [s(x) − t(y)]²
```

To see the last identity, expand the square. At each report the centered
cross term sums to zero. The quadratic loss vanishes if and only if the
likelihood ratio is constant across every positive-mass input/report
pair at that report. Bayes' rule makes this equivalent to zero KL loss.
The formal proof also handles reports that occur only under q.

The result `fisher_iff_kl` gives a single-direction test for preservation of
this particular pair of laws. The two losses need not be numerically equal.
This is an algebraic score calculation on a finite support. No
infinite-dimensional differentiability claim is involved.

**Why the direction matters.** Let q be uniform on four states. Merge the
first two states and merge the last two. Moving toward (3,3,1,1)/8 preserves
the Fisher norm. Moving toward (3,1,3,1)/8 instead loses all distinguishing
information. The channel and the reference law are identical in both cases.

## Active inference under partial observation

Use the [generative model](../../src/fep_formal/formal/active_inference.lean).
For each policy a, let r be its predicted outcome law, c the preference
law and A its likelihood ambiguity. Pass both outcomes and preferences
through G, keeping transitions fixed. Under the model's full-support
conditions before and after reporting, the exact score change is

```text
shift(a) = EFE_report(a) − EFE_fine(a)
         = A_report(a) − A_fine(a) − L(r,c,G).
```

The risk reduction is nonnegative. The ambiguity change can have either
sign. Lower expected free energy wins. If a wins initially, b overtakes it
exactly when the initial margin EFE(b) − EFE(a) is smaller than
shift(a) − shift(b). Equality gives a tie. Preserving the epistemic value
alone has a different criterion, recovery of the experiment rows occupied
by that policy. The [planning examples](feedback.md) address adaptive
policies. This comparison holds the reporting transformation fixed.

### A ranking reversal with no noise

Use an identity observation matrix on three states with preferences
(0.45, 0.05, 0.50). Two policies predict (0.75, 0.05, 0.20) and
(0.05, 0.45, 0.50). These predictions can be realized by constant-row
transition matrices. Report only whether the outcome belongs to the first
two states. Ambiguity stays zero for both policies.

| Score difference, second minus first | Fine | Reported |
| --- | ---: | ---: |
| Expected free energy in nats | 0.679029 | −0.192745 |

The second policy now exactly matches the reported preferences. In a
different two-state example with a uniform prediction and matching
preferences, replacing the identity observation by an independent fair
coin raises expected free energy from zero to log 2 through ambiguity alone.

## Path reversal and missing variables

The same comparison applies to the forward and aligned reverse laws of a
[finite path protocol](../../src/fep_formal/formal/path_thermodynamics.lean).
If a bijection exchanges the laws and leaves every reporting probability
unchanged, all observed path divergence vanishes. The posterior term
accounts for the entire original divergence.

For a uniform three-site ring, step clockwise with probability 2/3,
counterclockwise with probability 1/6 and hold otherwise. Reflection
exchanges forward and reverse motion but preserves each report of whether
the walker is at zero. Five steps produce 5 log 2 nats of full divergence
and zero observed divergence. The test enumerates all 729 paths. A physical
heat interpretation requires a separate model of the reversal.

For [blanket mixtures](flow-and-mixtures.md), apply the comparison at each
occupied blanket value to the joint law and the product of its marginals.
The latter dominates the former on finite spaces. A local reporting channel
on each side sends the product to the product of the reported marginals.
The same loss therefore measures the reduction of conditional dependence
after weighting by the blanket law. A sensor coupling both sides can create
dependence, so the product condition matters.

For the [fixed Gaussian flow](flow-and-mixtures.md), the full KL gap
contracts by exp(−2t). A finite encoder needs its own induced probability
laws before these finite results apply. This supplement does not assert
that a quantized observation has the same exponential decay rate.

## Reproduction

From the project root with the pinned Lean and Mathlib environment, run

```sh
(cd lean && lake --wfail build FepSketches)
(cd lean && lake env lean -DwarningAsError=true ../specs/mathematical-foundations/ObservationLoss.lean)
node --test specs/mathematical-foundations/test-observation-loss.mjs
```

The five controls check 2,511 supported experiments on a quarter-mass
grid, two opposite policy effects and the path example. The exact
likelihood-ratio test identifies 645 lossless cases and 1,866 strict losses.
The KL and Fisher calculations use floating-point arithmetic. The 24 theorem
reports are separate from the catalog audit.
