# Which preferences preserve policy comparisons?

A signal can gain labels without losing information. If one of two equally
preferred labels splits into two equally likely sublabels, pushing preferences
through the sensor gives $(1/2,1/4,1/4)$. A policy predicting the split label
then pays $\log 2$ more than one predicting the unsplit label. The corrected
preference is uniform on all three labels. Both policies pay the same extra
$\log(3/2)$, and so does every mixture.

## A minimax correction

Let $q$ be a finite preference law and $G$ a reporting channel. Assume
a deterministic decoder recovers $y$ from every $z$ with $G(z\mid y)>0$.
Write $Gp$ for the report distribution under forecast $p$, and $h_y$ for
the entropy of the row $G(\cdot\mid y)$ in nats. Define

$$
L(q,G)=\log\sum_y q(y)e^{h_y},\qquad
p_*(y)=q(y)e^{h_y-L(q,G)},\qquad C_G(q)=Gp_*.
$$

For $p\ll q$, measure the change in expected negative log preference by
$\Delta_r(p)=\mathrm{CE}(Gp,r)-\mathrm{CE}(p,q)$. Allow any law $r$ positive
on the support of $C_G(q)$, including laws putting mass on unused reports.
This is equivalent to requiring $Gp\ll r$ for every allowed forecast.

[PreferenceCorrection.lean](PreferenceCorrection.lean) proves two identities.

$$
\Delta_{C_G(q)}(p)=L(q,G),\qquad
\Delta_r(p_*)=L(q,G)+D_{\rm KL}(C_G(q)\Vert r).
$$

The first identity cancels the conditional entropy of the refinement against
the log tilt. The second tests every competing preference at one forecast.
Together they prove that $C_G(q)$ uniquely minimizes the worst increase over
$p\ll q$ (`minimax` and `minimax_iff`). Among candidates $Gs$ where $s$ has the
same support as $q$, a constant increase alone forces $s=p_*$ (`flat_pushforward_iff`).

The decoder preserves state information. Consequently, `efe_adjusted` gives
the same additive shift $L(q,G)$ in one-step expected free energy for every
policy whose forecast is supported by $q$. Under the library's `FullSupport`
hypotheses on both models, `posterior_adjusted` proves equality of normalized
policy posteriors at any real precision. Prior policy masses may vanish.

## When two corrections cost more than one

For a second decodable channel $H$, let $r_D=C_{HG}(q)$ be the direct
correction and $r_S=C_H(C_G(q))$ the successive correction.
[ConditionalRefinement.lean](ConditionalRefinement.lean) applies the second
identity to the composite channel and telescopes the two cost changes.

$$
L(q,G)+L(C_G(q),H)-L(q,HG)=D_{\rm KL}(r_D\Vert r_S)\ge 0.
$$

Both procedures preserve policy contrasts. Their constants and final laws
agree exactly when the second-stage row entropy is constant over $z$ with
$G(z\mid y)>0$, separately for each $y$ with $q(y)>0$
(`penalty_zero_iff_entropy_constant` and `entropy_constant_iff`).

Start with one label, split it fairly in two, then split only the second
intermediate label fairly again. The direct law is $(1/2,1/4,1/4)$.
The successive law is uniform. [PreferenceCorrectionChecks.lean](PreferenceCorrectionChecks.lean)
proves that the excess is exactly $\tfrac12\log(9/8)>0$.

## The limit of any fixed correction

For positive $q$, [UniversalCorrection.lean](UniversalCorrection.lean)
proves `universal_iff`. A single preference $r$ with $Gq\ll r$ preserves all
pairwise differences in one-step expected free energy across all finite
models with preference $q$ exactly when $G$ admits a deterministic decoder.

One two-policy model suffices for necessity. Both policies predict $q$.
One selects a fixed state that emits a random label with law $q$.
The other draws a state with law $q$ and reveals its label. Their preference
costs cancel in the contrast for every $r$. The remaining error equals the
information lost by the revealing policy. Zero loss would allow recovery of
every point mass, forcing a decoder. The witness allows zero state masses.
A fixed model with fewer distinguishable policies can still admit a correction.

## Replay

Run these checks from the checkout root with the pinned Lean workspace prepared.

```bash
bash specs/mathematical-foundations/verify_decision_policy.sh
uv run python -IB specs/mathematical-foundations/check_preference_correction.py
```

The [Lean replay](verify_decision_policy.sh) compiles the supplement
with warnings as errors and checks all public theorem axiom reports.
The [independent Python check](check_preference_correction.py) uses Python
3.10 or newer and absolute tolerance $10^{-12}$. Its five-point grid tests
100 lower certificates, 3,125 cascades with 960 strict penalties and
225 two-policy comparisons with 18 preserved contrasts.
