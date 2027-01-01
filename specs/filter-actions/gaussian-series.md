# Predicting a vector and choosing a continuous action

Suppose a sensor can reveal the current state exactly before you make a
single forecast. How much would this reduce the expected squared error of
your forecast several intervals ahead? For the linear Gaussian model below,
the answer is the trace of the initial covariance transported through the
whole sequence. The order of the intervals matters.

[GaussianSeries](../../src/fep_formal/formal/compositions/gaussian_series.lean)
proves this result for the native probability kernels in the
[linear Gaussian semigroup](../../src/fep_formal/formal/linear_gaussian_semigroup.lean).
The initial state has a multivariate Gaussian law with mean $m_0$ and
positive semidefinite covariance $P_0$. This includes a known state with
zero covariance. Each interval has a symmetric positive definite precision
$H_i$, center $c_i$ and duration $t_i\geq 0$. Define

$$
A_i = \exp(-t_i H_i),\qquad
Q_i = H_i^{-1} - A_i H_i^{-1} A_i^\top .
$$

## From a list of kernels to a joint covariance

The kernel for interval $i$ maps state $x$ to a Gaussian with mean
$c_i+A_i(x-c_i)$ and covariance $Q_i$. After each step the marginal
parameters are

$$
m_i=c_i+A_i(m_{i-1}-c_i),\qquad
P_i=A_i P_{i-1} A_i^\top+Q_i.
$$

`step` proves that the updated covariance stays positive semidefinite.
`kernel_law` identifies the Gaussian obtained this way with the law produced
by composing the kernels. `kernel_append` permits a cut anywhere in the
record. `homogeneous` reduces an irregular grid with a common model to a
single transition at the total elapsed time.

Let $R=A_n\cdots A_1$, with $R=I$ on an empty grid. Under the joint law
formed by the initial draw and the full composed kernel, `lag_covariance`
gives

$$
\operatorname{Cov}(X_{0,i},X_{n,j}) = (P_0 R^\top)_{ij}.
$$

The proof integrates the product of centered coordinates under the joint
law. It first averages the terminal coordinate conditional on the initial
state. Its centered mean is the corresponding coordinate of $R(X_0-m_0)$.
The remaining integral uses the initial second moments. Applying this
argument to the predicted law at a cut gives the lag formula from that
cut to the end.

## Decision loss and the value of observing the start

An action $a$ is a forecast in the same Euclidean space as the state. It
does not change the dynamics. `risk_formula` evaluates the integral of
squared Euclidean error under the terminal law,

$$
\mathcal L(a)=\mathbb E\|X_n-a\|^2
=\operatorname{tr}(P_n)+\|m_n-a\|^2.
$$

Thus `strict_optimal` identifies the predictive mean as the unique optimum
and `regret` gives the exact cost of deviating from it. If the initial
state is revealed, the optimal forecast uses the same list starting from
a point mass at that state. `covariance_displacement` shows that changing
the initial covariance cancels every common innovation term in the
difference. By `observation_gain`, the reduction in expected loss after
reoptimizing is

$$
\operatorname{tr}(R P_0 R^\top).
$$

This comparison assumes exact observation at the start and a fixed future
schedule. For noisy scalar observations see the separate
[quadratic decision study](gaussian-actions.md).

## A two-dimensional example

Start at mean zero with identity covariance. The first interval lasts
$\log 2$ with center $(1,0)$ and precision $\operatorname{diag}(1,2)$.
The second lasts $2\log 2$ with center $(-1,2)$ and precision
$U\operatorname{diag}(1,2)U^\top$, where

$$
U=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix}.
$$

The optimal forecast is $(-197/200,177/100)$ and the response is

$$
R=\begin{pmatrix}13/200 & 9/400\\ 9/200 & 73/1600\end{pmatrix}.
$$

The covariance of initial coordinate one with terminal coordinate two is
$9/200$. Reversing the two symmetric evolution matrices would give $9/400$.
The exact value of observing the initial vector is $181/20480$.

## Independent checks

Run `.venv/bin/python -IB specs/filter-actions/check_gaussian_series.py`
from the repository root. The [exact checks](check_gaussian_series.py)
compare matrix predictions with direct enumeration of independent scalar
innovations in each frame's own basis. For variance $v>0$, the two values
$1$ and $-v$ have probabilities $v/(1+v)$ and $1/(1+v)$. For $v=0$ the
draw is zero. These finite distributions reproduce the first two moments
needed for the checks. The Gaussian law identity itself is proved in Lean.

The checks cover 16 prefixes, 64 forecast risks and three homogeneous
grid reductions, including singular priors and a zero-duration interval.
The Lean module is part of the canonical formal manifest. Its verification
runs with the package's [formal resources](../../src/fep_formal/formal/README.md).

## Let the hidden regime choose the grid

The [regime forecast example](examples/RegimeForecast.lean) uses the terminal
Gaussian law of each regime in a discounted feedback problem. The
[composition guide](../../docs/research/active-series.md#combine-gaussian-forecasts-with-a-finite-hidden-regime)
derives the cost of omitting within-regime uncertainty and works through
two different mixtures.
