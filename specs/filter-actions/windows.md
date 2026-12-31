# How much of the past and future matters?

## The shortest window that certifies a preference

An online filter has already processed the full record. A second observer
restarts with an arbitrary belief and sees some suffix of that record.
Use the same transition and sensor at each time and require the updates
to be defined for both observers. For the reference trajectory, retain
the gain $k_i=d_iM_i/Z_i$ at step $i$ as in the
[finite filter bound](README.md#from-one-reading-to-an-entire-suffix).
The empty product is one. Then

$$
r_0=1,\qquad r_i=\min(1,k_i r_{i-1}),\qquad
r_t=\min_{0\le n\le t}\prod_{j=0}^{n-1} k_{t-j}.
$$

[MemoryWindow.lean](MemoryWindow.lean) proves both the inequality for
every window and attainment by a window. Internally it stores the
gains newest first. For example, chronological gains $10,1/100$ give
a full product of $1/10$ and a better one-step bound of $1/100$.
Reversing the gains raises the capped bound to $1/10$.

Let $w$ be the range of the statewise loss difference between a rival
and the chosen action. Let $g$ be the rival's expected loss minus that
of the chosen action under the final reference belief. There is a window
whose product times $w$ is strictly below $g$ exactly when $wr_t<g$.
The theorem `shortest` gives the first length at which this happens.
Scan from the newest gain, testing length zero first. Products need not
decrease as lengths grow. For a longer common suffix containing a
certifying window, the capped recursion keeps the same guarantee.

`Track.select` gives the reference choice at the other posterior if
every rival passes, possibly at different lengths. The longest of those
lengths suffices for the comparison. This is minimality for the stated
bound. The actual actions may agree sooner. Computing the gains and
final gaps still requires the reference trajectory. This terminal test
alone cannot guarantee that two feedback controllers took the same
earlier actions. For that use [synchronize](README.md#certifying-feedback-from-a-single-record).

[Exact checks](check_memory.py) cover 3,906 lists including zero gains
and 6,912 pairs of reset-model posteriors. Of 288 reference records,
226 certify a live-versus-reset decision. With $d=e=1/2$, an initially
live left state and readings `01011`, the four-reading radius $15/38$
equals the threshold. The five-reading radius $9/38$ passes strictly.

## One bound for every future time

Finite-horizon averages can hide highly persistent records. Let $G_n$
be a nonnegative cost in a binary observation tree. At every node suppose
the conditional mean of the next cost is at most $d$ times the present
cost, for $d>0$. Neither independence nor a uniform bound on individual
changes is required. [Anytime.lean](Anytime.lean) constructs an explicit
law by splitting the unit interval at each node in proportion to its
conditional report probabilities. A single uniform draw selects the path.

For every $K>0$, including the initial decision in the event,

$$
\Pr\{\exists n\ge0\colon G_n\ge Kd^n\}\le G_0/K.
$$

The proof stops descending a subtree once its root crosses the boundary.
Otherwise it combines its two children using the drift assumption.
The finite crossing events increase to the all-time event. If $d\le1$,
using $K=\varepsilon/d^N$ gives

$$
\Pr\{\exists n\ge N\colon G_n\ge\varepsilon\}
\le d^N G_0/\varepsilon .
$$

For example, at $d=1/2$, $G_0=2/3$ and $\varepsilon=1/20$, the probability
of any such excursion from time 11 onward is at most $5/768$, under 1%.
This includes every later decision, even a time chosen after observing
the path.

Sending $K$ to infinity proves that a single finite, path-dependent
multiple of $d^n$ bounds all costs almost surely. For $d<1$, the costs
then converge to zero and their sum is finite almost surely. The theorem
`reset_summable_ae` instantiates the drift with the exact posterior
predictive probabilities and excess loss in the
[reset example](README.md#a-sharp-threshold-for-memory-and-regret).

At its fixed point, the first $n$ hits have probability $4^{-n}$ and
$G_n/d^n=2^n(2/3)$ there. Every fixed prefactor therefore fails on a
positive-probability set for some finite depth. The infinite hit record
has probability zero. With the chosen half-open intervals its nested
intervals shrink toward the excluded endpoint one. These facts are
consistent with almost-sure summability.

[First-crossing checks](check_anytime.py) compare stopped trees to
complete enumeration, including a fair-bit example attaining both
bounds with probability $1/8$. See [replay](README.md#replay).
