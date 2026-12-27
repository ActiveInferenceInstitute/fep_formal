"""Independent numerical checks of finite feedback and the deadline experiment.

Only the Python standard library is needed. Run this file for the numerical
ledger. The optional --audit path requires the checkout's verification package.
"""

from __future__ import annotations

import argparse
import json
import math
from dataclasses import dataclass
from functools import cached_property
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
TOL = 2e-12
ACTIONS = (0, 1)
REPORTS = (0, 1, 2)  # 2 denotes a missed deadline
FAIR = (0.5, 0.5)


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def law(weights):
    weights = tuple(weights)
    require(all(math.isfinite(x) and x >= 0 for x in weights), "invalid mass")
    require(abs(math.fsum(weights) - 1) <= 1e-14, "invalid normalization")
    return weights


def kl(p, q):
    pairs = tuple(zip(law(p), law(q), strict=True))
    require(all(not x or y for x, y in pairs), "support mismatch")
    return math.fsum(x * math.log(x / y) for x, y in pairs if x)


def mean(p, f):
    return math.fsum(x * y for x, y in zip(law(p), f, strict=True))


def gibbs(cost, gamma, prior=FAIR):
    """Solve in shifted cost coordinates, ignoring forbidden actions."""
    require(math.isfinite(gamma) and gamma > 0, "nonpositive precision")
    pairs = tuple(zip(law(prior), cost, strict=True))
    low = min(c for p, c in pairs if p)
    weights = tuple(p * math.exp(-gamma * (c - low)) if p else 0 for p, c in pairs)
    z = math.fsum(weights)
    return low - math.log(z) / gamma, law(w / z for w in weights)


def deadline(p, w, c, gamma):
    """Expand target and missed-report branches before comparing closed forms."""
    require(0 <= p <= 1 and 0 <= w <= 1 and math.isfinite(c), "invalid task")
    terminal = []
    for belief in (FAIR, (0, 1), (1, 0)):
        costs = [mean(belief, (w * (a != x) for x in ACTIONS)) for a in ACTIONS]
        terminal.append(gibbs(costs, gamma)[0])
    request = c + mean((1 - p, p / 2, p / 2), terminal)
    _, policy = gibbs((terminal[0], request), gamma)
    z = gamma * w / 2
    premium = (z + math.log1p(math.exp(-2 * z)) - math.log(2)) / gamma
    logit = gamma * (p * premium - c)
    purchase = math.exp(min(logit, 0)) / (1 + math.exp(-abs(logit)))
    require(abs(purchase - policy[1]) < TOL, "deadline odds")
    require(abs(terminal[0] - terminal[1] - premium) < TOL, "premium")
    require(-TOL <= premium <= min(w / 2, gamma * w * w / 8) + TOL, "upper bound")
    require(w / 2 - math.log(2) / gamma <= premium + TOL, "lower bound")
    return p * premium, policy[1]


@dataclass(frozen=True)
class World:
    """Memory is the last report. Missing resets the next prior to fair.

    A driven transition targets the chosen bit with probability .9.
    In passive motion the persistence probability is .85. The observation
    channel depends only on the resulting state. Preferences are normalized.
    """

    authority: float
    arrival: float
    corruption: float

    def __post_init__(self):
        require(0 <= self.authority <= 1 and 0 < self.arrival < 1, "support")
        require(0 <= self.corruption <= 1, "recognizer")

    @cached_property
    def rows(self):
        return {(b, a): self._derive(b, a) for b, a in product(REPORTS, ACTIONS)}

    def row(self, b, a):
        return self.rows[b, a]

    def _derive(self, b, a):
        u = (0.15, 0.85, 0.5)[b]
        passive = 0.15 + 0.7 * u
        v = (1 - self.authority) * passive + self.authority * (0.1 + 0.8 * a)
        pred = law((1 - v, v))
        p = self.arrival
        channel = [law((0.9 * p, 0.1 * p, 1 - p)), law((0.1 * p, 0.9 * p, 1 - p))]
        obs = law(mean(pred, (r[o] for r in channel)) for o in REPORTS)
        pref = law((0.19, 0.64, 0.17))
        information, error = [], []
        for o in REPORTS:
            post = law(pred[x] * channel[x][o] / obs[o] for x in ACTIONS)
            # A stale recognizer for action 1 sometimes substitutes the old prior.
            beta = a * self.corruption
            q = law((1 - beta) * post[x] + beta * (1 - u, u)[x] for x in ACTIONS)
            information.append(kl(post, pred))
            # Independent reconstruction from the latent joint, including misses.
            vfe = mean(q, (math.log(q[x] / (pred[x] * channel[x][o])) for x in ACTIONS))
            gap = vfe + math.log(obs[o])
            require(abs(gap - kl(q, post)) < TOL, "VFE gap")
            error.append(gap)
        pragmatic = mean(obs, (-math.log(x) for x in pref))
        efe = pragmatic - mean(obs, information)
        ambiguity = mean(pred, (mean(r, (-math.log(l) for l in r)) for r in channel))
        require(abs(efe - kl(obs, pref) - ambiguity) < TOL, "EFE decomposition")
        return obs, efe, mean(obs, error)


def plan(world, n, gamma, eta):
    values = {(0, b): 0.0 for b in REPORTS}
    policy = {}
    for i, b in product(range(n), REPORTS):
        costs = []
        for a in ACTIONS:
            obs, efe, gap = world.row(b, a)
            costs.append(efe + eta * gap + mean(obs, (values[i, o] for o in REPORTS)))
        values[i + 1, b], policy[i, b] = gibbs(costs, gamma)
    return values, policy


def paths(world, n, gamma, policy, comparator):
    """Forward enumeration. No Bellman values are used in this calculation."""
    paths = []
    for history in product(tuple(product(ACTIONS, REPORTS)), repeat=n):
        b, mass, cost, recognition, regret = 2, 1.0, 0.0, 0.0, 0.0
        for i, (a, o) in zip(reversed(range(n)), history, strict=True):
            obs, efe, gap = world.row(b, a)
            pi = policy[i, b]
            mass *= pi[a] * obs[o]
            cost += efe + math.log(pi[a] / FAIR[a]) / gamma
            recognition += gap
            regret += math.log(pi[a] / comparator[i, b][a]) / gamma
            b = o
        paths.append((mass, cost, recognition, regret))
    weights = law(row[0] for row in paths)
    return tuple(mean(weights, c) for c in list(zip(*paths, strict=True))[1:])


def censored(p, q, retention):
    """The missing symbol stays in the alphabet even when its mass is zero."""
    require(len(p) == len(q) == len(retention), "record length")
    require(all(0 <= k <= 1 for k in retention), "retention")

    def observe(dist):
        kept = tuple(x * k for x, k in zip(dist, retention, strict=True))
        missed = tuple(x * (1 - k) for x, k in zip(dist, retention, strict=True))
        return law((*kept, math.fsum(missed))), missed

    full = kl(p, q)
    a, ap = observe(p)
    b, bp = observe(q)
    seen = kl(a, b)
    hidden = 0
    if a[-1] > 0:
        hidden = a[-1] * kl([x / a[-1] for x in ap], [x / b[-1] for x in bp])
    require(abs(full - seen - hidden) < TOL, "hidden posterior information")
    require(min(retention) * full - TOL <= seen <= full + TOL, "visibility interval")
    if min(retention) == max(retention):
        require(abs(seen - retention[0] * full) < TOL, "independent erasure")
    return {"seen": seen, "hidden": hidden, "retained": 1 - a[-1]}


def aggregate(keys, p, q):
    """Finite deterministic readout, preserving null cells in either law."""
    groups = {}
    for key, x, y in zip(keys, p, q, strict=True):
        g = groups.setdefault(key, [[], []])
        g[0].append(x)
        g[1].append(y)
    return kl(*(law(math.fsum(g[j]) for g in groups.values()) for j in (0, 1)))


def mask_profile(histories, p, q):
    """Conditional mean divergence by the number of retained timestamps."""
    n = len(histories[0])
    groups = [[] for _ in range(n + 1)]
    for mask in product((False, True), repeat=n):
        keys = [
            tuple(z if flag else None for z, flag in zip(h, mask, strict=True))
            for h in histories
        ]
        groups[sum(mask)].append(aggregate(keys, p, q))
    return tuple(math.fsum(g) / len(g) for g in groups)


def iid_mask(profile, rate):
    """The mask is observed and has the same Binomial count law under both policies."""
    require(0 <= rate <= 1, "time retention")
    n = len(profile) - 1
    masses = law(
        math.comb(n, j) * rate**j * (1 - rate) ** (n - j) for j in range(n + 1)
    )
    return mean(masses, profile)


def patchy(histories, p, q, keep):
    """Explicitly sum the joint law with time- and action-dependent missingness."""
    n = len(histories[0])
    keys, joint_p, joint_q, all_rates = [], [], [], []
    floor = 1.0
    for h, x, y in zip(histories, p, q, strict=True):
        rates = tuple(keep(n - 1 - i, z) for i, z in enumerate(h))
        require(all(0 <= k <= 1 for k in rates), "local retention")
        floor = min(floor, *rates)
        all_rates.append(math.prod(rates))
        for mask in product((False, True), repeat=n):
            mass = math.prod(
                k if flag else 1 - k for k, flag in zip(rates, mask, strict=True)
            )
            keys.append(
                tuple(z if flag else None for z, flag in zip(h, mask, strict=True))
            )
            joint_p.append(x * mass)
            joint_q.append(y * mass)
    seen = aggregate(keys, joint_p, joint_q)
    complete_only = censored(p, q, all_rates)["seen"]
    full = kl(p, q)
    require(floor**n * full <= complete_only + TOL, "time floor")
    require(complete_only - TOL <= seen <= full + TOL, "patch contraction")
    return seen, complete_only


def public_observer(world, n, candidate, reference):
    """Compare emitted predictions at public memory. Sum under candidate occupancy."""
    t = world.authority
    passive = World(0, world.arrival, world.corruption)
    driven = World(1, world.arrival, world.corruption)
    mass = (0.0, 0.0, 1.0)
    seen = exposed = curvature = 0.0
    for i in reversed(range(n)):
        following = [0.0] * 3
        for b in REPORTS:

            def output(world, policy, i=i, b=b):
                return law(
                    mean(policy[i, b], (world.row(b, a)[0][o] for a in ACTIONS))
                    for o in REPORTS
                )

            p, q = output(world, candidate), output(world, reference)
            active_p, active_q = output(driven, candidate), output(driven, reference)
            s = passive.row(b, 0)[0]
            require(min(s) > 0, "passive support")
            for line, active in ((p, active_p), (q, active_q)):
                require(
                    all(
                        abs(z - (1 - t) * u - t * v) < TOL
                        for z, u, v in zip(line, s, active, strict=True)
                    ),
                    "mixture failure",
                )
            seen += mass[b] * kl(p, q)
            exposed += mass[b] * t * kl(candidate[i, b], reference[i, b])
            curvature += mass[b] * math.fsum(
                (x - y) ** 2 / z for x, y, z in zip(active_p, active_q, s, strict=True)
            )
            for o in REPORTS:
                following[o] += mass[b] * p[o]
        mass = law(following)
    require(seen <= exposed + TOL, "exposure")
    require((1 - t) * seen <= t * t * curvature + TOL, "passive envelope")
    return seen, exposed, curvature


def retry(t, p=(0.8, 0.2), q=FAIR):
    """Two messages, one possible retry. Sum all 36 action and observation histories."""
    require(0 <= t <= 1, "transmission")
    d = kl(p, q)
    histories = list(product(tuple(product(ACTIONS, REPORTS)), repeat=2))

    def likelihood(h, policy):
        mass = 1.0
        missed = False
        for a, o in h:
            mass *= (policy if missed else q)[a]
            mass *= (1 - t) if o == 2 else t * int(a == o)
            missed = o == 2
        return mass

    a, b = (law(likelihood(h, r) for h in histories) for r in (p, q))
    full = kl(a, b)
    visible = aggregate([tuple(o for _, o in h) for h in histories], a, b)
    require(abs(full - (1 - t) * d) < TOL, "retry history")
    require(abs(visible - t * full) < TOL, "retry observation")
    require(visible <= d / 4 + TOL, "retry maximum")
    return {"w": t, "full": full, "visible": visible}


def records(world, n, candidate, optimum, scaled_gap):
    """Compute both joint laws without using the sum of local log ratios."""
    histories = list(product(tuple(product(ACTIONS, REPORTS)), repeat=n))

    def history_probability(pi, history):
        b, prob = 2, 1.0
        for i, (a, o) in zip(reversed(range(n)), history, strict=True):
            prob *= pi[i, b][a] * world.row(b, a)[0][o]
            b = o
        return prob

    p, q = (
        law(history_probability(pi, h) for h in histories)
        for pi in (candidate, optimum)
    )
    full = kl(p, q)
    require(abs(full - scaled_gap) < TOL, "whole path KL")
    for rate in (0, 0.1, 0.5, 0.9, 1):
        censored(p, q, [rate] * len(p))
    biased = censored(p, q, [0.9 if h[0][0] else 0.2 for h in histories])

    def last(dist):
        return law(
            math.fsum(x for x, h in zip(dist, histories, strict=True) if h[-1][1] == o)
            for o in REPORTS
        )

    last_report = kl(last(p), last(q))
    require(-TOL <= last_report <= full + TOL, "last report contraction")
    external = aggregate([tuple(o for _, o in h) for h in histories], p, q)
    require(last_report - TOL <= external <= full + TOL, "external contraction")
    seen, exposure, curvature = public_observer(world, n, candidate, optimum)
    require(abs(seen - external) < TOL, "public memory chain rule")
    require(abs(exposure - world.authority * full) < TOL, "external cap")
    if world.authority == 0:
        require(abs(external) < TOL, "passive invisibility")
    profile = mask_profile(histories, p, q)
    half, complete = patchy(histories, p, q, lambda _i, _z: 0.5)
    require(abs(half - iid_mask(profile, 0.5)) < TOL, "independent mask mixture")
    require(abs(complete - 0.5**n * full) < TOL, "complete record probability")
    informative, reduced = patchy(
        histories, p, q, lambda i, z: 0.2 + 0.5 * z[0] + 0.1 * (i % 2)
    )
    return {
        **{f"mask_{j}": v for j, v in enumerate(profile)},
        "external": external,
        "exposure": exposure,
        "curvature_budget": curvature,
        "patch_half": half,
        "complete_half": complete,
        "patch_selective": informative,
        "complete_selective": reduced,
        "path_kl": full,
        "last_report": last_report,
        "biased_seen": biased["seen"],
        "biased_hidden": biased["hidden"],
        "biased_retained": biased["retained"],
    }


def episode(world, surrogate, n=3, gamma=4.0, eta=2.0):
    require(1 <= n <= 5 and eta >= 0, "audit horizon or weight")
    v, base = plan(world, n, gamma, 0)
    u, adapted = plan(world, n, gamma, eta)
    s, transferred = plan(surrogate, n, gamma, 0)
    value, priced = v[n, 2], u[n, 2]
    j0, r0, _ = paths(world, n, gamma, base, base)
    j1, r1, gap = paths(world, n, gamma, adapted, base)
    jt, _, _ = paths(world, n, gamma, transferred, base)
    require(abs(j0 - value) < TOL, "base evaluation")
    require(abs(j1 - value - gap) < TOL, "occupancy identity")
    require(abs(j1 + eta * r1 - priced) < TOL, "joint optimum")
    require(-TOL <= gap <= eta * (r0 - r1) + TOL, "adaptation budget")

    def backup(model, i, b, a):
        obs, g, _ = model.row(b, a)
        return g + mean(obs, (s[i, o] for o in REPORTS))

    delta = {
        (i, b, a): backup(world, i, b, a) - backup(surrogate, i, b, a)
        for i, b, a in product(range(n), REPORTS, ACTIONS)
    }
    transfer_bound = n * (max(delta.values()) - min(delta.values()))
    require(-TOL <= jt - value <= transfer_bound + TOL, "transfer bound")
    # Independently propagate occupancy for a policy distinct from either optimum.
    _, _, kl_to_s = paths(world, n, gamma, adapted, transferred)
    mass = (0.0, 0.0, 1.0)
    correction = 0.0
    for i in reversed(range(n)):
        following = [0.0] * 3
        for b, a in product(REPORTS, ACTIONS):
            w = mass[b] * adapted[i, b][a]
            correction += w * delta[i, b, a]
            for o, p in enumerate(world.row(b, a)[0]):
                following[o] += w * p
        mass = law(following)
    require(abs(j1 - s[n, 2] - correction - kl_to_s) < TOL, "transfer identity")
    return {
        **records(world, n, adapted, base, gamma * gap),
        "horizon": n,
        "paths_per_policy": 6**n,
        "precision": gamma,
        "recognition_price": eta,
        "base_action": base[n - 1, 2][1],
        "adapted_action": adapted[n - 1, 2][1],
        "base_cost": j0,
        "adapted_cost": j1,
        "base_error": r0,
        "adapted_error": r1,
        "control_regret": gap,
        "recognition_saving": eta * (r0 - r1),
        "joint_saving": j0 + eta * r0 - priced,
        "transfer_regret": jt - value,
        "transfer_bound": transfer_bound,
    }


def numerical():
    sweep = [
        deadline(p, w, c, g)
        for p, w, c, g in product(
            (0, 0.25, 0.75, 1),
            (k / 32 for k in range(33)),
            (0, 0.12, 0.5),
            (0.25, 1, 4, 20),
        )
    ]
    target = World(0.8, 0.75, 0.65)
    stale = World(0.3, 0.45, 0.65)
    cases = [
        episode(World(w, p, a), stale, n, eta=e)
        for w, p, a, n, e in product(
            (0, 0.8, 1), (0.1, 0.75), (0, 0.65), (1, 2, 3), (0, 2)
        )
    ]
    return {
        "absolute_tolerance": TOL,
        "deadline_cases": len(sweep),
        "retry_curve": [retry(i / 100) for i in range(101)],
        "feedback_cases": len(cases),
        "deadline_examples": [deadline(0.75, w, 0.12, 4) for w in (0.6, 0.8)],
        "illustration": episode(target, stale),
    }


def bind_audit(path):
    from fep_formal.verification.formalism_audit import validate_formalism_audit_receipt

    defects = validate_formalism_audit_receipt(path, ROOT)
    require(not defects, str(defects))
    data = json.loads(path.read_text())
    groups = {
        "FEP.AdaptiveValue.Dynamic.": "FepSketches.adaptive_value",
        "FEP.AgencyWitness.Deadline.": "FepSketches.agency_witness",
    }
    result = {}
    for prefix, owner in groups.items():
        rows = [
            r
            for r in data["declaration_evidence"]
            if r["declaration"].startswith(prefix)
        ]
        require(bool(rows), "empty proof group")
        for r in rows:
            require(r["resolved"] and r["formal_module"] == owner, "wrong proof owner")
            require(
                set(r["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
                "axiom",
            )
            result[r["declaration"]] = owner
    return {"source_sha256": data["source_sha256"], "owners": result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path)
    args = parser.parse_args()
    result = numerical()
    if args.audit:
        result["lean"] = bind_audit(args.audit)
    print(json.dumps(result, allow_nan=False, indent=2, sort_keys=True))
