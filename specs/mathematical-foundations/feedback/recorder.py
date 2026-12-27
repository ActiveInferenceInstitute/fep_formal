"""Independent rational audit of the four-slot experiment. Python 3.11+, no dependencies."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

SIZE = Q(1, 10)
ALPHABET = "-01"
P, Q0 = [
    dict(zip(ALPHABET, map(Q, vals), strict=True))
    for vals in (("3/4", "1/5", "1/20"), ("3/4", "1/8", "1/8"))
]


def histories():
    """Generate fresh draws only, then expand them into visible and latent coordinates."""
    for more in product((0, 1), repeat=3):
        for source in product(ALPHABET, repeat=sum(more) + 1):
            j = 0
            word = source[0]
            p, q = P[word] / 8, Q0[word] / 8
            for fresh in more:
                if fresh:
                    j += 1
                    p *= P[source[j]]
                    q *= Q0[source[j]]
                word += source[j]
            yield word, "".join(map(str, more)), p, q


def solution(rows):
    """Compute the calibrated, randomized threshold using exact cumulative masses."""
    assert sum(p for p, q in rows.values()) == sum(q for p, q in rows.values()) == 1
    for score in sorted({p / q for p, q in rows.values()}, reverse=True):
        hi = sum(q for p, q in rows.values() if p > score * q)
        at = sum(q for p, q in rows.values() if p == score * q)
        if hi + at >= SIZE:
            t = (SIZE - hi) / at
            v = {
                k: t if p == score * q else Q(p > score * q)
                for k, (p, q) in rows.items()
            }
            assert sum(q * v[k] for k, (p, q) in rows.items()) == SIZE
            return score, t, sum(p * v[k] for k, (p, q) in rows.items()), v
    raise AssertionError("Probability mass missing")


def project(rows, key):
    table = defaultdict(lambda: [Q(), Q()])
    for h, (p, q) in rows.items():
        r = table[key(h)]
        r[0] += p
        r[1] += q
    return dict(table)


def calculate(study=None):
    """Enumerate the fixed experiment and optionally cross-check its two GNN rules."""
    full = {(w, b): (p, q) for w, b, p, q in histories()}
    words = project(full, lambda h: h[0])
    c, t, beta, u = solution(full)
    cv, tv, lower_beta, v = solution(words)
    assert (c, beta, lower_beta) == (Q(8, 5), Q(482359, 2560000), Q(89621, 480000))
    flags = defaultdict(set)
    costs = defaultdict(Q)
    for (w, h), (p, q) in full.items():
        flags[w].add((p > c * q) - (p < c * q))
        costs[w] += (p - c * q) * (u[w, h] - v[w])
    assert min(costs.values()) >= 0 and sum(costs.values()) == beta - lower_beta
    mixed = sorted(w for w, s in flags.items() if {-1, 1} <= s)
    assert mixed == ["0001", "0010", "0100", "1000"]

    # For any set of words on which the recorder may send extra information,
    # allow *all* flags there. This relaxation gives necessary feasibility
    # bounds even if a much larger alphabet is allowed on selected words.
    def interval(extra):
        low = high = Q()
        for w, (_, q) in words.items():
            if w in extra:
                for (z, b), (p0, q0) in full.items():
                    if z == w:
                        low += q0 * (p0 > c * q0)
                        high += q0 * (p0 >= c * q0)
            else:
                if {-1, 1} <= flags[w]:
                    return None
                low += q * (1 in flags[w])
                high += q * (-1 not in flags[w])
        return low, high

    conflict_only = interval(mixed)
    assert conflict_only == (Q(3805, 32768), Q(7165, 32768)) and conflict_only[0] > SIZE
    # Only words with more than one sign can affect the bounds.
    candidates = sorted(w for w, s in flags.items() if len(s) > 1)
    assert len(candidates) == 10
    solutions = []
    tried = 0
    for n in range(6):
        for extra in combinations(candidates, n):
            bounds = interval(extra)
            tried += 1
            if bounds and bounds[0] <= SIZE <= bounds[1]:
                solutions.append(sorted(set(extra) - set(mixed)))
    assert solutions == [["--00"], ["00--"]]
    results = {}
    for extra, flag_index in [("--00", 2), ("00--", 0)]:

        def encoded(h, extra=extra, flag_index=flag_index):
            w, b = h
            if w in mixed:
                return w, int(b == "111")
            if w == extra:
                return w, int(b[flag_index])
            return w, None

        refined = project(full, encoded)
        ranges = defaultdict(set)
        for h, (p, q) in full.items():
            ranges[encoded(h)].add((p > c * q) - (p < c * q))
        assert all(not {-1, 1} <= r for r in ranges.values())
        lo = sum(q for k, (_, q) in refined.items() if 1 in ranges[k])
        hi = sum(q for k, (_, q) in refined.items() if -1 not in ranges[k])
        assert (lo, hi) == (Q(3133, 32768), Q(7165, 32768))
        gamma = (SIZE - lo) / (hi - lo)
        assert gamma == Q(719, 20160)
        decision = {
            k: Q(1) if 1 in r else Q(0) if -1 in r else gamma for k, r in ranges.items()
        }
        size = sum(q * decision[encoded(h)] for h, (p, q) in full.items())
        hit = sum(p * decision[encoded(h)] for h, (p, q) in full.items())
        assert (
            size == SIZE and hit == solution(refined)[2] == beta and len(refined) == 86
        )
        results[extra] = {
            "flag_index": flag_index,
            "interval": (lo, hi),
            "free_probability": gamma,
            "size": size,
            "power": hit,
            "classes": len(refined),
            "flagged_mass": [
                sum(val[i] for w, val in words.items() if w in mixed + [extra])
                for i in (0, 1)
            ],
        }
    if study is not None:
        if study.get("schema") != "observable-evidence/v1":
            raise ValueError("Expected observable-evidence/v1")
        for design, rule in [
            ("marked", (c, t, beta)),
            ("hidden", (cv, tv, lower_beta)),
        ]:
            expected = dict(
                zip(("cutoff", "tie_probability", "power"), map(str, rule), strict=True)
            )
            expected["false_positive"] = str(SIZE)
            if study["four"][design] != expected:
                raise ValueError(f"Disagreement on {design} decision")
    return {
        "positive_histories": len(full),
        "visible_words": len(words),
        "varying_words": candidates,
        "subsets_checked": tried,
        "obligatory": mixed,
        "interval_after_four": conflict_only,
        "minimum_words": 5,
        "restorations": results,
        "masked_loss": beta - lower_beta,
        "penalties": {w: d for w, d in sorted(costs.items()) if d},
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization to enable all audit checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--study",
        type=Path,
        help="Check both four-slot flag rules against a GNN export",
    )
    path = parser.parse_args().study
    study = json.loads(path.read_text(encoding="utf-8")) if path is not None else None
    print(json.dumps(calculate(study), indent=2, default=str, sort_keys=True))
