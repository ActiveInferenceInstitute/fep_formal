"""Validate exact LP witnesses, weighted obstructions and their Lean translation."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

BASE = Path(__file__).resolve().parent
DESIGN = BASE / "decision-design"
START = "-- Begin generated decision instances"
END = "-- End generated decision instances"
PLANS = {
    "line": ("line", None, None),
    "square": ("square", [(1, 3)], 0),
    "near-line": (
        "nearLine",
        [(0, 1), (0, 2), (1, 2), (2, 3), (2, 3), (3, 4), (3, 4)],
        2,
    ),
}


def vec(items):
    return "![" + ", ".join(map(str, items)) + "]"


def signs(word):
    return vec("true" if ch == "+" else "false" for ch in word)


def hit(word, edges):
    return sum(word[i] != word[j] for i, j in edges)


def generate(cert, prefix, edges, cap):
    rows = cert["points"]
    size = len(rows)
    chosen, cuts = cert["menu"], cert["cuts"]
    b = cert["margin"]
    p, a = prefix + "Points", prefix + "Menu"
    lines = [
        f"def {p} : Fin {size} → Fin {len(rows[0])} → ℝ :=",
        "  " + vec(vec(row) for row in rows),
        f"def {a} : Fin {len(chosen)} → Fin {len(rows[0])} → ℝ :=",
        "  " + vec(vec(cuts[s]["difference"]) for s in chosen),
    ]
    tags = {}
    for i, word in enumerate(sorted(cuts)):
        cut = cuts[word]
        tag = f"{prefix}Cut{i}"
        tags[word] = tag
        diff = vec(cut.get("difference", [0] * len(rows[0])))
        dual = vec(cut["dual"])
        margin = cut["margin"]
        lines += [
            "",
            f"-- {word}",
            f"theorem {tag} :",
            f"    Primal {p} {signs(word)} {diff} ({margin}) ∧",
            f"    Dual {p} {signs(word)} {dual} ({margin}) := by",
            f"  norm_num [Primal, Box, Dual, score, sign, {p}, Fin.forall_fin_succ, Fin.sum_univ_succ]",
        ]
    l, r = zip(*edges, strict=True)
    lines += [
        "",
        f"theorem {prefix}_optimal : Optimal {p} {a} ({b}) := by",
        f"  let l : Fin {len(edges)} → Fin {size} := {vec(l)}",
        f"  let r : Fin {len(edges)} → Fin {size} := {vec(r)}",
        f"  have hg : Guard {p} l r {cap} ({b}) := by",
        "    apply guard_of_normalized 0",
        "    intro s hs",
        f"    have h : s = {vec(['true'] + [f's {k}' for k in range(1, size)])} := by",
        "      funext i",
        "      fin_cases i <;> simp [hs]",
        "    rw [h]",
        "    " + " <;> ".join(f"cases s {k}" for k in range(1, size)),
    ]
    for tail in product("-+", repeat=size - 1):
        word = "+" + "".join(tail)
        if hit(word, edges) <= cap:
            lines += [
                "    · exact Or.inl (by norm_num [load, l, r, Fin.sum_univ_succ])"
            ]
        else:
            lines += [f"    · exact Or.inr (obstruction {tags[word]}.2 (by norm_num))"]
    lines += [
        f"  have ha : Achieves {p} {a} ({b}) := by",
        f"    apply coverage {vec(signs(s) for s in chosen)} (by norm_num)",
        "    · intro i",
        "      fin_cases i",
    ]
    for word in chosen:
        tag = tags[word]
        lines += [
            f"      · exact ⟨{tag}.1.1, fun y => le_trans (by norm_num) ({tag}.1.2 y)⟩"
        ]
    lines += [
        "    · decide",
        "  exact optimal_of_guard ha (by norm_num) (by decide) hg (by norm_num)",
    ]
    return "\n".join(lines)


def generate_ordered(cert, prefix, include_points):
    rows = cert["points"]
    cuts = cert["cuts"]
    m = len(rows)
    ordered = ["+" * i + "-" * (m - i) for i in range(1, m)]
    require(m == 5, "ordered size")
    word = ordered[0]
    b = cuts[word]["margin"]
    w = cuts[word]["dual"]
    p, a = prefix + "Points", prefix + "Ordered"
    require(covers(ordered, m), "ordered coverage")
    require(
        min(exact(cuts[s]["margin"]) for s in ordered) == exact(b) > 0, "ordered floor"
    )
    require(all(exact(q) == 0 for q in w[2:]), "dual support")
    lines = []
    if include_points:
        lines += [
            f"def {p} : Fin {m} → Fin {len(rows[0])} → ℝ :=",
            "  " + vec(vec(row) for row in rows),
        ]
    lines += [
        f"def {a} : Fin {len(ordered)} → Fin {len(rows[0])} → ℝ :=",
        "  " + vec(vec(cuts[s]["difference"]) for s in ordered),
        "",
        f"theorem {prefix}_best : BestMargin {p} {a} ({b}) := by",
        f"  have h : Achieves {p} {a} ({b}) := by",
        f"    apply coverage {vec(signs(s) for s in ordered)} (by norm_num)",
        "    · intro i",
        f"      fin_cases i <;> norm_num [Primal, Box, score, sign, {p}, {a},",
        "        Fin.forall_fin_succ, Fin.sum_univ_succ]",
        "    · decide",
        "  apply best_of_pair h (show (0 : Fin 5) ≠ 1 by decide)",
        "  intro s hs ht",
        f"  have hd : Dual {p} s {vec(w)} ({b}) := by",
        f"    norm_num [Dual, {p}, hs, ht, sign, Fin.forall_fin_succ, Fin.sum_univ_succ]",
        "  exact obstruction hd le_rfl",
    ]
    return "\n".join(lines)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def exact(value):
    """Only canonical rational literals can be interpolated into the Lean proof."""
    require(type(value) in (str, int), "rational type")
    q = Q(value)
    require(str(q) == str(value), "noncanonical literal")
    return q


def vector(values, size):
    require(isinstance(values, list) and len(values) == size, "vector shape")
    return tuple(map(exact, values))


def check_cut(points, word, cut):
    m, d = len(points), len(points[0])
    s = [1 if ch == "+" else -1 for ch in word]
    b = exact(cut["margin"])
    fields = {"margin", "dual"} | ({"difference"} if b else set())
    require(set(cut) == fields and b >= 0, "cut schema")
    w = vector(cut["dual"], m)
    require(min(w) >= 0 and sum(w) == 1, "dual simplex")
    v = [sum(w[i] * s[i] * points[i][j] for i in range(m)) for j in range(d)]
    require(sum(map(abs, v)) == b, "dual value")
    a = vector(cut.get("difference", [0] * d), d)
    require(max(map(abs, a)) <= 1, "primal box")
    gaps = [s[i] * sum(a[j] * row[j] for j in range(d)) for i, row in enumerate(points)]
    require(min(gaps) == b, "signed primal margin")
    return b


def covers(menu, size):
    return all(any(s[i] != s[j] for s in menu) for i, j in combinations(range(size), 2))


def check_menu(problem, cert, edges, cap):
    require(set(problem) == {"posteriors"}, "expected unweighted example")
    require(set(cert) == {"points", "cuts", "menu", "margin"}, "certificate schema")
    rows = problem["posteriors"]
    m, d = len(rows), len(rows[0])
    points = [vector(row, d) for row in rows]
    require(m >= 2 and d > 0 and len(set(points)) == m, "distinct rows")
    require(all(min(row) >= 0 and sum(row) == 1 for row in points), "simplex")
    require([vector(row, d) for row in cert["points"]] == points, "posterior table")
    words = {"+" + "".join(s) for s in product("+-", repeat=m - 1)} - {"+" * m}
    cuts = cert["cuts"]
    require(set(cuts) == words, "word inventory")
    values = {s: check_cut(points, s, cuts[s]) for s in words}
    chosen, b = cert["menu"], exact(cert["margin"])
    k = len(chosen)
    feasible = {s for s in words if values[s] > 0}
    require(0 < k == len(set(chosen)) and set(chosen) <= feasible, "strict menu")
    require(covers(chosen, m), "missed pair")
    require(min(values[s] for s in chosen) == b, "menu margin")
    if edges is not None:
        require(2 ** (k - 1) < m, "count witness")
        require(all(0 <= i < j < m for i, j in edges), "weighted edges")
        require(len(edges) > cap * k, "packing size")
        require(all(hit(s, edges) <= cap or values[s] <= b for s in words), "guard")
    else:
        require(
            points == [(Q(i, 8), Q(1, 4), Q(6 - i, 8)) for i in range(5)], "affine line"
        )
        require(k == 4 and b == Q(1, 11), "line optimum")
    # Independent exhaustive confirmation on these small positive-margin examples.
    for n in range(1, k + 1):
        for subset in combinations(feasible, n):
            if covers(subset, m):
                require(n == k and min(values[s] for s in subset) <= b, "better cover")


def reject(why, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        if str(exc) == why:
            return
        raise
    raise ValueError(f"accepted mutation: {why}")


def negatives(problem, cert, edges, cap):
    def probe(why, edit):
        changed = deepcopy(cert)
        edit(changed)
        reject(why, check_menu, problem, changed, edges, cap)

    m, d = len(cert["points"]), len(cert["points"][0])
    first = cert["menu"][0]

    def change_cut(field, value):
        return lambda c: c["cuts"][first].update({field: value})

    probe("posterior table", lambda c: c["points"].reverse())
    probe("word inventory", lambda c: c["cuts"].pop(first))
    probe("dual simplex", change_cut("dual", ["0"] * m))
    probe("dual value", change_cut("dual", ["1"] + ["0"] * (m - 1)))
    probe("primal box", change_cut("difference", ["2"] * d))
    probe("signed primal margin", change_cut("difference", ["0"] * d))
    probe("rational type", lambda c: c.update(margin=1.0))
    probe("strict menu", lambda c: c["menu"].append(first))
    probe("missed pair", lambda c: c["menu"].pop())
    probe("menu margin", lambda c: c.update(margin="0"))
    reject("packing size", check_menu, problem, cert, [], cap)
    reject("weighted edges", check_menu, problem, cert, [(0, 0)], cap)
    better = next(
        s
        for s, cut in cert["cuts"].items()
        if exact(cut["margin"]) > exact(cert["margin"])
    )
    pair = (0, better.index("-"))
    reject("guard", check_menu, problem, cert, [pair] * len(edges), cap)


def bind(lean, expected):
    require(lean.count(START) == 1 and lean.count(END) == 1, "markers")
    require(lean.partition(START)[2].partition(END)[0] == expected, "stale proof")


def unique(items):
    require(len(dict(items)) == len(items), "duplicate JSON key")
    return dict(items)


def load(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def main(design=DESIGN):
    # The solver produces candidate data. No solver checks are used here.
    solve = run_path(str(design / "menu.py"))["solve"]
    blocks = []
    for name, (prefix, edges, cap) in PLANS.items():
        problem = load(design / "examples" / f"{name}.json")
        cert = solve(deepcopy(problem))
        check_menu(problem, cert, edges, cap)
        if name == "near-line":
            require(
                cert == load(design / "near-line-certificate.json"), "retained instance"
            )
        if edges is not None:
            negatives(problem, cert, edges, cap)
            blocks.append(generate(cert, prefix, edges, cap))
        if name in ("line", "near-line"):
            blocks.append(generate_ordered(cert, prefix, name == "line"))
        print(
            f"{name}: {len(cert['cuts'])} cuts, {len(cert['menu'])} tests, margin {cert['margin']}"
        )
    lean = (BASE / "DecisionCertificates.lean").read_bytes().decode("utf-8")
    expected = "\n\n" + "\n\n".join(blocks) + "\n\n"
    bind(lean, expected)
    reject("stale proof", bind, lean.replace(START, START + " "), expected)
    print(
        "Verified exact arithmetic, coverage, packing, negative probes and Lean source binding."
    )


if __name__ == "__main__":
    main()
