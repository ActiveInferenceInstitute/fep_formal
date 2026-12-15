"""Replay the real-arithmetic proof and inspect all public types and dependencies."""

import argparse
import json
import re
import shutil
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIBRARY = "7c0386f9da5880977f02eb6d89ebf7540360631fc147b230c32948a7987de5bb"
PERMITTED = {
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}
PUBLIC = {
    "support_tv",
    "example_joint",
    "translate_span",
    "weak_duality",
    "grid_attainment",
    "boundary",
    "hidden_window",
    "separate_failure",
    "cost_difference",
    "selector_efe",
    "possible",
    "finite_minimax",
    "uniform",
    "tv_minimax",
}
HELPERS = {
    "adjacent_sign",
    "dot_upper",
    "finite_min",
    "total_diff",
    "balance",
    "left_neighbor",
    "right_neighbor",
    "equalizer",
    "dot_shift",
    "box_span",
    "common_endpoint",
    "convex",
    "example_bound",
    "common_support",
    "negative_part",
    "positive_part",
    "shared_score",
    "hidden_dot",
    "from_left",
    "strict_all",
    "coeff_norm",
    "from_right",
    "common_corner",
    "weighted_dot",
    "dot_sub",
    "sharp_lower",
    "coeff_mass",
}


# Each extension loads the original selector proof independently.
EXTENSIONS = {
    "Frontier": (
        17,
        frozenset(
            [
                "tv_nonneg",
                "divide_margin",
                "first_contact",
                "active_exists",
                "variation_bound",
                "final_choice",
                "cutoff",
                "tv_zero",
                "sensor_budget",
                "midpoint_bound",
            ]
        ),
    ),
    "Sensor": (32, frozenset({"log_parts", "span_shape", "strict_sign"})),
}


CONTROLS = {
    None: [
        ("cost_orientation", "selected p - action0 p.", "action0 p - selected p."),
        (
            "no_crossings",
            "0 :: 1 :: map crossing xs.",
            "0 :: 1 :: map (fun _ => 0) xs.",
        ),
        (
            "untied_perturbation",
            "Rmin (b + dot slope0 xs ds) (c + dot slope1 xs ds).",
            "Rmin (b + dot slope0 xs ds) (c + dot slope1 xs []).",
        ),
    ],
    "Frontier": [
        (
            "open_boundary",
            "(0 < rho <-> threshold xs b c t < L).",
            "(0 < rho <-> threshold xs b c t <= L).",
        ),
        ("slope_direction", "tv xs u <= tv xs t.", "tv xs t <= tv xs u."),
        (
            "ignore_flat_tie",
            "tv xs t = 0 /\\ mix t b c <= 0.",
            "tv xs t = 0 /\\ mix t b c < 0.",
        ),
    ],
    "Sensor": [
        (
            "entropy_omission",
            "js_gap + (if clear then h2/2 else -h2/2).",
            "0 + (if clear then h2/2 else -h2/2).",
        ),
        ("reverse_increment", "[0; Rmin L (4*h2)].", "[Rmin L (4*h2); 0]."),
        (
            "accept_contact",
            "strict_win true L Z <-> 3 * ln (4/3) < L.",
            "strict_win true L Z <-> 3 * ln (4/3) <= L.",
        ),
    ],
}


def engine():
    exe = shutil.which("jscoq")
    if not exe:
        raise RuntimeError("Replay needs jscoq 0.17.1 on PATH.")
    version = subprocess.check_output([exe, "--version"], text=True).strip()
    package = next(
        p / "coq-pkgs/coq-reals.coq-pkg"
        for p in Path(exe).resolve().parents
        if (p / "coq-pkgs/coq-reals.coq-pkg").is_file()
    )
    if version != "0.17.1" or sha256(package.read_bytes()).hexdigest() != LIBRARY:
        raise RuntimeError("Incorrect jsCoq engine or real library.")
    return exe, version, package


def execute(exe, package, source):
    with tempfile.TemporaryDirectory(prefix="selector-") as d:
        path = Path(d) / "Selector.v"
        path.write_text(source, encoding="utf-8")
        return subprocess.run(
            [exe, "run", "--load", package, "-l", path],
            cwd=d,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
            timeout=900,
        )


def dependencies(report, names):
    groups = re.findall(r"\[Notice\] Axioms:\s*(.*?)\n----+", report, re.DOTALL)
    deps = {}
    for name, group in zip(names, groups, strict=True):
        axioms = set(re.findall(r"^\s*([\w.']+)\s+:", group, re.MULTILINE))
        # Importing Classical_Prop shortens this name in the printed report.
        if "classic" in axioms:
            if not re.search(
                r"^classic\s+: forall P : Prop, P \\/ ~ P$", group, re.MULTILINE
            ):
                raise ValueError("Unexpected classical principle")
            axioms.remove("classic")
            axioms.add("Classical_Prop.classic")
        if not axioms or axioms - PERMITTED:
            raise ValueError((name, group))
        deps[name] = sorted(axioms)
    return deps


def signatures(report, extension):
    declared = json.loads((HERE / "signatures.json").read_text())
    public = PUBLIC.copy()
    if extension:
        extra = json.loads((HERE / f"{extension}.json").read_bytes())
        if public.intersection(extra) or len(extra) != EXTENSIONS[extension][0]:
            raise ValueError("Missing or overlapping extension signatures")
        public.update(extra)
        declared.update(extra)
    pairs = re.findall(r"\[Notice\] (\w+)\s+:\s*(.*?)\n----+", report, re.DOTALL)
    checked = {name: " ".join(t.split()) for name, t in pairs if name in public}
    if len(pairs) != len(public) or set(checked) != public or declared != checked:
        raise ValueError(("Public signatures changed", tuple(checked)))
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative", action="store_true")
    parser.add_argument(
        "--separate",
        action="store_true",
        help="traverse each dependency graph separately",
    )
    parser.add_argument(
        "--extension",
        choices=tuple(EXTENSIONS),
        help="load one development after Selector.v",
    )
    args = parser.parse_args()
    exe, version, package = engine()
    source = (HERE / "Selector.v").read_text(encoding="utf-8")
    required = PUBLIC | HELPERS
    if args.extension:
        ext = args.extension
        source += "\n" + (HERE / f"{ext}.v").read_text(encoding="utf-8")
        public = set(json.loads((HERE / f"{ext}.json").read_bytes()))
        required = required | public | EXTENSIONS[ext][1]
    names = re.findall(r"^(?:Theorem|Lemma) (\w+)", source, re.MULTILINE)
    if (
        set(names) != required
        or len(names) != len(set(names))
        or len(names) != source.count("Qed.")
    ):
        raise ValueError("Unexpected theorem inventory")
    if re.search(
        r"\b(?:admit|Admitted|Axiom|Abort|Conjecture|Parameter|Hypothesis)\b", source
    ):
        raise ValueError("Unexpected postulate or unfinished proof")
    if args.separate:
        queries = "".join(f"Print Assumptions {name}.\n" for name in names)
        keys = names
    else:
        # Traverse the union of dependencies once. Each proof appears as
        # a named argument to an opaque wrapper. Recheck the printed body.
        entries = "; ".join("hold _ " + name for name in names)
        queries = (
            "Lemma hold (p : Prop) (proof : p) : True. Proof. exact I. Qed.\n"
            "Definition audited_proofs : list True := [" + entries + "].\n"
            "Print audited_proofs.\nPrint Assumptions audited_proofs.\n"
        )
        keys = ["audited_proofs"]

    run = execute(exe, package, source + queries)
    if run.returncode or any(
        tag in run.stdout for tag in ("[Error]", "[Exception]", "[Anomaly]", "Aborted.")
    ):
        raise ValueError(run.stdout[-1300:])
    if not args.separate:
        body = re.search(
            r"\[Notice\] audited_proofs =\s*(.*?)\n----+", run.stdout, re.DOTALL
        )
        if not body or any(not re.search(r"\b" + n + r"\b", body[1]) for n in names):
            raise ValueError("Printed proof inventory differs from the audit input")
    result = {
        "audited": names,
        "extension": args.extension,
        "jscoq": version,
        "library_sha256": LIBRARY,
        "source_sha256": sha256(source.encode()).hexdigest(),
        "dependencies": dependencies(run.stdout, keys),
        "signatures": signatures(run.stdout, args.extension),
        "warnings": sorted(
            set(re.findall(r"^\[Warning\].*$", run.stdout, re.MULTILINE))
        ),
    }
    if args.negative:
        mutants = {}
        for label, before, after in CONTROLS[args.extension]:
            if source.count(before) != 1:
                raise ValueError(label)
            changed = source.replace(before, after)
            run = execute(exe, package, changed)
            reasons = re.findall(r"\[Error\] (.*?)\n----+", run.stdout, re.DOTALL)
            if (
                not run.returncode
                or not reasons
                or (args.extension and reasons[0] != "No applicable tactic.")
                or any(
                    word in run.stdout
                    for word in ("Anomaly", "Syntax error", "DYNLINK FAILED")
                )
            ):
                raise ValueError((label, run.stdout[-800:]))
            mutants[label] = {
                "exit": run.returncode,
                "reason": reasons[0],
                "mutant_sha256": sha256(changed.encode()).hexdigest(),
            }
        result["negative_controls"] = mutants
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
