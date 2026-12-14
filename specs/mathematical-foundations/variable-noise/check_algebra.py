"""Optional partial checks of the width inequalities with jsCoq and Z3."""

import json
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(*args):
    with tempfile.TemporaryDirectory(prefix="parity-algebra-") as tmp:
        result = subprocess.run(
            list(args),
            text=True,
            check=True,
            cwd=tmp,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=180,
        )
    return result.stdout


def main():
    coq = HERE / "NoiseWidth.v"
    names = re.findall(r"^Print Assumptions (\w+)\.", coq.read_text(), re.MULTILINE)
    if names != ["narrow", "balance", "fifth_order"]:
        raise ValueError("missing algebra statements")
    log = run("jscoq", "run", "-l", str(coq))
    if "[Error]" in log or log.count("[Notice] Closed under the global context") != len(
        names
    ):
        raise ValueError(log[-1500:])
    results = run("z3", str(HERE / "NoiseWidth.smt2")).splitlines()
    if results != ["unsat"] * 5 + ["sat"] * 3:
        raise ValueError(results)
    coordinates = run("z3", str(HERE / "Coordinate.smt2")).splitlines()
    if coordinates != ["unsat"] * 6 + ["sat", "unsat", "sat", "unsat"]:
        raise ValueError(coordinates)
    print(
        json.dumps(
            {
                "scope": "Polynomial comparisons only",
                "coq": names,
                "jscoq": run("jscoq", "--version").strip(),
                "warnings": sorted({s for s in log.splitlines() if "[Warning]" in s}),
                "z3": run("z3", "--version").strip(),
                "answers": results,
                "coordinate_answers": coordinates,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
