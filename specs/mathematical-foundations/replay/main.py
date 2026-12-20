"""Command-line entry point for the decision, feedback and observation supplement."""

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from inventory import ROOTS, inventory


def arguments(argv):
    parser = argparse.ArgumentParser(
        description="Replay the decision supplement. Default: all Lean groups and their axiom reports.",
        allow_abbrev=False,
    )
    parser.add_argument(
        "--group", choices=ROOTS, action="append", help="repeat to select a union"
    )
    parser.add_argument(
        "--list",
        action="store_true",
        help="list entry points and imports without running them",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="emit static inventory including theorem names and lines",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--numerical",
        action="store_true",
        help="run the arithmetic and solver checks only",
    )
    mode.add_argument(
        "--all", action="store_true", help="run both Lean and arithmetic checks"
    )
    output = parser.add_mutually_exclusive_group()
    output.add_argument(
        "--receipt", type=Path, metavar="FILE", help="write a source-bound JSON result"
    )
    output.add_argument(
        "--verify-receipt",
        type=Path,
        metavar="FILE",
        help="validate a result against this scope and checkout",
    )
    opts = parser.parse_args(argv)
    if (opts.list or opts.json) and (
        opts.receipt or opts.verify_receipt or opts.all or opts.numerical
    ):
        parser.error("inventory commands do not run checks or accept receipts")
    opts.groups = [g for g in ROOTS if not opts.group or g in opts.group]
    opts.mode = "numerical" if opts.numerical else "all" if opts.all else "lean"
    return opts


def listing(data):
    print("Static inventory only. No compilation or arithmetic checks performed.")
    for group in data["groups"]:
        print(f"\n{group}  (--group {group})")
        for row in data["modules"]:
            if group in row["groups"]:
                imports = ", ".join(row["imports"])
                print(f"  {row['file']}  ←  {imports}")
        for row in data["numerical"]:
            if group in row["groups"]:
                print(f"  {row['file']}")
    print(
        f"\n{len(data['modules'])} Lean files, {len(data['theorems'])} audited declarations, "
        f"{len(data['numerical'])} numerical programs (union)."
    )


def main(argv=None):
    opts = arguments(argv)
    try:
        if opts.json or opts.list:
            data = inventory(HERE.parent, opts.groups)
            if opts.json:
                print(json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2))
            else:
                listing(data)
        else:
            from runner import run

            run(HERE.parent, opts)
    except (OSError, ValueError, RuntimeError) as exc:
        print(f"Replay failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
