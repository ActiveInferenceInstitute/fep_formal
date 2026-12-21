"""Orchestrate the selected proof and arithmetic suites."""

from compiler import numerical, replay
from evidence import load, pending, seal, snapshot, validate


def run(src, opts):
    if opts.verify_receipt:
        data, binding = snapshot(src, opts.groups, opts.mode)
        validate(load(opts.verify_receipt), src.parents[1], data, binding)
        print(
            f"Receipt matches current sources and selected scope: {opts.verify_receipt}"
        )
        return

    with pending(opts.receipt) as commit:
        data, binding = snapshot(src, opts.groups, opts.mode)
        results = {}
        if opts.mode in ("numerical", "all"):
            results["numerical"] = numerical(src, data)
            print(f"Passed {len(data['numerical'])} numerical programs.", flush=True)
        if opts.mode in ("lean", "all"):
            results["lean"] = replay(src, data)
        if snapshot(src, opts.groups, opts.mode)[1] != binding:
            raise ValueError("Source inputs changed during replay")
        doc = seal(binding, results)
        validate(doc, src.parents[1], data, binding)
        commit(doc)
    if "lean" in results:
        print(f"Checked the axiom reports of {len(data['theorems'])} theorems.")
