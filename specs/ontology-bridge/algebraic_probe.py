"""Emit exact minima for the partition and asymmetric experiments.

Run with python -m specs.ontology-bridge.algebraic_probe. The Lean proofs
use only the future inputs and a free additive past. Recognition and the
imported trial law play no role in independent minimization.
"""

from __future__ import annotations

from pathlib import Path

from fep_formal.methods.probes import _exact_require as require
from fep_formal.methods.probes import _resolution_inputs as reconstruct

from .lean_probe import _kernel, _law
from .replay import reviewed_exchange

_THEOREMS = (
    "marginal_profile",
    "row_optimum",
    "Roots.partition_root",
    "Roots.fine_root",
    "Roots.cell_root",
    "partition_posterior.Algebra.fine_optimum",
    "partition_posterior.Algebra.cell_forecast",
    "partition_posterior.Algebra.pooled_sensor",
    "partition_posterior.Algebra.coarse_optimum",
    "partition_posterior.Algebra.minimum_gap",
    "overlap_asymmetric.FineRoot.optimum",
    "overlap_asymmetric.CellRoot.optimum",
    "overlap_asymmetric.minimum_gap",
    "partition_posterior.Algebra.certified",
    "overlap_asymmetric.certified",
    "partition_posterior.Algebra.penalty_band",
    "overlap_asymmetric.penalty_band",
)


def _future(case):
    m = reconstruct(case)
    return m.prediction, m.sensor, m.preference, m.grouping, m.expansion


def _tables(examples):
    partition = _future(examples["partition-posterior"])
    for key in ("partition-mismatch", "partition-predictive"):
        require(
            _future(examples[key]) == partition,
            f"{key} has a different optimization problem",
        )
    parts = ["noncomputable section\nnamespace OntologyReplay"]
    for namespace, (r, a, c, group, reverse) in (
        ("partition_posterior", partition),
        ("overlap_asymmetric", _future(examples["overlap-asymmetric"])),
    ):
        parts.extend(
            (
                f"namespace {namespace}",
                _law("prediction", r),
                _law("preferences", c),
                _kernel("sensor", a),
                _kernel("cells", group),
                _kernel("expansion", reverse),
                f"end {namespace}",
            )
        )
    parts.append("end OntologyReplay\nend")
    return "\n".join(parts)


def _source(examples) -> str:
    folder = Path(__file__).parent

    def fragment(name):
        return (folder / name).read_text(encoding="utf-8")

    parts = (
        fragment("Minimum.lean"),
        fragment("AlgebraicRoots.lean.in"),
        _tables(examples),
        fragment("PartitionOptimum.lean.in"),
        fragment("AsymmetricFine.lean.in"),
        fragment("AsymmetricCells.lean.in"),
        fragment("AlgebraicMinima.lean.in"),
    )
    return "\n".join(parts) + "\n"


def render() -> tuple[str, tuple[str, ...]]:
    _, _, exchange = reviewed_exchange()
    names = tuple("OntologyReplay." + n for n in _THEOREMS)
    return _source(exchange["examples"]), names


if __name__ == "__main__":
    print(render()[0], end="")
