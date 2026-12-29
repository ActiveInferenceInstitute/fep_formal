"""Check the state-resolution theorems through an independent Lean import."""

from importlib import import_module
from pathlib import Path

import pytest

from fep_formal.verification.formalism_audit import parse_axiom_output
from tests._support.lake import lake_executable
from tests._support.lean_runner import run_lean_compile_probe
from tests._support.resolution_review import RESOLUTION_OWNERS

ROOT = Path(__file__).resolve().parents[1]


@pytest.mark.serial_lean
def test_resolution_controls_and_trusted_axioms(tmp_path: Path) -> None:
    source = (ROOT / "specs/ontology-bridge/Controls.lean").read_text(encoding="utf-8")
    expected = tuple(RESOLUTION_OWNERS)
    _compile(tmp_path, source, expected)


@pytest.mark.serial_lean
def test_exchange_inputs_and_all_absolute_scores_in_lean(tmp_path: Path) -> None:
    probe = import_module("specs.ontology-bridge.lean_probe")
    source, names = probe.render()
    expected = tuple(
        f"OntologyReplay.{case.replace('-', '_')}.{suffix}"
        for case in sorted(probe.CASES)
        for suffix in (
            "inputLaws",
            "fineVFE",
            "fineEFE",
            "fineGFE",
            "coarseVFE",
            "coarseEFE",
            "coarseGFE",
            "fineBound",
            "coarseBound",
        )
    )
    expected += tuple(
        f"OntologyReplay.PartitionChoice.{suffix}"
        for suffix in (
            "sharedInputs",
            "fineMass",
            "fineOptimum",
            "fineJointBound",
            "coarseMass",
            "coarseOptimum",
            "coarseJointBound",
            "priorThresholds",
        )
    )
    assert len(expected) == 80 and names == expected
    _compile(tmp_path, source, expected)


@pytest.mark.serial_lean
def test_lean_rejects_suboptimal_forecast_as_exact_optimizer(tmp_path: Path) -> None:
    probe = import_module("specs.ontology-bridge.lean_probe")
    source, _ = probe.render(selected=["revealing-optimum"])
    # The fair prediction is a valid supported law. Replacing the proposed
    # optimum only in its definition must invalidate the product bound.
    prefix, body = source.split("def fineApprox :", 1)
    assert body.startswith(" FiniteLaw (Fin 2) where\n  mass := ![(1 / 3), (2 / 3)]")
    body = body.replace("![(1 / 3), (2 / 3)]", "![(1 / 2), (1 / 2)]", 1)
    bad = prefix + "def fineApprox :" + body
    result = _run_probe(tmp_path, bad)
    output = result.stdout + result.stderr
    assert result.returncode != 0 and "unsolved goals" in output, output
    first = bad[: bad.index("theorem fineBound")].count("\n") + 1
    last = bad[: bad.index("theorem coarseBound")].count("\n")
    assert any(
        f"ResolutionConsumer.lean:{n}:" in output for n in range(first, last + 1)
    ), output


def _run_probe(tmp_path: Path, source: str):
    consumer = tmp_path / "ResolutionConsumer.lean"
    consumer.write_text(source, encoding="utf-8")
    return run_lean_compile_probe(
        consumer,
        cwd=ROOT / "lean",
        import_root=tmp_path,
        timeout_s=600,
        executable=lake_executable(
            missing="raise", context="state resolution controls"
        ),
    )


def _compile(tmp_path: Path, source: str, expected: tuple[str, ...]) -> None:
    source += "".join(f"\n#print axioms {name}\n" for name in expected)
    result = _run_probe(tmp_path, source)
    output = result.stdout + result.stderr
    assert result.returncode == 0 and "warning:" not in output.lower(), output
    reports, errors = parse_axiom_output(output, expected=expected)
    assert not errors and set(reports) == set(expected), (errors, output)
    for name, axioms in reports.items():
        assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, (
            name,
            axioms,
        )
