"""Kernel-check an exact JSON channel-deficiency certificate in the pinned Lean workspace."""

from __future__ import annotations

import argparse
import hashlib
import subprocess
import sys
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

import check_mathlib_bridge as bridge

from fep_formal.methods import ChannelDeficiencyCertificate
from fep_formal.output.fsutil import atomic_write_text
from fep_formal.verification.formalism_audit import parse_axiom_output

KERNEL_MODULE = "MathlibDeficiencyCertificate"
ATTAINED = "FEP.SerializedDeficiency.attained"
DECLARATION = "FEP.SerializedDeficiency.verified"


def proof_source(certificate: ChannelDeficiencyCertificate, document: bytes) -> str:
    """Only validated integer literals from the certificate enter the fixed source."""

    def matrix(rows: tuple[tuple[int, ...], ...]) -> str:
        return (
            "!["
            + ", ".join("![" + ", ".join(map(str, row)) + "]" for row in rows)
            + "]"
        )

    def channel(name: str, rows: tuple[tuple[int, ...], ...]) -> str:
        return (
            f"def {name} : TicketRows {len(rows)} {len(rows[0])} :=\n"
            f"  ⟨{matrix(rows)}, {sum(rows[0])}, by decide, by decide⟩\n"
        )

    byte_literals = ", ".join(str(b) for b in document)
    source = certificate.source
    target = certificate.target
    distance = certificate.distance
    return "\n".join(
        [
            f"import {KERNEL_MODULE}\n",
            "open FEP.DeficiencyCertificate",
            "open scoped BigOperators\n",
            "namespace FEP.SerializedDeficiency\n",
            channel("source", source),
            channel("target", target),
            channel("post", certificate.postprocessor),
            f"def reward : Fin {len(source)} → Fin {len(target[0])} → ℕ := {matrix(certificate.payoffs)}\n",
            f"def distance : ℚ := {distance.numerator} / {distance.denominator}\n",
            f"def document : ByteArray := ⟨#[{byte_literals}]⟩\n",
            "#guard matchesDocument document source target post reward distance\n",
            "private theorem checked : check source target post reward distance = true := by decide +kernel\n",
            "theorem attained : worstRowError source target post.kernel = (distance : ℝ) :=",
            "  checked_post_attains source target post reward distance checked\n",
            "theorem verified : IsLeast (errorSet source target) (distance : ℝ) :=",
            "  optimal_of_certificate source target post reward distance checked\n",
            "end FEP.SerializedDeficiency\n",
            f"#print axioms {ATTAINED}",
            f"#print axioms {DECLARATION}\n",
        ]
    )


def kernel_modules() -> tuple[str, ...]:
    """Read the backend's slice-local import closure from the committed Lean sources."""
    modules: list[str] = []

    def visit(name: str) -> None:
        for dep in bridge.imports((bridge.SLICE / f"{name}.lean").read_bytes()):
            if dep not in modules and (bridge.SLICE / f"{dep}.lean").is_file():
                visit(dep)
        modules.append(name)

    visit(KERNEL_MODULE)
    return tuple(modules)


@contextmanager
def replay_compiler() -> Iterator[Callable[[ChannelDeficiencyCertificate, bytes], str]]:
    """Build the shared verifier once and kernel-check each supplied certificate."""
    modules = kernel_modules()
    with (
        bridge.pinned_compiler(modules) as compile_source,
        TemporaryDirectory() as temp,
    ):
        for name in modules:
            evidence = compile_source(bridge.SLICE / f"{name}.lean")
            if name in bridge.BRIDGES:
                bridge.audit(name, evidence)

        def replay(certificate: ChannelDeficiencyCertificate, document: bytes) -> str:
            path = Path(temp) / "SerializedDeficiency.lean"
            source = proof_source(certificate, document)
            path.write_text(source, encoding="utf-8")
            evidence = compile_source(path)
            records, errors = parse_axiom_output(
                evidence, expected=(ATTAINED, DECLARATION)
            )
            if errors or any(
                set(axioms) - {"propext", "Classical.choice", "Quot.sound"}
                for axioms in records.values()
            ):
                raise ValueError(
                    f"Unexpected serialized certificate axiom audit: {evidence}"
                )
            return source

        yield replay


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "certificate", type=Path, help="path to the standalone v1 certificate"
    )
    parser.add_argument(
        "--emit-lean", type=Path, help="write the checked Lean source after success"
    )
    args = parser.parse_args()
    if (
        args.emit_lean is not None
        and args.emit_lean.resolve() == args.certificate.resolve()
    ):
        parser.error("--emit-lean must differ from the input certificate")
    document = args.certificate.read_bytes()
    certificate = ChannelDeficiencyCertificate.from_json(document)
    with replay_compiler() as replay:
        source = replay(certificate, document)
    if args.emit_lean is not None:
        atomic_write_text(args.emit_lean, source)
    print(
        f"Kernel checked {DECLARATION}: minimum worst-input TV = {certificate.distance}"
    )
    print(f"Certificate SHA-256 {hashlib.sha256(document).hexdigest()}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"Deficiency replay failed: {error}")
