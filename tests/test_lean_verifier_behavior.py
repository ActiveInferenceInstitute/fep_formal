"""No-toolchain behavioral tests for Lean verification result handling."""

from __future__ import annotations

import argparse
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from fep_formal.lean_source import lean_code_without_comments, lean_syntax_mask
from fep_formal.verification import lean_verifier as verifier_module
from fep_formal.verification.lean_verifier import LeanVerifier, VerifyResult


@pytest.mark.parametrize(
    ("output", "timed_out", "expected", "returncode"),
    (
        ("", True, "timeout", 0),
        ("process timed out", False, "timeout", 0),
        ("unsolved goals", False, "tactic_failure", 0),
        ("application type mismatch", False, "arity_mismatch", 0),
        ("could not resolve import Mathlib", False, "missing_import", 0),
        ("unknownIdentifier `oldName`", False, "renamed_identifier", 0),
        ("import Mathlib produced ERROR", False, "missing_import", 0),
        ("unexpected compiler crash", False, "other", 0),
        ("", False, "killed", -9),
        ("unsolved goals", False, "killed", -9),
    ),
)
def test_failure_classification_preserves_distinct_diagnostics(
    output: str,
    timed_out: bool,
    expected: str,
    returncode: int,
) -> None:
    assert (
        verifier_module.classify_failure_kind(
            output,
            timed_out=timed_out,
            returncode=returncode,
        )
        == expected
    )


def test_duration_summary_ignores_skips_and_reports_deterministic_percentiles() -> None:
    results = [
        VerifyResult("fep-001", True, False, duration_s=0.1),
        VerifyResult("fep-002", True, False, duration_s=0.2),
        VerifyResult("fep-003", True, False, duration_s=0.3),
        VerifyResult(
            "fep-004",
            False,
            False,
            duration_s=99.0,
            skip_reason="toolchain unavailable",
        ),
    ]

    assert LeanVerifier.summarize_batch_durations(results) == {
        "count": 3,
        "min_s": 0.1,
        "median_s": 0.2,
        "p95_s": 0.3,
    }
    assert LeanVerifier.summarize_batch_durations(results[3:]) == {
        "count": 0,
        "min_s": 0.0,
        "median_s": 0.0,
        "p95_s": 0.0,
    }


def _isolated_verifier(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    *,
    built_mathlib: bool = True,
) -> LeanVerifier:
    lean_dir = tmp_path / "lean"
    lean_dir.mkdir()
    (lean_dir / "lakefile.lean").write_text("", encoding="utf-8")
    monkeypatch.setattr(verifier_module, "_ensure_elan_home", lambda: None)
    monkeypatch.setattr(verifier_module, "_find_exe", lambda *_a, **_k: None)
    verifier = LeanVerifier(lean_dir=lean_dir, project_root=tmp_path)
    verifier._lake_exe = "/virtual/lake"
    verifier._lean_exe = None
    if built_mathlib:
        build_root = lean_dir / ".lake/packages/mathlib/.lake/build/lib/lean"
        for relative in (
            "Mathlib.olean",
            "Mathlib/Data/Real/Basic.olean",
            "Mathlib/Algebra/Order/Ring/Basic.olean",
            "Mathlib/MeasureTheory/Measure/MeasureSpace.olean",
        ):
            artifact = build_root / relative
            artifact.parent.mkdir(parents=True, exist_ok=True)
            artifact.write_bytes(b"synthetic presence fixture; never compiled")
    return verifier


def test_module_header_reaches_batch_compiler_unchanged(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    source = (
        "/- header /- nested -/ -/\nmodule\nimport Mathlib\n"
        "import FepSketches.active_inference\npublic import Lean\n"
        "meta import Lean.Elab.Tactic.Omega\n\n"
        'def note := "import Mathlib"\n'
        "theorem demo : True := trivial\n"
    )
    submitted: list[str] = []

    def compile_source(path: Path) -> subprocess.CompletedProcess[str]:
        submitted.append(path.read_text(encoding="utf-8"))
        return subprocess.CompletedProcess([], 0, "", "")

    monkeypatch.setattr(verifier, "_run_lake_lean", compile_source)
    verifier.verify_batch(
        [("module", source), ("bare", "namespace X\nimport Lean\nend X")]
    )
    assert submitted[0] == source
    assert "public import Mathlib" in submitted[1]
    assert "import Lean" not in submitted[1]


def test_sanitizer_respects_multiline_comments_and_strings() -> None:
    source = (
        "/- header\n/- nested -/\n-/\nimport Mathlib\nnamespace Demo\n"
        "/- comment\nimport Example\n-/\n"
        'def note := "text\nimport Example\n"\n'
        "import Late.Module /- retain this\ncomment -/\nend Demo\n"
    )
    assert verifier_module._sanitize_lean_block(source) == source.replace(
        "import Late.Module", ""
    )


def test_structural_mask_distinguishes_primes_from_character_literals() -> None:
    source = "def sorry'a' := '\"'\n#check sorry'a'\n"
    assert lean_syntax_mask(source) == "def sorry'a' :=    \n#check sorry'a'\n"


@pytest.mark.parametrize(
    ("prefix", "literal"),
    [
        ("", 'r#"quote "\nimport Foo\n"#'),
        ("", 'r##"quote "#\nimport Foo\n/- sorry -- λ\n"##'),
        ("", 'r"trailing backslash\\"'),
        ("s!", '"{r#"quote "\nimport Foo\n"#}"'),
    ],
)
def test_raw_string_bytes_survive_sanitizing_and_wrapping(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, prefix: str, literal: str
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    body = f"def note := {prefix}{literal}\n"
    source = f"import Lean\n{body}import Late\nexample : True := by sorry\n"
    sanitized = f"import Lean\n{body}\nexample : True := by sorry\n"
    masked = "".join("\n" if char == "\n" else " " for char in literal)
    assert lean_code_without_comments(body) == f"def note := {prefix}{masked}\n"
    assert lean_syntax_mask(body) == f"def note := {prefix}{masked}\n"
    assert verifier_module._sanitize_lean_block(body) == body
    assert verifier_module._sanitize_lean_block(source) == sanitized
    assert verifier._wrap_lean_code(body).endswith(body)
    explicit = f"module\nimport Lean\n{body}"
    assert verifier_module._sanitize_lean_block(explicit) == explicit
    assert verifier._wrap_lean_code(explicit) == explicit
    assert verifier._wrap_lean_code(sanitized) == (
        f"module\npublic import Lean\n\n@[expose] public section\n{body}\n"
        "example : True := by sorry\n"
    )
    assert verifier_module._count_sorry(sanitized) == 1


@pytest.mark.parametrize("reference", ["refs.1", "refs.2.1", ".missing"])
def test_diagnostic_reference_preserves_nested_raw_literal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, reference: str
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    body = (
        "open Lean\n"
        "def demo (refs : Syntax × (Syntax × Syntax)) : MetaM Unit :=\n"
        f'  throwErrorAt {reference} "value {{r#"\nimport Foo\nsorry\n"#}}"\n'
    )
    source = f"import Lean\n{body}"
    sanitized = verifier_module._sanitize_lean_block(source + "import Late\n")
    assert sanitized == source + "\n"
    assert verifier._wrap_lean_code(source) == (
        f"module\npublic import Lean\n\n@[expose] public section\n{body}"
    )
    assert verifier_module._count_sorry(source) == 0


@pytest.mark.parametrize(
    ("source", "count"),
    [
        ('def s := "/-"\ntheorem t : True := by sorry\n/- closing -/\n', 1),
        ('def s := "-- sorry"\nexample : True := by sorry\n', 1),
        ('def s := "\\" /- sorry"\nexample : True := by sorry\n', 1),
        ('/- outer /- inner -/ sorry -/\n#check "sorry"\n-- sorry\n', 0),
        ("def «sorry» := 1", 0),
        ("def sorry' : Nat := 1\n#check sorry'", 0),
        ("def sorry'' := 1\ndef sorry'a' := sorry''\n#check sorry'a'", 0),
        ("def val'sorry := 1\ndef sorry? := val'sorry\ndef sorry! := sorry?", 0),
        ("def x?sorry := 1\ndef x!sorry := x?sorry", 0),
        ("def sorry₁ := 1\ndef sorry℘ := sorry₁", 0),
        ("def Demo.sorry := 1\n#check Demo.sorry", 0),
        ("def name : Lean.Name := `sorry", 0),
        ("def sorry' := 1\ndef s := s!\"{sorry'} {(sorry : Nat)}\"", 1),
        ("example : Bool := !sorry", 1),
        ("example : True := by sorry\n#check «unterminated", 1),
        ("/- sorry -/\nexample : True := by sorry\nexample : True := by sorry", 2),
        ('def s : String := s!"{(sorry : Nat)}"', 1),
        ('def s := s!"sorry {(sorry : Nat)} /- {(sorry : Nat)} -- sorry"', 2),
        (r'def s := s!"\{sorry} \"sorry\" {1}"', 0),
        (r'def s := s!"\\{(sorry : Nat)}"', 1),
        ('def s := s!"{"sorry /- }"} {s!"sorry {(sorry : Nat)}"}"', 1),
        ('def s := s!"{"sorry"} {s!"sorry {1}"}"', 0),
        ('def s := s!"sorry {s!"{(sorry : Nat)} {(sorry : Nat)}"} sorry"', 2),
        ('def s := r#"sorry " -- /-"#\nexample : True := by sorry', 1),
        ('def s := r"\\"\nexample : True := by sorry', 1),
        ('def f (s : String) := s\ndef s := f "{sorry}"', 0),
        ('def s := s!"{(⟨(sorry : Nat), by sorry⟩ : Fin 2)}"', 2),
        (
            'def s := s!"{({ val := (sorry : Nat), isLt := by sorry } : Fin 2).val} sorry"',
            2,
        ),
        ('def s := s!"{/- } /- sorry -/ -/ (sorry : Nat) -- } sorry\n}"', 1),
        ("def «sorry» := 1\ndef s := s!\"{«sorry»} {'}'}\"", 0),
        ('def s := s! /- "sorry" -/ "sorry {(sorry : Nat)}"', 1),
        ('def s := "s!\\"{sorry}\\"" -- s!"{sorry}"\n/- s!"{sorry}" -/', 0),
        ('def s := f!"sorry {(sorry : Nat)}"\ndef m := m!"{(sorry : Nat)}"', 2),
        ('def s := s!"{r#"sorry " } /-"#} {(sorry : Nat)}"', 1),
        ('def s := s!"{"--"}"\nexample : True := by sorry', 1),
        ('throwError "value {(sorry : Nat)}"', 1),
        ('println! "value {(sorry : Nat)}"', 1),
        ('dbg_trace "value {(sorry : Nat)}"', 1),
        ('throwErrorAt ref "value {(sorry : Nat)}"', 1),
        ('throwErrorAt .missing "value {(sorry : Nat)}"', 1),
        ('logNamedWarningAt .missing foo.bar "{(sorry : Nat)}"', 1),
        ('throwErrorAt ref.raw /- nested /- " -/ -/ "{(sorry : Nat)}"', 1),
        ('throwErrorAt (getRef "{sorry}") "{(sorry : Nat)}"', 1),
        ('throwErrorAt (sorry : Syntax) "two {(sorry : Nat)}"', 2),
        ('throwErrorAt refs[i]!.declId "value {(sorry : Nat)}"', 1),
        ('throwErrorAt refs.12.raw "value {(sorry : Nat)}"', 1),
        ('throwErrorAt (refs.2).1 "value {(sorry : Nat)}"', 1),
        ('throwNamedErrorAt refs.1 lean.invalidField "{(sorry : Nat)}"', 1),
        ('logNamedErrorAt refs.2.1 lean.invalidField "{(sorry : Nat)}"', 1),
        ('logNamedWarningAt refs.1[i]!.2 foo.bar "{(sorry : Nat)}"', 1),
        ('trace[Meta.synthInstance] "value {(sorry : Nat)}"', 1),
        ('trace[/- inside -/ Demo.cat] -- trailing\n  "{(sorry : Nat)}"', 1),
        ('Macro.trace[Demo.cat] "value {(sorry : Nat)}"', 1),
        ('trace_goal[Demo.cat] "value {(sorry : Nat)}"', 1),
        ('throwNamedError lean.invalidField "value {(sorry : Nat)}"', 1),
        ('throwNamedErrorAt (← getRef) lean.invalidField "{(sorry : Nat)}"', 1),
        ('logNamedError lean.invalidField "value {(sorry : Nat)}"', 1),
        ('logNamedErrorAt ref lean.invalidField "value {(sorry : Nat)}"', 1),
        ('logNamedWarning foo.bar "value {(sorry : Nat)}"', 1),
        ('logNamedWarningAt ref foo.bar "value {(sorry : Nat)}"', 1),
        ('reportIssue! "value {(sorry : Nat)}"', 1),
        ('reportDbgIssue! "value {(sorry : Nat)}"', 1),
        ('reportEMatchIssue! "value {(sorry : Nat)}"', 1),
        ('v!"{(sorry : Nat)}"', 1),
        ('v! "{sorry}"', 0),
        ('throwErrorAt ref r#"{sorry}"#', 0),
        ('throwErrorAt ref (toMessageData "{sorry}")', 0),
        ('throwErrorAt ref render "{sorry}"', 0),
        ('throwErrorAt refs.1 (toMessageData "{sorry}")', 0),
        ('throwErrorAt refs.2.1 render "{sorry}"', 0),
        ('throwErrorAt refs.1 .render "{sorry}"', 0),
        ('throwErrorAt . missing "{sorry}"', 0),
        ('Demo.throwErrorAt .missing "{sorry}"', 0),
        ('throwErrorAt .missing render "{sorry}"', 0),
        ('throwNamedErrorAt refs.1 foo.2 "{sorry}"', 0),
        ('Demo.throwErrorAt refs.1 "{sorry}"', 0),
        ('throwErrorAt refs .1 "{sorry}"', 0),
        ('throwErrorAt refs. 1 "{sorry}"', 0),
        ('throwErrorAt refs.0 "{sorry}"', 0),
        ('throwErrorAt ref "literal" ++ "{sorry}"', 0),
        ('throwErrorAt ref "value {s!"literal {(sorry : Nat)}"}"', 1),
        ('trace[Demo.cat] (toMessageData "{sorry}")', 0),
        ('trace [Demo.cat] "{sorry}"', 0),
        ('mytrace[Demo.cat] "{sorry}"', 0),
        ('mytrace_goal[Demo.cat] "{sorry}"', 0),
        ('logWarning "{sorry}"', 0),
        ('Demo.s! "{sorry}"', 0),
        ('Demo.trace[Demo.cat] "{sorry}"', 0),
        ('Demo.throwErrorAt ref "{sorry}"', 0),
        ('mythrowErrorAt ref "{sorry}"', 0),
        ('throwErrorAt\' ref "{sorry}"', 0),
        ('throwErrorAt? ref "{sorry}"', 0),
        ('«throwErrorAt» ref "{sorry}"', 0),
        ('logNamedWarningAt₁ ref foo.bar "{sorry}"', 0),
        ('f ref "value {(sorry : Nat)}"', 0),
        ('def s := bar"escaped \\" /-"\nexample : True := by sorry', 1),
        ('def s := f!r"escaped \\" /-"\nexample : True := by sorry', 1),
    ],
)
def test_sorry_detection_and_result_count_use_the_same_lean_mask(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, source: str, count: int
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    monkeypatch.setattr(
        verifier, "_run_lake_lean", lambda _: subprocess.CompletedProcess([], 0, "", "")
    )
    result = verifier.verify_sketch("masked", source)
    assert result.compiles
    assert result.warnings == []
    assert result.sorry_occurrences == count
    assert result.has_sorry is (count > 0)
    assert verifier_module._has_sorry(source) is result.has_sorry
    assert verifier_module._count_sorry(source) == count


@pytest.mark.parametrize(
    "source",
    [
        "def sorry' : Nat := 1\nexample : sorry' = 1 := rfl",
        (
            "module\nimport Lean\nopen Lean\nset_option warn.sorry false\n\n"
            "def demo (ref : Syntax) : MetaM Unit :=\n"
            '  throwErrorAt ref (toMessageData "value {(sorry : Nat)}")\n'
        ),
        'def note := r#"quote "\nimport Foo\n{sorry}"#\n',
    ],
)
def test_catalogue_accepts_identifiers_and_literal_sorry(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, source: str
) -> None:
    from fep_formal.catalogue.topics import FEPTopicCatalogue

    topic = SimpleNamespace(id="fep-001", lean_sketch=source)
    monkeypatch.setattr(
        FEPTopicCatalogue,
        "from_yaml",
        staticmethod(lambda _: SimpleNamespace(topics=[topic])),
    )
    verifier = _isolated_verifier(tmp_path, monkeypatch)

    def compile_source(path: Path) -> subprocess.CompletedProcess[str]:
        assert source in path.read_text(encoding="utf-8")
        return subprocess.CompletedProcess([], 0, "", "")

    monkeypatch.setattr(verifier, "_run_lake_lean", compile_source)
    monkeypatch.setattr(verifier_module, "LeanVerifier", lambda **kwargs: verifier)
    outcome = verifier_module.verify_catalogue(tmp_path, None, None)
    assert outcome.exit_code == 0
    assert outcome.payload["complete"] is True
    assert outcome.payload["verified_topics"] == 1
    assert outcome.payload["sorry_count"] == 0
    assert outcome.payload["warning_count"] == 0
    assert outcome.payload["results"][0]["has_sorry"] is False
    assert outcome.payload["results"][0]["sorry_occurrences"] == 0


@pytest.mark.parametrize("fail_on_warnings", [True, False])
@pytest.mark.parametrize(
    ("source", "occurrences", "compiler_warning"),
    [
        (
            (
                "module\nimport Lean\nopen Lean\nset_option warn.sorry false\n\n"
                "def demo (ref : Syntax) : MetaM Unit :=\n"
                '  throwErrorAt ref "value {(sorry : Nat)}"\n'
            ),
            1,
            False,
        ),
        (
            (
                "module\nimport Lean\nopen Lean\nset_option warn.sorry false\n\n"
                "def demo : MetaM Unit :=\n"
                '  throwErrorAt .missing "value {(sorry : Nat)} {r#"\nimport Foo\n"#}"\n'
            ),
            1,
            False,
        ),
        (
            (
                "module\nimport Lean\nopen Lean\nset_option warn.sorry false\n\n"
                "def demo (refs : Syntax × Syntax) : MetaM Unit :=\n"
                '  throwErrorAt refs.1 "value {(sorry : Nat)} {r#"\nimport Foo\n"#}"\n'
            ),
            1,
            False,
        ),
        (
            (
                "module\nimport Lean\nopen Lean\nset_option warn.sorry false\n\n"
                "def demo (refs : Syntax × (Syntax × Syntax)) : MetaM Unit :=\n"
                '  throwErrorAt refs.2.1 "value {(sorry : Nat)}"\n'
            ),
            1,
            False,
        ),
        (
            (
                "module\nimport Lean\nopen Lean\nset_option warn.sorry false\n\n"
                "def demo : MetaM Unit := do\n"
                '  trace[Meta.synthInstance] "{(sorry : Nat)} and {(sorry : Nat)}"\n'
                "  pure ()\n"
            ),
            2,
            False,
        ),
        ('def s : String := s!"sorry {(sorry : Nat)} {(sorry : Nat)}"', 2, True),
        ("example : True := by admit", 0, True),
    ],
)
def test_catalogue_rejects_interpolated_sorry_or_compiler_admission(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    source: str,
    occurrences: int,
    compiler_warning: bool,
    fail_on_warnings: bool,
) -> None:
    from fep_formal.catalogue.topics import FEPTopicCatalogue

    topic = SimpleNamespace(id="fep-001", lean_sketch=source)
    monkeypatch.setattr(
        FEPTopicCatalogue,
        "from_yaml",
        staticmethod(lambda _: SimpleNamespace(topics=[topic])),
    )
    verifier = _isolated_verifier(tmp_path, monkeypatch)

    def compile_source(path: Path) -> subprocess.CompletedProcess[str]:
        assert source in path.read_text(encoding="utf-8")
        warning = "test.lean:1:4: warning: declaration uses `sorry`\n"
        return subprocess.CompletedProcess(
            [], 0, warning if compiler_warning else "", ""
        )

    monkeypatch.setattr(verifier, "_run_lake_lean", compile_source)
    monkeypatch.setattr(verifier_module, "LeanVerifier", lambda **kwargs: verifier)
    outcome = verifier_module.verify_catalogue(
        tmp_path, None, None, fail_on_warnings=fail_on_warnings
    )
    assert outcome.exit_code == 1
    assert outcome.payload["status"] == "error"
    assert outcome.payload["complete"] is False
    assert outcome.payload["verified_topics"] == 0
    assert outcome.payload["compiled_without_sorry_topics"] == 0
    assert outcome.payload["warning_count"] == int(compiler_warning)
    assert outcome.payload["sorry_count"] == 1
    row = outcome.payload["results"][0]
    assert row["compiles"] is True
    assert bool(row["warnings"]) is compiler_warning
    assert row["has_sorry"] is True
    assert row["status"] == "compiles_with_sorry"
    assert row["sorry_occurrences"] == occurrences


@pytest.mark.parametrize(
    ("has_sorry", "allow_warnings", "complete"),
    [
        (False, False, False),
        (False, True, True),
        (True, False, False),
        (True, True, False),
    ],
)
def test_catalogue_requires_warning_free_results_unless_explicitly_relaxed(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    has_sorry: bool,
    allow_warnings: bool,
    complete: bool,
) -> None:
    from fep_formal.catalogue.topics import FEPTopicCatalogue

    topic = SimpleNamespace(id="fep-001", lean_sketch="fixture")
    monkeypatch.setattr(
        FEPTopicCatalogue,
        "from_yaml",
        staticmethod(lambda _: SimpleNamespace(topics=[topic])),
    )
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    result = VerifyResult(topic.id, True, has_sorry, warnings=["fixture warning"])
    monkeypatch.setattr(verifier, "verify_batch", lambda _: [result])
    monkeypatch.setattr(verifier_module, "LeanVerifier", lambda **kwargs: verifier)
    parser = argparse.ArgumentParser()
    verifier_module.add_cli_arguments(parser)
    flags = ["--no-fail-on-warnings"] if allow_warnings else []
    assert parser.parse_args(flags).fail_on_warnings is not allow_warnings
    overrides = {"fail_on_warnings": False} if allow_warnings else {}
    outcome = verifier_module.verify_catalogue(tmp_path, None, None, **overrides)
    assert outcome.payload["complete"] is complete
    assert outcome.payload["verified_topics"] == 0
    assert outcome.payload["sorry_count"] == int(has_sorry)
    assert outcome.exit_code == (0 if complete else 1)


def test_verifier_preserves_bounded_failure_output_without_invoking_lake(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    compiler_output = (
        "fixture.lean:1:1: error: application type mismatch\n" + "x" * 9000
    )
    monkeypatch.setattr(
        verifier,
        "_run_lake_lean",
        lambda _path: subprocess.CompletedProcess(
            args=[],
            returncode=1,
            stdout=compiler_output,
            stderr="",
        ),
    )

    result = verifier.verify_sketch("fep-001", "theorem fixture : True := by sorry")

    assert result.compiles is False
    assert result.has_sorry is True
    assert result.failure_kind == "arity_mismatch"
    assert len(result.stdout) == 8000
    assert result.errors and "type mismatch" in result.errors[0]
    assert list(verifier._sketches_dir.glob("_verify_*.lean")) == []


def _killed_run(calls: list[Path], returncodes: list[int]):
    def _run(path: Path) -> subprocess.CompletedProcess:
        calls.append(path)
        return subprocess.CompletedProcess(
            args=[],
            returncode=returncodes.pop(0),
            stdout="",
            stderr="",
        )

    return _run


def test_killed_sketch_runs_once_without_retry_knob(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    calls: list[Path] = []
    monkeypatch.setattr(verifier, "_run_lake_lean", _killed_run(calls, [-9]))
    monkeypatch.delenv("FEP_FORMAL_VERIFY_RETRY_KILLED", raising=False)

    result = verifier.verify_sketch(
        "fep-killed-off",
        "theorem probe : True := by trivial",
    )

    assert len(calls) == 1
    assert result.compiles is False
    assert result.failure_kind == "killed"
    assert "retries" not in result.as_dict()


def test_killed_sketch_retries_once_and_reports_retries(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    calls: list[Path] = []
    monkeypatch.setattr(verifier, "_run_lake_lean", _killed_run(calls, [-9, -9]))
    monkeypatch.setenv("FEP_FORMAL_VERIFY_RETRY_KILLED", "1")

    result = verifier.verify_sketch(
        "fep-killed-retry",
        "theorem probe : True := by trivial",
    )

    assert len(calls) == 2
    assert result.compiles is False
    assert result.failure_kind == "killed"
    assert result.retries == 1
    assert result.as_dict()["retries"] == 1


def test_retry_outcome_wins_when_second_attempt_compiles(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    calls: list[Path] = []
    monkeypatch.setattr(verifier, "_run_lake_lean", _killed_run(calls, [-9, 0]))
    monkeypatch.setenv("FEP_FORMAL_VERIFY_RETRY_KILLED", "1")

    result = verifier.verify_sketch(
        "fep-killed-success",
        "theorem probe : True := by trivial",
    )

    assert len(calls) == 2
    assert result.compiles is True
    assert result.retries == 1


def test_non_killed_failure_never_retries_even_with_knob(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)

    def _run(_path: Path) -> subprocess.CompletedProcess:
        return subprocess.CompletedProcess(
            args=[],
            returncode=1,
            stdout="probe.lean:1:1: error: application type mismatch",
            stderr="",
        )

    monkeypatch.setattr(verifier, "_run_lake_lean", _run)
    monkeypatch.setenv("FEP_FORMAL_VERIFY_RETRY_KILLED", "1")

    result = verifier.verify_sketch("fep-nokill", "theorem probe : True := by trivial")

    assert result.compiles is False
    assert result.failure_kind == "arity_mismatch"
    assert result.retries == 0


def test_mathlib_probe_rejects_a_partial_leaf_cache_without_running_lake(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch, built_mathlib=False)
    build_root = verifier._lean_dir / ".lake/packages/mathlib/.lake/build/lib/lean"
    build_root.mkdir(parents=True)
    (build_root / "Mathlib.olean").write_bytes(b"root")

    ok, message = verifier.check_mathlib_built()

    assert ok is False
    assert "required leaf .olean files missing" in message
    assert "Mathlib/Data/Real/Basic.olean" in message

    _assert_cold_verification_refuses_without_side_effects(verifier, monkeypatch)


def test_mathlib_probe_reports_a_missing_root_olean_without_running_lake(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch, built_mathlib=False)
    _assert_cold_verification_refuses_without_side_effects(verifier, monkeypatch)
    (verifier._lean_dir / ".lake" / "packages" / "mathlib").mkdir(parents=True)
    build_root = verifier._lean_dir / ".lake/packages/mathlib/.lake/build/lib/lean"

    ok, message = verifier.check_mathlib_built()

    assert ok is False
    assert str(build_root / "Mathlib.olean") in message

    _assert_cold_verification_refuses_without_side_effects(verifier, monkeypatch)


def test_run_lake_lean_fails_closed_without_an_executable(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    verifier._lake_exe = None

    with pytest.raises(RuntimeError, match="lake executable is unavailable"):
        verifier._run_lake_lean(tmp_path / "sketch.lean")


def _assert_cold_verification_refuses_without_side_effects(
    verifier: LeanVerifier,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    sentinel = verifier._sketches_dir / "_verify_existing.lean"
    sentinel.write_text("preserve existing probe", encoding="utf-8")
    before = {
        str(path.relative_to(verifier._lean_dir)): (
            path.stat().st_mode,
            path.stat().st_mtime_ns,
            path.read_bytes() if path.is_file() else None,
        )
        for path in verifier._lean_dir.rglob("*")
    }

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("cold verification must not create a probe or launch a process")

    monkeypatch.setattr(verifier, "lean_version", forbidden)
    monkeypatch.setattr(verifier, "_run_lake_lean", forbidden)
    monkeypatch.setattr(verifier_module, "run_process_group", forbidden)
    monkeypatch.setattr(verifier_module.tempfile, "mkstemp", forbidden)
    result = verifier.verify_sketch("cold", "theorem probe : True := by sorry")
    assert result.compiles is False
    assert result.has_sorry is True
    assert result.sorry_occurrences == 1
    assert result.failure_kind == "missing_import"
    assert result.lean_version == "unknown"
    assert "fep-formal setup" in result.skip_reason
    after = {
        str(path.relative_to(verifier._lean_dir)): (
            path.stat().st_mode,
            path.stat().st_mtime_ns,
            path.read_bytes() if path.is_file() else None,
        )
        for path in verifier._lean_dir.rglob("*")
    }
    assert after == before


def test_overlapping_verifications_remove_only_their_own_probes(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    verifier = _isolated_verifier(tmp_path, monkeypatch)
    existing = verifier._sketches_dir / "_verify_existing.lean"
    existing.write_bytes(b"-- unrelated probe")
    probes: list[Path] = []

    def compile_probe(path: Path) -> subprocess.CompletedProcess[str]:
        probes.append(path)
        if len(probes) == 1:
            # Pause the first call at the compiler boundary. A second call for
            # the same topic finishes before the first compiler opens its file.
            original = path.read_bytes()
            second = verifier.verify_sketch(
                "same", "theorem second : True := by trivial"
            )
            assert second.compiles
            assert second.lean_file == probes[1] != path
            assert not probes[1].exists()
            assert path.is_file()
            assert path.read_bytes() == original
        return subprocess.CompletedProcess([], 0, stdout="", stderr="")

    monkeypatch.setattr(verifier, "_run_lake_lean", compile_probe)
    first = verifier.verify_sketch("same", "theorem first : True := by trivial")

    assert first.compiles
    assert first.lean_file == probes[0]
    assert not probes[0].exists()
    assert existing.read_bytes() == b"-- unrelated probe"
