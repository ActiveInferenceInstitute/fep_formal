"""Bridge failures preserve artifacts and cannot promote numerical evidence."""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

from fep_formal.bridge import custody, operations
from fep_formal.bridge.certificates import compare, render_markdown
from fep_formal.bridge.cli import add_arguments, run
from tests import test_gnn_bridge_operations as bridge_fixtures
from tests.test_gnn_bridge_operations import (
    document,
    result_file,
    snapshot,
)

pair = bridge_fixtures.pair


def _arguments(gnn: Path, *arguments: str) -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    add_arguments(parser)
    return parser.parse_args([*arguments, "--gnn-root", str(gnn)])


def test_efe_observation_is_reported_without_becoming_a_certificate() -> None:
    certificates, observations, passed = compare(
        {
            "policy_posterior": [[0.25, 0.75]],
            "variational_free_energy": [0.6931471805599453],
            "expected_free_energy": [[-0.42]],
        },
        1e-6,
    )
    assert passed
    assert [entry["certificate"] for entry in certificates] == ["C1", "C2"]
    assert len(observations) == 1
    assert observations[0]["id"] == "O1"
    assert "-0.42" in observations[0]["executed_value"]
    assert "different C conventions" in observations[0]["note"]
    markdown = render_markdown(certificates, observations, Path("results.json"), passed)
    assert "## Observations (findings, exact numbers)" in markdown
    assert "O1: executed" in markdown
    assert "-0.42" in markdown
    assert "native_claim_ready: false" in markdown


def test_unknown_signature_metadata_is_content_not_refreshable_custody() -> None:
    original = document() + "reviewer: original\n"
    assert custody.classify_document(original, original) == custody.FRESH
    assert (
        custody.classify_document(original, original.replace("original", "changed"))
        == custody.CONTENT_DRIFT
    )
    missing_commit = document().replace("pipeline_commit: gnn\n", "")
    assert (
        custody.classify_document(missing_commit, document()) == custody.CONTENT_DRIFT
    )


def test_atomic_emission_refuses_symlink_without_changing_target(
    tmp_path: Path,
) -> None:
    target = tmp_path / "target.md"
    target.write_text("original")
    link = tmp_path / "receipt.md"
    link.symlink_to(target)
    with pytest.raises(ValueError, match="symlink"):
        custody.write_text(link, "replacement")
    assert link.is_symlink()
    assert target.read_text() == "original"


def test_failed_atomic_replacement_preserves_prior_and_removes_temporary_file(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    target = tmp_path / "receipt.md"
    target.write_text("accepted content")
    before = snapshot(tmp_path)

    def refuse_replace(source: str, destination: Path) -> None:
        assert Path(source).read_text() == "replacement"
        assert destination == target
        raise OSError("simulated atomic replacement failure")

    monkeypatch.setattr(custody.os, "replace", refuse_replace)
    with pytest.raises(OSError, match="replacement failure"):
        custody.write_text(target, "replacement")
    assert snapshot(tmp_path) == before


def test_unknown_repository_and_model_are_explicit_errors(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="unknown repository"):
        operations.owner_roster(tmp_path, "unregistered")
    with pytest.raises(ValueError, match="unknown bridge model"):
        operations.projected_document(tmp_path, "unregistered", {})


@pytest.fixture
def git_pair(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> tuple[Path, Path]:
    """Distinct local commits with all owner bytes still untracked."""
    # No inherited Git directory, index, template or user hooks may affect
    # these fixture commits or the temporary worktree and replacement ref.
    for name in tuple(os.environ):
        if name.upper().startswith("GIT_"):
            monkeypatch.delenv(name)
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.setenv("XDG_CONFIG_HOME", str(home))
    monkeypatch.setenv("GIT_CONFIG_NOSYSTEM", "1")
    root, gnn = tmp_path / "fep", tmp_path / "gnn"
    for checkout, repository in ((root, "fep_lean"), (gnn, "gnn")):
        checkout.mkdir()
        for name in operations.owner_roster(checkout, repository):
            path = checkout / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"{repository} owner\n")
        subprocess.run(
            ["git", "init", "-q", "--template=", "--object-format=sha1", str(checkout)],
            check=True,
        )
        subprocess.run(
            [
                "git",
                "-c",
                "user.name=Bridge Test",
                "-c",
                "user.email=bridge@example.test",
                "-c",
                "core.hooksPath=/dev/null",
                "commit",
                "--allow-empty",
                "--no-gpg-sign",
                "-qm",
                repository,
            ],
            cwd=checkout,
            check=True,
        )
    return root, gnn


def test_explicit_cli_pin_records_each_real_checkout_head(
    git_pair: tuple[Path, Path], capsys: pytest.CaptureFixture[str]
) -> None:
    root, gnn = git_pair
    assert run(root, _arguments(gnn, "pin")) == 0
    output = json.loads(capsys.readouterr().out)
    assert output["status"] == "ok"
    assert "existing receipts are not promoted" in output["note"]
    pin = json.loads((root / operations.PIN).read_text())
    for checkout, repository in ((root, "fep_lean"), (gnn, "gnn")):
        head = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=checkout,
            check=True,
            text=True,
            capture_output=True,
        ).stdout.strip()
        assert pin[repository]["commit"] == head
        assert pin[repository]["owners"] == custody.fingerprint(
            checkout, operations.owner_roster(checkout, repository)
        )
    assert operations.check_sources(root, gnn, pin) == []


def test_pin_refuses_unborn_checkout_without_replacing_prior_pin(
    git_pair: tuple[Path, Path], tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root, gnn = git_pair
    operations.pin_sources(root, gnn)
    pin = root / operations.PIN
    before = pin.read_bytes(), pin.stat().st_mtime_ns
    unborn = tmp_path / "without commits"
    subprocess.run(["git", "init", "-q", "--template=", str(unborn)], check=True)

    assert run(root, _arguments(unborn, "pin")) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload == {
        "status": "error",
        "failure_reason": f"cannot inspect Git checkout at {unborn}: rev-parse failed",
        "details": {},
    }
    assert (pin.read_bytes(), pin.stat().st_mtime_ns) == before


@pytest.mark.parametrize("nested", ["fep", "gnn"])
def test_live_operations_reject_a_snapshot_inside_another_checkout(
    git_pair: tuple[Path, Path], tmp_path: Path, nested: str
) -> None:
    root, gnn = git_pair
    ignore = shutil.ignore_patterns(".git")
    if nested == "fep":
        root = shutil.copytree(root, gnn / "snapshot", ignore=ignore)
    else:
        gnn = shutil.copytree(gnn, root / "snapshot", ignore=ignore)
    pin = root / operations.PIN
    custody.write_json(pin, {"prior": True})
    before = pin.read_bytes(), pin.stat().st_mtime_ns
    witness = tmp_path / "witness.json"
    witness.write_text("{}")
    with pytest.raises(ValueError, match="Git checkout top level"):
        operations.pin_sources(root, gnn)
    with pytest.raises(ValueError, match="Git checkout top level"):
        operations.semantic_witness_audit(root, gnn, witness)
    assert (pin.read_bytes(), pin.stat().st_mtime_ns) == before


def test_live_operations_use_selected_linked_worktree_despite_git_overrides(
    git_pair: tuple[Path, Path], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root, main = git_pair
    gnn = tmp_path / "linked gnn"
    subprocess.run(
        ["git", "worktree", "add", "--quiet", "--detach", str(gnn), "HEAD"],
        cwd=main,
        check=True,
    )
    shutil.copytree(
        main, gnn, ignore=shutil.ignore_patterns(".git"), dirs_exist_ok=True
    )
    copied = shutil.copytree(gnn, tmp_path / "copied link")
    with pytest.raises(ValueError, match="registered elsewhere"):
        operations.pin_sources(root, copied)
    if os.name == "posix":
        admin = subprocess.check_output(
            ["git", "rev-parse", "--absolute-git-dir"], cwd=gnn, text=True
        ).strip()
        (copied / ".git").unlink()
        (copied / ".git").symlink_to(admin, target_is_directory=True)
        with pytest.raises(ValueError, match="symlinked Git directory"):
            operations.pin_sources(root, copied)
    assert not (root / operations.PIN).exists()
    (gnn / "only-in-gnn.txt").write_text("dirty\n")
    heads = [
        subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=path, text=True
        ).strip()
        for path in (root, gnn)
    ]
    assert heads[0] != heads[1]
    # A local replacement must not change how the real commit is interpreted.
    subprocess.run(
        ["git", "replace", "-f", "HEAD", "HEAD^{tree}"], cwd=main, check=True
    )
    monkeypatch.setenv("GIT_DIR", str(root / ".git"))
    monkeypatch.setenv("GIT_WORK_TREE", str(root))
    monkeypatch.setenv("GIT_INDEX_FILE", str(root / ".git/index"))
    pin = operations.pin_sources(root, gnn)
    assert [pin[key]["commit"] for key in ("fep_lean", "gnn")] == heads
    witness = tmp_path / "witness.json"
    witness.write_text("{}")
    before = snapshot(root), snapshot(gnn)
    live = operations.semantic_witness_audit(root, gnn, witness)["live_sources"]
    assert [live[key]["revision"] for key in ("fep", "gnn")] == heads
    assert "?? only-in-gnn.txt" in live["gnn"]["dirty_paths"]
    assert "?? only-in-gnn.txt" not in live["fep"]["dirty_paths"]
    assert (snapshot(root), snapshot(gnn)) == before


@pytest.mark.parametrize("change", ["revision", "owner", "roster"])
def test_pin_rechecks_both_sources_before_replacing_prior_pin(
    pair: tuple[Path, Path], monkeypatch: pytest.MonkeyPatch, change: str
) -> None:
    root, gnn = pair
    pin = root / operations.PIN
    before = pin.read_bytes(), pin.stat().st_mtime_ns
    revision = "b" * 40

    def head(checkout: Path) -> str:
        nonlocal revision
        if checkout == root:
            return revision
        # Change FEP after its first capture, while inspecting GNN.
        if change == "revision":
            revision = "c" * 40
        elif change == "owner":
            (root / "pyproject.toml").write_text("changed\n")
        else:
            (root / "src/fep_formal/added.py").write_text("# new owner\n")
        return "d" * 40

    monkeypatch.setattr(operations, "_head", head)
    with pytest.raises(ValueError, match="changed during pinning"):
        operations.pin_sources(root, gnn)
    assert (pin.read_bytes(), pin.stat().st_mtime_ns) == before


@pytest.mark.parametrize("schema", [True, 1.0])
def test_staged_sources_require_integer_schema_without_invoking_git(
    pair: tuple[Path, Path], monkeypatch: pytest.MonkeyPatch, schema: object
) -> None:
    root, gnn = pair

    def unexpected_git(*args: object, **kwargs: object) -> None:
        pytest.fail("staged source validation must not inspect Git")

    monkeypatch.setattr(operations, "_head", unexpected_git)
    monkeypatch.setattr(subprocess, "Popen", unexpected_git)
    pin = operations.read_object(root / operations.PIN)
    assert operations.check_sources(root, gnn, pin) == []
    pin["schema_version"] = schema
    assert operations.check_sources(root, gnn, pin) == ["unsupported source pin schema"]
    receipt = operations.certificate_receipt(root, gnn, result_file(root))
    assert operations.validate_certificate(root, gnn, receipt) == []
    receipt["source_pin"]["schema_version"] = schema
    assert operations.validate_certificate(root, gnn, receipt) == [
        "certificate source pin mismatch"
    ]


@pytest.mark.parametrize("invalid", [None, [], "1"])
def test_certificate_refuses_non_object_pin_before_reading_results(
    pair: tuple[Path, Path], invalid: object
) -> None:
    root, gnn = pair
    receipt = {"source_pin": invalid}
    assert operations.validate_certificate(root, gnn, receipt) == [
        "certificate source pin mismatch"
    ]


@pytest.mark.parametrize("malformed", [None, {"commit": "bad", "owners": {}}, []])
def test_malformed_source_entries_fail_closed(
    pair: tuple[Path, Path], malformed: object
) -> None:
    root, gnn = pair
    pin = json.loads((root / operations.PIN).read_text())
    pin["schema_version"] = 2
    pin["fep_lean"] = malformed
    pin["gnn"]["owners"] = []
    assert operations.check_sources(root, gnn, pin) == [
        "unsupported source pin schema",
        "malformed fep_lean source binding",
        "malformed gnn source binding",
    ]


@pytest.mark.parametrize("fault", ["missing", "array", "invalid_json"])
def test_status_reports_unreadable_pin_and_contracts_without_writing(
    pair: tuple[Path, Path], fault: str
) -> None:
    root, gnn = pair
    path = root / operations.PIN
    if fault == "missing":
        path.unlink()
    else:
        path.write_text("[]" if fault == "array" else "{invalid")
    (gnn / operations.MIRROR).unlink()
    before = snapshot(root), snapshot(gnn)
    result = operations.status(root, gnn)
    assert result["status"] == "error"
    assert result["native_claim_ready"] is False
    assert result["checks"]["source_binding"]["passed"] is False
    assert result["checks"]["source_binding"]["errors"]
    assert result["checks"]["contracts"]["passed"] is False
    assert result["checks"]["contracts"]["errors"]
    if fault == "array":
        assert (
            "JSON root must be an object"
            in result["checks"]["source_binding"]["errors"][0]
        )
    assert (snapshot(root), snapshot(gnn)) == before


def test_projected_document_rejects_changed_emitter_before_executing_it(
    pair: tuple[Path, Path],
) -> None:
    root, _ = pair
    pin = json.loads((root / operations.PIN).read_text())
    marker = root / "must-not-exist"
    (root / operations.EMITTERS["finite"]).write_text(
        f"from pathlib import Path\nPath({str(marker)!r}).write_text('executed')\n"
    )
    with pytest.raises(ValueError, match="emitter source changed"):
        operations.projected_document(root, "finite", pin)
    assert not marker.exists()


def test_emit_cli_checks_stale_document_then_refreshes_only_its_signature(
    pair: tuple[Path, Path], capsys: pytest.CaptureFixture[str]
) -> None:
    root, gnn = pair
    path = root / operations.DOCUMENTS["finite"]
    expected = path.read_text()
    path.write_text(
        expected.replace("source_commit: " + "a" * 40, "source_commit: old")
    )
    before = snapshot(root)
    assert run(root, _arguments(gnn, "emit", "--check")) == 1
    assert json.loads(capsys.readouterr().out) == {
        "status": "error",
        "failure_reason": "bridge operation refused",
        "details": {
            "result": {"status": "error", "model": "finite", "read_only": True}
        },
    }
    assert snapshot(root) == before
    assert run(root, _arguments(gnn, "emit", "--refresh-digests")) == 0
    assert json.loads(capsys.readouterr().out)["status"] == "ok"
    assert path.read_text() == expected


def test_certification_cli_rejects_stale_document_without_emitting_receipts(
    pair: tuple[Path, Path], capsys: pytest.CaptureFixture[str]
) -> None:
    root, gnn = pair
    results = result_file(root)
    (root / operations.DOCUMENTS["finite"]).write_text("stale body")
    target = root / "rejected-receipt.json"
    before = snapshot(root)
    assert (
        run(
            root,
            _arguments(
                gnn, "certify", "--results", str(results), "--receipt", str(target)
            ),
        )
        == 1
    )
    assert (
        json.loads(capsys.readouterr().out)["failure_reason"]
        == "finite document is stale"
    )
    assert snapshot(root) == before
    assert not target.exists()
    assert not target.with_suffix(".md").exists()


def test_verification_cli_requires_an_explicit_receipt(
    pair: tuple[Path, Path], capsys: pytest.CaptureFixture[str]
) -> None:
    root, gnn = pair
    before = snapshot(root)
    assert run(root, _arguments(gnn, "verify-certificate")) == 1
    assert (
        json.loads(capsys.readouterr().out)["failure_reason"]
        == "verify-certificate requires --receipt"
    )
    assert snapshot(root) == before


@pytest.mark.parametrize(
    "input_kind", ["results", "document", "pin", "fep-source", "gnn-source"]
)
@pytest.mark.parametrize(
    "placement",
    [
        "json-direct",
        "json-resolved",
        "json-hardlink",
        "json-symlink",
        "markdown-hardlink",
        "markdown-symlink",
    ],
)
def test_certification_cli_rejects_all_consumed_input_aliases(
    pair: tuple[Path, Path],
    capsys: pytest.CaptureFixture[str],
    input_kind: str,
    placement: str,
) -> None:
    root, gnn = pair
    results = result_file(root)
    protected = {
        "results": results,
        "document": root / operations.DOCUMENTS["finite"],
        "pin": root / operations.PIN,
        "fep-source": root / operations.EMITTERS["finite"],
        "gnn-source": gnn / "src/gnn/main.py",
    }[input_kind]
    target = root / "certificate.json"
    if placement == "json-direct":
        target = protected
    elif placement == "json-resolved":
        alias = root / "input-directory-alias"
        alias.symlink_to(protected.parent, target_is_directory=True)
        target = alias / protected.name
    else:
        destination = (
            target if placement.startswith("json-") else target.with_suffix(".md")
        )
        if placement.endswith("hardlink"):
            destination.hardlink_to(protected)
        else:
            destination.symlink_to(protected)
        if destination != target:
            target.write_bytes(b"retained JSON receipt\n")
    before = (snapshot(root), snapshot(gnn))
    assert (
        run(
            root,
            _arguments(
                gnn, "certify", "--results", str(results), "--receipt", str(target)
            ),
        )
        == 1
    )
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "error"
    assert (snapshot(root), snapshot(gnn)) == before


@pytest.mark.parametrize(
    "collision",
    [
        "markdown-suffix",
        "uppercase-markdown-suffix",
        "hardlinked-pair",
        "symlinked-markdown",
        "directory-markdown",
        "cyclic-json",
        "cyclic-markdown",
        "cyclic-parent",
    ],
)
def test_direct_emitter_preflights_both_destinations(
    pair: tuple[Path, Path], collision: str
) -> None:
    root, gnn = pair
    results = result_file(root)
    receipt = operations.certificate_receipt(root, gnn, results)
    suffix = {
        "markdown-suffix": ".md",
        "uppercase-markdown-suffix": ".MD",
    }.get(collision, ".json")
    target = root / ("certificate" + suffix)
    target.write_bytes(b"retained JSON output\n")
    markdown = target.with_suffix(".md")
    if collision == "hardlinked-pair":
        markdown.hardlink_to(target)
    elif collision == "symlinked-markdown":
        other = root / "retained-markdown.md"
        other.write_bytes(b"retained Markdown output\n")
        markdown.symlink_to(other)
    elif collision == "directory-markdown":
        markdown.mkdir()
    elif collision in {"cyclic-json", "cyclic-markdown"}:
        cyclic = target if collision == "cyclic-json" else markdown
        if cyclic == target:
            cyclic.unlink()
        cyclic.symlink_to(cyclic.name)
    elif collision == "cyclic-parent":
        parent = root / "cyclic-parent"
        parent.symlink_to(parent.name, target_is_directory=True)
        target = parent / "certificate.json"
    before = (snapshot(root), snapshot(gnn))
    with pytest.raises(ValueError):
        operations.emit_certificate(
            target,
            receipt,
            inputs=(*operations._bridge_input_paths(root, gnn), results),
        )
    assert (snapshot(root), snapshot(gnn)) == before
    if collision == "symlinked-markdown":
        assert markdown.is_symlink()
    elif collision == "directory-markdown":
        assert markdown.is_dir()


@pytest.mark.parametrize("invalid", ["missing-observations", "nonfinite"])
def test_direct_emitter_rejects_invalid_payload_before_either_write(
    pair: tuple[Path, Path], invalid: str
) -> None:
    root, gnn = pair
    results = result_file(root)
    receipt = operations.certificate_receipt(root, gnn, results)
    if invalid == "missing-observations":
        del receipt["observations"]
    else:
        receipt["invalid"] = float("nan")
    target = root / "certificate.json"
    target.write_bytes(b"retained JSON output\n")
    target.with_suffix(".md").write_bytes(b"retained Markdown output\n")
    before = (snapshot(root), snapshot(gnn))
    with pytest.raises((KeyError, ValueError)):
        operations.emit_certificate(
            target,
            receipt,
            inputs=(*operations._bridge_input_paths(root, gnn), results),
        )
    assert (snapshot(root), snapshot(gnn)) == before
