"""Prerequisites release/publication boundary contracts."""

from __future__ import annotations

from pathlib import Path

import pytest
import yaml

from fep_formal.methods import (
    build_mathematical_positioning,
    export_mathematical_positioning,
)
from fep_formal.methods import model as methods_model
from fep_formal.output import release_bundle as bundle_module
from fep_formal.output.release_bundle import _prerequisites
from tests._support.release_bundle import _minimal_manuscript

PROJ = Path(__file__).resolve().parents[1]


def test_prerequisite_gate_reports_stale_projection_native_formal_and_browser_planes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(
        bundle_module,
        "report_owner_errors",
        lambda _root: ("canonical projection is stale",),
    )
    for name in (
        "formalism_coverage_drift",
        "atlas_projection_drift",
        "formal_kernel_dashboard_drift",
        "manuscript_projection_drift",
    ):
        monkeypatch.setattr(bundle_module, name, lambda _root: ())
    monkeypatch.setattr(
        bundle_module, "_theorem_maturity_projection_errors", lambda _root: ()
    )
    monkeypatch.setattr(bundle_module, "_rendered_manuscript_errors", lambda _root: ())
    monkeypatch.setattr(
        bundle_module,
        "validate_native_lean_receipt",
        lambda *_args, **_kwargs: {
            "valid": False,
            "source_bound": False,
            "native_claim_ready": False,
            "errors": ["source digest drifted"],
        },
    )
    monkeypatch.setattr(
        bundle_module,
        "validate_formalism_audit_receipt",
        lambda *_args: ("declaration closure drifted",),
    )
    monkeypatch.setattr(
        bundle_module,
        "_browser_receipt_errors",
        lambda _root, *, presentation=None: ("browser projection hash drifted",),
    )
    monkeypatch.setattr(
        _prerequisites, "_python_acceptance_receipt_errors", lambda _: ()
    )

    errors = bundle_module._base_prerequisite_errors(tmp_path)

    assert "canonical projection is stale" in errors
    assert any(e.startswith("methods projections cannot be validated:") for e in errors)
    assert not (tmp_path / "docs/mathematical-positioning").exists()
    assert (
        "native Lean receipt is not current and claim-ready: source digest drifted"
        in errors
    )
    assert "formalism audit receipt is stale: declaration closure drifted" in errors
    assert "browser projection hash drifted" in errors


def test_publication_rejects_methods_drift_copied_into_the_manuscript(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """Reproducing the same bad copy cannot establish canonical provenance."""
    for source in methods_model._source_paths(
        PROJ, methods_model._input_paths(PROJ)
    ).values():
        target = tmp_path / source.relative_to(PROJ)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source.read_bytes())
    docs = tmp_path / "docs/mathematical-positioning"
    export_mathematical_positioning(build_mathematical_positioning(tmp_path), docs)
    assert bundle_module._methods_projection_errors(tmp_path) == ()
    from fep_formal.output.release_bundle import _acceptance

    with monkeypatch.context() as patch:
        patch.setattr(_acceptance, "_methods_publication_paths", lambda: ())
        assert bundle_module._methods_projection_errors(tmp_path) == (
            "methods exports and publication input roster disagree",
        )

    _minimal_manuscript(tmp_path)
    manuscript = tmp_path / "docs/manuscript"
    rendered = tmp_path / "output/manuscript"
    variables = {
        "publication": {
            "graphical_abstract": bundle_module.load_graphical_abstract(
                tmp_path
            ).manuscript_variables(),
        },
    }
    (manuscript / "manuscript_vars.yaml").write_text(
        yaml.safe_dump(variables), encoding="utf-8"
    )
    for source, _destination in bundle_module.MANUSCRIPT_ASSETS.values():
        asset = tmp_path / source
        if not asset.exists():
            asset.parent.mkdir(parents=True, exist_ok=True)
            asset.write_bytes(b"other manuscript asset")

    # Change bytes before rendering, leaving JSON parseable and all copies identical.
    names = (
        "mathematical-map.html",
        "visual-model.json",
        "formal-exchange.json",
        "ontology-trace.json",
    )
    for name in names:
        path = docs / name
        path.write_bytes(path.read_bytes() + b" ")
    bundle_module.render_manuscript(manuscript, rendered, variables)
    for name in names:
        assert (rendered / "assets" / name).read_bytes() == (docs / name).read_bytes()
    assert bundle_module._rendered_manuscript_errors(tmp_path) == ()

    # Isolate the render worker from unrelated receipt and renderer fixtures.
    # Its copies agree, but the underlying methods model still disagrees.
    from fep_formal.output import render_log
    from fep_formal.output.release_bundle import _core

    (tmp_path / "docs/render-acceptance.json").write_bytes(b"{}")
    (tmp_path / bundle_module.RENDERER_PROVENANCE).write_bytes(b"{}")
    with monkeypatch.context() as patch:
        patch.setattr(render_log, "receipt_defects", lambda *_: ())
        patch.setattr(
            bundle_module,
            "publication_manuscript_errors",
            lambda *a, **kw: pytest.fail("stale methods reached reproduction"),
        )
        assert (
            _core._publication_capture_worker(
                "render", "check", str(tmp_path), "", "", "0"
            )
            == 1
        )
    assert (
        "methods projection is stale: docs/mathematical-positioning/ontology-trace.json"
        in capsys.readouterr().out
    )

    # Also require regular files for projections outside the manuscript roster.
    (docs / "positioning.md").unlink()
    canonical = (docs / "positioning.json").rename(tmp_path / "identical.json")
    (docs / "positioning.json").symlink_to(canonical)

    # The sparse checkout has no independent release receipts or other projections.
    monkeypatch.setattr(bundle_module, "_REQUIRED_STATIC_MEMBERS", ())
    monkeypatch.setattr(
        _prerequisites, "_python_acceptance_receipt_errors", lambda _: ()
    )
    for validator in (
        "formalism_coverage_drift",
        "atlas_projection_drift",
        "formal_kernel_dashboard_drift",
    ):
        monkeypatch.setattr(bundle_module, validator, lambda *args, **kwargs: ())
    expected = {
        f"methods projection is stale: docs/mathematical-positioning/{name}"
        for name in names
    }
    expected.update(
        f"required regular file is missing: docs/mathematical-positioning/{name}"
        for name in ("positioning.md", "positioning.json")
    )
    for findings in (
        bundle_module.release_bundle_prerequisite_errors(
            tmp_path, include_publication=False
        ),
        bundle_module.inspect_stored_publication_evidence(
            tmp_path, "publication_inputs"
        ),
    ):
        assert expected <= set(findings)
    assert not (docs / "positioning.md").exists()
    assert (docs / "positioning.json").is_symlink()
    for name in names:
        assert (rendered / "assets" / name).read_bytes() == (docs / name).read_bytes()
