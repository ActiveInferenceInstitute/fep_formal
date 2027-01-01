"""Check mixed-width catalog identities across authoring, projection and reporting."""

from __future__ import annotations

import json
from pathlib import Path
from types import ModuleType

import pytest

from fep_formal.catalogue import (
    BodyModule,
    FEPTopicCatalogue,
    NoveltyValidationError,
    RegistryValidationError,
    RosterSeal,
    SemanticValidationError,
    TopicEntry,
    load_catalogue_metadata,
    load_formalism_novelty,
    validate_body_family_ownership,
)
from fep_formal.catalogue.generation import render_fep_all_lean, topic_id_to_namespace
from fep_formal.catalogue.references import (
    hand_maintained_module_cells,
    unattributed_row_declarations,
    unresolved_manuscript_references,
)
from fep_formal.catalogue.registry import build_body_registry, validate_body_roster
from fep_formal.gauss.runner import TopicRunResult
from fep_formal.output.reporter import Reporter, validate_report_receipt
from fep_formal.pipeline.core import PipelineResult


def _body(topic_id: str) -> str:
    n = topic_id.removeprefix("fep-")
    return f"namespace FEP{n}\ntheorem fep{n}_row : True := True.intro\nend FEP{n}\n"


def _module(*ids: str) -> BodyModule:
    module = ModuleType("synthetic.rows")
    module.__dict__["BODIES"] = {i: _body(i) for i in ids}
    return BodyModule("synthetic", module)


@pytest.mark.parametrize("number", [999, 9999, 16799, 99998])
def test_mixed_width_ownership_and_projection(number: int) -> None:
    ids = tuple(f"fep-{i}" for i in range(number - 1, min(number + 3, 100000)))
    assert RosterSeal(ids[0], ids[-1]).topic_ids == ids
    module = _module(*reversed(ids))
    bodies = build_body_registry([module])
    validate_body_roster(bodies, ids)
    owners = dict.fromkeys(ids, "synthetic")
    validate_body_family_ownership(owners, manifest=[module])
    owners[ids[-1]] = "another-family"
    with pytest.raises(RegistryValidationError, match="family owner mismatch"):
        validate_body_family_ownership(owners, manifest=[module])
    rendered = render_fep_all_lean(module.bodies)
    namespaces = [s for s in rendered.splitlines() if s.startswith("namespace fep_fep")]
    assert namespaces == [f"namespace fep_fep{i[4:]}" for i in ids]


@pytest.mark.parametrize(
    "bad",
    [
        "fep-000",
        "fep-0",
        "fep-01",
        "fep-0001",
        "fep-0999",
        "fep-01000",
        "fep-100000",
        "fep-١٠٠",
        "fep-１２３４",
        "fep-1_000",
        "fep-+1000",
        "fep-1000\n",
        "fep-1000/../999",
        "FEP-1000",
    ],
)
def test_noncanonical_ids_are_not_aliases(bad: str) -> None:
    with pytest.raises(SemanticValidationError):
        _ = RosterSeal("fep-001", bad).topic_ids
    with pytest.raises(RegistryValidationError, match="malformed topic ID"):
        build_body_registry([_module(bad)])
    with pytest.raises(ValueError):
        topic_id_to_namespace(bad)


def test_hundredfold_roster_and_novelty_reader(tmp_path: Path) -> None:
    ids = tuple(f"fep-{i:03d}" for i in range(1, 16801))
    metadata = tmp_path / "metadata.yaml"
    # Reuse metadata by YAML merge, but keep an explicit ID per row.
    metadata.write_text(
        "schema_version: 2\nroster: {first_id: fep-001, last_id: fep-16800}\n"
        "families: [synthetic]\ntopics:\n"
        "- &row {id: fep-001, title: Sample, area: FEP, family: synthetic, "
        "mathlib_modules: [Mathlib], mathlib_status: real}\n"
        + "".join(f"- {{<<: *row, id: {i}}}\n" for i in ids[1:]),
        encoding="utf-8",
    )
    manifest = load_catalogue_metadata(metadata)
    assert manifest.topic_ids == ids == tuple(r.id for r in manifest)
    assert manifest.topic_ids[997:1001] == (
        "fep-998",
        "fep-999",
        "fep-1000",
        "fep-1001",
    )
    ledger = tmp_path / "novelty.yaml"
    ledger.write_text(
        """schema_version: 1
baseline_last_id: fep-16799
topics:
- id: fep-16800
  nearest_topics: [fep-999, fep-1000]
  new_invariant: Synthetic invariant
  carrier_delta: Synthetic difference
  required_bridge: FEPComposed.test_bridge
""",
        encoding="utf-8",
    )
    source = {
        "FEPComposed.test_bridge": "fep_fep16800.FEP16800.fep16800_row fep_fep1000.FEP1000.fep1000_row"
    }
    result = load_formalism_novelty(ledger, ids, composed_sources=source)
    assert result.records[0].nearest_topics == ("fep-999", "fep-1000")
    source["FEPComposed.test_bridge"] = (
        "fep_fep16800.FEP16800.fep16800_row fep_fep10000.FEP10000.fep10000_row"
    )
    with pytest.raises(NoveltyValidationError, match="nearest-topic endpoint"):
        load_formalism_novelty(ledger, ids, composed_sources=source)


def test_seal_cannot_claim_absent_rows(tmp_path: Path) -> None:
    metadata = tmp_path / "metadata.yaml"
    metadata.write_text(
        "schema_version: 2\nroster: {first_id: fep-001, last_id: fep-99999}\n"
        "families: [synthetic]\ntopics: []\n",
        encoding="utf-8",
    )
    with pytest.raises(SemanticValidationError, match="sealed roster"):
        load_catalogue_metadata(metadata)


def test_manuscript_audits_see_extended_rows(tmp_path: Path) -> None:
    (tmp_path / "chapter.md").write_text(
        "fep999_example fep1000_example fep16800_example\n"
        "fep-1000 uses `unknown_row_claim`.\n"
        "fep-16800 uses `unknown_large_claim`.\n"
        "| fep-1000 | Sample | FEP | {{topics.fep-1000.imported_modules}} | claim |\n"
        "| fep-16800 | Sample | FEP | Mathlib | claim |\n",
        encoding="utf-8",
    )
    assert unresolved_manuscript_references(
        tmp_path, additional_declarations=["fep999_example"]
    ) == ("chapter.md:1: fep1000_example", "chapter.md:1: fep16800_example")
    assert unattributed_row_declarations(tmp_path) == (
        "chapter.md:2: unknown_row_claim",
        "chapter.md:3: unknown_large_claim",
    )
    cells = hand_maintained_module_cells(tmp_path)
    assert len(cells) == 1 and "{{topics.fep-16800.imported_modules}}" in cells[0]


@pytest.mark.parametrize(
    "first,last", [("fep-998", "fep-1001"), ("fep-16799", "fep-16800")]
)
def test_report_paths_and_structural_receipt(
    tmp_path: Path, first: str, last: str
) -> None:
    seal = RosterSeal(first, last)
    topics = [
        TopicEntry(
            id=i,
            title=i,
            area="FEP",
            family="synthetic",
            mathlib_modules=("Mathlib",),
            mathlib_status="real",
            primary_theorem=f"fep{i[4:]}_row",
            supporting_theorems=(),
            boundary_theorems=(),
            semantic_disposition="proxy",
            nl="Synthetic",
            assumption_review="Synthetic",
            non_vacuity="Synthetic",
            acceptance_probe="Synthetic",
            lean_sketch=_body(i),
        )
        for i in seal.topic_ids
    ]
    catalogue = FEPTopicCatalogue(
        topics, tmp_path / "topics.yaml", seal, ("synthetic",)
    )
    result = PipelineResult(status="ok", catalogue_topics=len(topics))
    result.topic_results = [
        TopicRunResult(i, "fixture", False, "skipped") for i in seal.topic_ids
    ]
    report = Reporter(tmp_path, run_id="synthetic").generate(catalogue, result)
    summary = json.loads((report.root / "summary.json").read_bytes())
    assert summary["selected_topic_ids"] == list(seal.topic_ids)
    assert all((report.root / "topics" / f"{i}.md").is_file() for i in seal.topic_ids)
    receipt = validate_report_receipt(report.root)
    assert receipt["valid"], receipt["errors"]
    assert not receipt["claim_ready"]
    result.topic_results[0].topic_id = "fep-01000"
    with pytest.raises(ValueError, match="canonical"):
        Reporter(tmp_path, run_id="bad").generate(catalogue, result)
