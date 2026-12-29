"""Canonical owner sets for full-run source and configuration receipts.

The report digest deliberately follows maintained source owners rather than a
recursive checkout snapshot. Python bytecode, editable-install metadata,
provider caches, reports, and other runtime products therefore cannot change a
claim's source identity, while every manifested formal Lean resource and its
workspace projection remains explicitly bound.
"""

from __future__ import annotations

import hashlib
from collections.abc import Iterable
from pathlib import Path

from fep_formal.catalogue.registry import (
    BODY_MODULE_MANIFEST,
    body_source_relative_paths,
)
from fep_formal.formal.manifest import FORMAL_MODULES, formal_resource_relative_paths

OWNER_MANIFEST_VERSION = 28

# Globs are discovery rules only. They must never define the digest roster:
# deleting a source file would otherwise silently delete it from the claimed
# source universe. Any addition to these namespaces must be reviewed and added
# to this versioned roster before report or native receipts can source-bind.
SOURCE_OWNER_GLOBS: tuple[str, ...] = (
    "src/fep_formal/**/*.py",
    "src/fep_lean/**/*.py",
    "src/fep_lean/**/*.pyi",
    "scripts/*.py",
)

SOURCE_OWNER_ROSTER: tuple[str, ...] = (
    "scripts/01_fep_catalogue_and_figures.py",
    "scripts/02_run_single_topic.py",
    "scripts/03_lean_verify_only.py",
    "scripts/04_generate_reports.py",
    "scripts/_maint_build_fep_all_lean.py",
    "scripts/_maint_build_formal_modules.py",
    "scripts/_maint_build_lean_landscape.py",
    "scripts/_maint_build_topics_catalogue.py",
    "scripts/audit_formalisms.py",
    "scripts/build_formal_kernel_dashboard.py",
    "scripts/build_formalism_atlas.py",
    "scripts/build_formalism_coverage.py",
    "scripts/build_graphical_abstract.py",
    "scripts/build_manuscript_figures.py",
    "scripts/build_render_fonts.py",
    "scripts/build_release_bundle.py",
    "scripts/capture_browser_acceptance.py",
    "scripts/check_render_log.py",
    "scripts/prove2me.py",
    "scripts/render_manuscript.py",
    "scripts/render_publication.py",
    "scripts/theorem_maturity_audit.py",
    "scripts/verify_report_receipt.py",
    "src/fep_formal/__init__.py",
    "src/fep_formal/__main__.py",
    "src/fep_lean/__init__.py",
    "src/fep_lean/__init__.pyi",
    "src/fep_lean/__main__.pyi",
    "src/fep_lean/_paths.pyi",
    "src/fep_lean/bridge/__init__.pyi",
    "src/fep_lean/bridge/certificates.pyi",
    "src/fep_lean/bridge/cli.pyi",
    "src/fep_lean/bridge/custody.pyi",
    "src/fep_lean/bridge/operations.pyi",
    "src/fep_lean/catalogue/__init__.pyi",
    "src/fep_lean/catalogue/bodies/__init__.pyi",
    "src/fep_lean/catalogue/bodies/causal_blankets_interventions.pyi",
    "src/fep_lean/catalogue/bodies/closed_loop_policy_trees.pyi",
    "src/fep_lean/catalogue/bodies/collective_inference.pyi",
    "src/fep_lean/catalogue/bodies/continuous_time_thermodynamics.pyi",
    "src/fep_lean/catalogue/bodies/controlled_markov.pyi",
    "src/fep_lean/catalogue/bodies/core_active_inference.pyi",
    "src/fep_lean/catalogue/bodies/core_bayesian_mechanics.pyi",
    "src/fep_lean/catalogue/bodies/core_free_energy.pyi",
    "src/fep_lean/catalogue/bodies/core_information_geometry.pyi",
    "src/fep_lean/catalogue/bodies/core_thermodynamics.pyi",
    "src/fep_lean/catalogue/bodies/exponential_family_geometry.pyi",
    "src/fep_lean/catalogue/bodies/finite_sample_risk_calibration.pyi",
    "src/fep_lean/catalogue/bodies/geometric_mechanics.pyi",
    "src/fep_lean/catalogue/bodies/geometric_optimization.pyi",
    "src/fep_lean/catalogue/bodies/learning_theory.pyi",
    "src/fep_lean/catalogue/bodies/measure_bayesian_inversion.pyi",
    "src/fep_lean/catalogue/bodies/native_blanket_independence.pyi",
    "src/fep_lean/catalogue/bodies/path_thermodynamics.pyi",
    "src/fep_lean/catalogue/bodies/predictive_coding_generalized.pyi",
    "src/fep_lean/catalogue/bodies/standalone_efe_formalizations.pyi",
    "src/fep_lean/catalogue/bodies/temporal_inference.pyi",
    "src/fep_lean/catalogue/bodies/variational_duality.pyi",
    "src/fep_lean/catalogue/coverage.pyi",
    "src/fep_lean/catalogue/generation.pyi",
    "src/fep_lean/catalogue/latex.pyi",
    "src/fep_lean/catalogue/novelty.pyi",
    "src/fep_lean/catalogue/references.pyi",
    "src/fep_lean/catalogue/registry.pyi",
    "src/fep_lean/catalogue/relations.pyi",
    "src/fep_lean/catalogue/schema.pyi",
    "src/fep_lean/catalogue/semantics.pyi",
    "src/fep_lean/catalogue/theorem_maturity_projection.pyi",
    "src/fep_lean/catalogue/topics.pyi",
    "src/fep_lean/cli.pyi",
    "src/fep_lean/custody/__init__.pyi",
    "src/fep_lean/custody/apply.pyi",
    "src/fep_lean/custody/census.pyi",
    "src/fep_lean/custody/cli.pyi",
    "src/fep_lean/custody/model.pyi",
    "src/fep_lean/custody/refresh.pyi",
    "src/fep_lean/custody/verify.pyi",
    "src/fep_lean/data/__init__.pyi",
    "src/fep_lean/formal/__init__.pyi",
    "src/fep_lean/formal/declarations.pyi",
    "src/fep_lean/formal/manifest.pyi",
    "src/fep_lean/formal/projection.pyi",
    "src/fep_lean/gauss/__init__.pyi",
    "src/fep_lean/gauss/client.pyi",
    "src/fep_lean/gauss/runner.pyi",
    "src/fep_lean/lean_source.pyi",
    "src/fep_lean/llm/__init__.pyi",
    "src/fep_lean/llm/hermes.pyi",
    "src/fep_lean/methods/__init__.pyi",
    "src/fep_lean/methods/jet_control.pyi",
    "src/fep_lean/methods/model.pyi",
    "src/fep_lean/methods/probes.pyi",
    "src/fep_lean/methods/projection.pyi",
    "src/fep_lean/methods/visualization.pyi",
    "src/fep_lean/output/__init__.pyi",
    "src/fep_lean/output/browser_capture.pyi",
    "src/fep_lean/output/evidence.pyi",
    "src/fep_lean/output/figures.pyi",
    "src/fep_lean/output/formal_kernel_dashboard.pyi",
    "src/fep_lean/output/formalism_atlas.pyi",
    "src/fep_lean/output/formalism_presentation.pyi",
    "src/fep_lean/output/fsutil.pyi",
    "src/fep_lean/output/graphical_abstract.pyi",
    "src/fep_lean/output/manuscript.pyi",
    "src/fep_lean/output/provenance.pyi",
    "src/fep_lean/output/publication_metadata.pyi",
    "src/fep_lean/output/release_bundle/__init__.pyi",
    "src/fep_lean/output/release_bundle/_acceptance.pyi",
    "src/fep_lean/output/release_bundle/_assemble.pyi",
    "src/fep_lean/output/release_bundle/_browser.pyi",
    "src/fep_lean/output/release_bundle/_constants.pyi",
    "src/fep_lean/output/release_bundle/_core.pyi",
    "src/fep_lean/output/release_bundle/_identity.pyi",
    "src/fep_lean/output/release_bundle/_manuscript.pyi",
    "src/fep_lean/output/release_bundle/_prerequisites.pyi",
    "src/fep_lean/output/release_bundle/_validate.pyi",
    "src/fep_lean/output/render_fonts.pyi",
    "src/fep_lean/output/render_log.pyi",
    "src/fep_lean/output/rendering.pyi",
    "src/fep_lean/output/reporter.pyi",
    "src/fep_lean/output/svg_presentation.pyi",
    "src/fep_lean/output/svg_raster.pyi",
    "src/fep_lean/pipeline/__init__.pyi",
    "src/fep_lean/pipeline/core.pyi",
    "src/fep_lean/pipeline/orchestrator.pyi",
    "src/fep_lean/prove2me/__init__.pyi",
    "src/fep_lean/prove2me/client.pyi",
    "src/fep_lean/prove2me/config.pyi",
    "src/fep_lean/prove2me/missions.pyi",
    "src/fep_lean/verification/__init__.pyi",
    "src/fep_lean/verification/_horizon_numerical_witnesses.pyi",
    "src/fep_lean/verification/_jsonutil.pyi",
    "src/fep_lean/verification/_subprocess.pyi",
    "src/fep_lean/verification/_toolchain.pyi",
    "src/fep_lean/verification/environment.pyi",
    "src/fep_lean/verification/formalism_audit.pyi",
    "src/fep_lean/verification/gnn_artifact_proof.pyi",
    "src/fep_lean/verification/gnn_artifact_receipt.pyi",
    "src/fep_lean/verification/gnn_continuous_artifact_proof.pyi",
    "src/fep_lean/verification/gnn_julia_artifact_proof.pyi",
    "src/fep_lean/verification/horizon_acceptance.pyi",
    "src/fep_lean/verification/lean_verifier.pyi",
    "src/fep_lean/verification/numerical_witnesses.pyi",
    "src/fep_lean/verification/preflight.pyi",
    "src/fep_lean/py.typed",
    "src/fep_formal/_paths.py",
    "src/fep_formal/lean_source.py",
    "src/fep_formal/catalogue/__init__.py",
    "src/fep_formal/catalogue/bodies/__init__.py",
    "src/fep_formal/catalogue/coverage.py",
    "src/fep_formal/catalogue/generation.py",
    "src/fep_formal/catalogue/latex.py",
    "src/fep_formal/catalogue/novelty.py",
    "src/fep_formal/catalogue/references.py",
    "src/fep_formal/catalogue/relations.py",
    "src/fep_formal/catalogue/registry.py",
    "src/fep_formal/catalogue/schema.py",
    "src/fep_formal/catalogue/semantics.py",
    "src/fep_formal/catalogue/theorem_maturity_projection.py",
    "src/fep_formal/catalogue/topics.py",
    "src/fep_formal/bridge/__init__.py",
    "src/fep_formal/bridge/certificates.py",
    "src/fep_formal/bridge/cli.py",
    "src/fep_formal/bridge/custody.py",
    "src/fep_formal/bridge/operations.py",
    "src/fep_formal/cli.py",
    "src/fep_formal/custody/__init__.py",
    "src/fep_formal/custody/apply.py",
    "src/fep_formal/custody/census.py",
    "src/fep_formal/custody/cli.py",
    "src/fep_formal/custody/model.py",
    "src/fep_formal/custody/verify.py",
    "src/fep_formal/custody/refresh.py",
    "src/fep_formal/data/__init__.py",
    "src/fep_formal/formal/__init__.py",
    "src/fep_formal/formal/declarations.py",
    "src/fep_formal/formal/manifest.py",
    "src/fep_formal/formal/projection.py",
    "src/fep_formal/gauss/__init__.py",
    "src/fep_formal/gauss/client.py",
    "src/fep_formal/gauss/runner.py",
    "src/fep_formal/llm/__init__.py",
    "src/fep_formal/llm/hermes.py",
    "src/fep_formal/methods/__init__.py",
    "src/fep_formal/methods/jet_control.py",
    "src/fep_formal/methods/model.py",
    "src/fep_formal/methods/probes.py",
    "src/fep_formal/methods/projection.py",
    "src/fep_formal/methods/visualization.py",
    "src/fep_formal/output/__init__.py",
    "src/fep_formal/output/browser_capture.py",
    "src/fep_formal/output/evidence.py",
    "src/fep_formal/output/figures.py",
    "src/fep_formal/output/fsutil.py",
    "src/fep_formal/output/formal_kernel_dashboard.py",
    "src/fep_formal/output/formalism_atlas.py",
    "src/fep_formal/output/formalism_presentation.py",
    "src/fep_formal/output/graphical_abstract.py",
    "src/fep_formal/output/manuscript.py",
    "src/fep_formal/output/provenance.py",
    "src/fep_formal/output/publication_metadata.py",
    "src/fep_formal/output/rendering.py",
    "src/fep_formal/output/release_bundle/__init__.py",
    "src/fep_formal/output/release_bundle/_acceptance.py",
    "src/fep_formal/output/release_bundle/_assemble.py",
    "src/fep_formal/output/release_bundle/_browser.py",
    "src/fep_formal/output/release_bundle/_constants.py",
    "src/fep_formal/output/release_bundle/_core.py",
    "src/fep_formal/output/release_bundle/_identity.py",
    "src/fep_formal/output/release_bundle/_manuscript.py",
    "src/fep_formal/output/release_bundle/_prerequisites.py",
    "src/fep_formal/output/release_bundle/_validate.py",
    "src/fep_formal/output/render_fonts.py",
    "src/fep_formal/output/render_log.py",
    "src/fep_formal/output/reporter.py",
    "src/fep_formal/output/svg_presentation.py",
    "src/fep_formal/output/svg_raster.py",
    "src/fep_formal/pipeline/__init__.py",
    "src/fep_formal/pipeline/core.py",
    "src/fep_formal/pipeline/orchestrator.py",
    "src/fep_formal/prove2me/__init__.py",
    "src/fep_formal/prove2me/client.py",
    "src/fep_formal/prove2me/config.py",
    "src/fep_formal/prove2me/missions.py",
    "src/fep_formal/verification/__init__.py",
    "src/fep_formal/verification/_horizon_numerical_witnesses.py",
    "src/fep_formal/verification/_toolchain.py",
    "src/fep_formal/verification/_jsonutil.py",
    "src/fep_formal/verification/_subprocess.py",
    "src/fep_formal/verification/environment.py",
    "src/fep_formal/verification/formalism_audit.py",
    "src/fep_formal/verification/gnn_artifact_proof.py",
    "src/fep_formal/verification/gnn_artifact_receipt.py",
    "src/fep_formal/verification/gnn_continuous_artifact_proof.py",
    "src/fep_formal/verification/gnn_julia_artifact_proof.py",
    "src/fep_formal/verification/horizon_acceptance.py",
    "src/fep_formal/verification/lean_verifier.py",
    "src/fep_formal/verification/numerical_witnesses.py",
    "src/fep_formal/verification/preflight.py",
    *body_source_relative_paths(),
)

SOURCE_OWNER_FILES: tuple[str, ...] = (
    *SOURCE_OWNER_ROSTER,
    "lean/FepSketches/fep_all.lean",
    *(entry.lean_projection_relative_path for entry in BODY_MODULE_MANIFEST),
)

CONFIG_OWNER_FILES: tuple[str, ...] = (
    "compat/fep-lean/pyproject.toml",
    "pyproject.toml",
    "uv.lock",
    "config/catalogue_metadata.yaml",
    "config/formalism_novelty.yaml",
    "config/formalism_relations.yaml",
    "config/settings.yaml",
    "config/theorem_maturity.yaml",
    "config/topics.yaml",
    "src/fep_formal/data/topics.yaml",
    "src/fep_formal/data/catalogue_metadata.yaml",
    "src/fep_formal/data/theorem_maturity.yaml",
    "src/fep_formal/data/formalism_relations.yaml",
    "src/fep_formal/data/positioning.yaml",
    "src/fep_formal/data/ontology.yaml",
    "src/fep_formal/data/formal-exchange.json",
    "specs/openai-math-methods/positioning.yaml",
    "specs/ontology-bridge/links.yaml",
    "specs/ontology-bridge/fixtures/formal-exchange.json",
    "docs/manuscript/config.yaml",
    "lean/lean-toolchain",
    "lean/lakefile.lean",
    "lean/lake-manifest.json",
)

CATALOGUE_SOURCE_FILES: tuple[str, ...] = (
    "config/catalogue_metadata.yaml",
    "config/formalism_novelty.yaml",
    "config/theorem_maturity.yaml",
    "src/fep_formal/catalogue/registry.py",
    *body_source_relative_paths(),
)


def _deduplicated(paths: Iterable[Path]) -> tuple[Path, ...]:
    """Return paths once in deterministic lexical order."""
    return tuple(sorted(set(paths), key=lambda path: path.as_posix()))


def source_owner_paths(project_root: Path) -> tuple[Path, ...]:
    """Return every maintained executable/formal source owner for reports."""
    root = Path(project_root)
    paths = [root / relative for relative in SOURCE_OWNER_FILES]
    paths.extend(root / relative for relative in formal_resource_relative_paths())
    paths.extend(
        root / "lean" / "FepSketches" / module.resource for module in FORMAL_MODULES
    )
    return _deduplicated(paths)


def config_owner_paths(project_root: Path) -> tuple[Path, ...]:
    """Return every maintained configuration/toolchain owner for reports."""
    root = Path(project_root)
    return _deduplicated(root / relative for relative in CONFIG_OWNER_FILES)


def digest_owner_paths(project_root: Path, paths: Iterable[Path]) -> str:
    """Hash owner paths and bytes, retaining missing owners in the identity."""
    root = Path(project_root)
    digest = hashlib.sha256()
    for path in _deduplicated(Path(path) for path in paths):
        relative = path.relative_to(root).as_posix()
        digest.update(relative.encode("utf-8"))
        digest.update(b"\0")
        digest.update(path.read_bytes() if path.is_file() else b"<missing>")
        digest.update(b"\0")
    return digest.hexdigest()


def report_source_digest(project_root: Path) -> str:
    """Return the canonical executable/formal source digest."""
    root = Path(project_root)
    return digest_owner_paths(root, source_owner_paths(root))


def report_config_digest(project_root: Path) -> str:
    """Return the canonical catalogue/configuration/toolchain digest."""
    root = Path(project_root)
    return digest_owner_paths(root, config_owner_paths(root))


def catalogue_source_paths(project_root: Path) -> tuple[Path, ...]:
    """Return maintained catalog sources with body paths derived from the registry."""
    root = Path(project_root)
    return _deduplicated(root / relative for relative in CATALOGUE_SOURCE_FILES)


def catalogue_sources_digest(project_root: Path) -> str:
    """Return the exact maintained catalog-source digest."""
    root = Path(project_root)
    return digest_owner_paths(root, catalogue_source_paths(root))


def report_owner_errors(project_root: Path) -> tuple[str, ...]:
    """Return fail-closed live-owner/projection errors for report validation."""
    root = Path(project_root)
    errors: list[str] = []
    if not root.is_dir():
        return (f"project root is missing: {root}",)

    discovered_source_owners = {
        path.relative_to(root).as_posix()
        for pattern in SOURCE_OWNER_GLOBS
        for path in root.glob(pattern)
        if path.is_file()
    }
    rostered_source_owners = set(SOURCE_OWNER_ROSTER)
    for relative in sorted(discovered_source_owners - rostered_source_owners):
        errors.append(
            f"source owner is absent from manifest v{OWNER_MANIFEST_VERSION}: {relative}"
        )
    for path in (*source_owner_paths(root), *config_owner_paths(root)):
        if not path.is_file():
            errors.append(
                f"canonical report owner is missing: {path.relative_to(root)}"
            )

    try:
        from fep_formal.catalogue.generation import (
            catalogue_projection_drift,
            fep_all_projection_drift,
        )
        from fep_formal.catalogue.topics import FEPTopicCatalogue
        from fep_formal.formal import formal_aggregate_drift, formal_projection_drift
        from fep_formal.methods import package_resource_drift

        FEPTopicCatalogue.from_yaml(root / "config" / "topics.yaml")
        drift = (
            *catalogue_projection_drift(root),
            *fep_all_projection_drift(root),
            *formal_aggregate_drift(root),
            *formal_projection_drift(root),
            *package_resource_drift(root),
        )
        errors.extend(
            f"canonical projection is stale: {path.relative_to(root)}" for path in drift
        )
    except (OSError, TypeError, ValueError) as exc:
        errors.append(f"canonical report owners cannot be loaded: {exc}")
    return tuple(dict.fromkeys(errors))
