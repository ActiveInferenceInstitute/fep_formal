"""Deterministic manuscript, figure, and run-report artifacts."""

import argparse as _argparse
from importlib import import_module as _import_module
from pathlib import Path as _Path
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from fep_formal.output.evidence import (
        PublicationReadinessReport,
        SectionReport,
        StatusReport,
        build_native_lean_receipt,
        build_status_report,
        latest_claim_ready_full_report,
        report_to_json,
        validate_native_lean_receipt,
        write_native_lean_receipt,
    )
    from fep_formal.output.figures import write_all_catalogue_figures
    from fep_formal.output.formal_kernel_dashboard import (
        FormalKernelDashboard,
        build_formal_kernel_dashboard,
        formal_kernel_dashboard_drift,
        render_formal_kernel_dashboard_html,
        render_formal_kernel_dashboard_svg,
        write_formal_kernel_dashboard,
    )
    from fep_formal.output.formalism_atlas import (
        FormalismAtlas,
        atlas_projection_drift,
        build_formalism_atlas,
        render_formalism_atlas_html,
        render_formalism_atlas_svg,
        write_formalism_atlas,
    )
    from fep_formal.output.formalism_presentation import (
        NUMERICAL_EVIDENCE_BOUNDARY,
        FormalismPresentation,
        PresentationArea,
        PresentationCapability,
        PresentationFamily,
        PresentationFormalModule,
        PresentationRelation,
        PresentationTopic,
        build_formalism_presentation,
    )
    from fep_formal.output.manuscript import (
        build_lean_catalogue_markdown,
        build_manuscript_vars,
        build_typeset_equations_markdown,
        build_unified_formalism_appendix_markdown,
        manuscript_projection_drift,
        write_manuscript_vars,
        write_unified_formalism_appendix_markdown,
    )
    from fep_formal.output.release_bundle import (
        PublicationManuscript,
        ReleaseBundleError,
        ReleaseBundleValidation,
        build_numerical_witness_receipt,
        build_python_acceptance_receipt,
        build_release_bundle,
        publication_manuscript_errors,
        release_bundle_prerequisite_errors,
        render_publication_manuscript,
        validate_release_bundle,
        write_publication_manuscript,
    )
    from fep_formal.output.render_log import (
        RenderLogDefects,
        render_log_defects,
        scan_render_log,
    )
    from fep_formal.output.rendering import (
        ManuscriptRenderError,
        render_manuscript,
        unresolved_placeholders,
    )
    from fep_formal.output.reporter import (
        Reporter,
        ReportPaths,
        validate_report_receipt,
    )

__all__ = [
    "NUMERICAL_EVIDENCE_BOUNDARY",
    "FormalKernelDashboard",
    "FormalismAtlas",
    "FormalismPresentation",
    "ManuscriptRenderError",
    "PresentationArea",
    "PresentationCapability",
    "PresentationFamily",
    "PresentationFormalModule",
    "PresentationRelation",
    "PresentationTopic",
    "PublicationManuscript",
    "PublicationReadinessReport",
    "ReleaseBundleError",
    "ReleaseBundleValidation",
    "RenderLogDefects",
    "ReportPaths",
    "Reporter",
    "SectionReport",
    "StatusReport",
    "atlas_projection_drift",
    "build_formal_kernel_dashboard",
    "build_formalism_atlas",
    "build_formalism_presentation",
    "build_lean_catalogue_markdown",
    "build_manuscript_vars",
    "build_native_lean_receipt",
    "build_numerical_witness_receipt",
    "build_python_acceptance_receipt",
    "build_release_bundle",
    "build_status_report",
    "build_typeset_equations_markdown",
    "build_unified_formalism_appendix_markdown",
    "formal_kernel_dashboard_drift",
    "latest_claim_ready_full_report",
    "manuscript_projection_drift",
    "publication_manuscript_errors",
    "release_bundle_prerequisite_errors",
    "render_formal_kernel_dashboard_html",
    "render_formal_kernel_dashboard_svg",
    "render_formalism_atlas_html",
    "render_formalism_atlas_svg",
    "render_log_defects",
    "render_manuscript",
    "render_publication_manuscript",
    "report_to_json",
    "scan_render_log",
    "unresolved_placeholders",
    "validate_native_lean_receipt",
    "validate_release_bundle",
    "validate_report_receipt",
    "write_all_catalogue_figures",
    "write_formal_kernel_dashboard",
    "write_formalism_atlas",
    "write_manuscript_vars",
    "write_native_lean_receipt",
    "write_publication_manuscript",
    "write_unified_formalism_appendix_markdown",
]

_EXPORT_MODULES = {
    "PublicationReadinessReport": "evidence",
    "SectionReport": "evidence",
    "StatusReport": "evidence",
    "build_native_lean_receipt": "evidence",
    "build_status_report": "evidence",
    "latest_claim_ready_full_report": "evidence",
    "report_to_json": "evidence",
    "validate_native_lean_receipt": "evidence",
    "write_native_lean_receipt": "evidence",
    "write_all_catalogue_figures": "figures",
    "FormalKernelDashboard": "formal_kernel_dashboard",
    "build_formal_kernel_dashboard": "formal_kernel_dashboard",
    "formal_kernel_dashboard_drift": "formal_kernel_dashboard",
    "render_formal_kernel_dashboard_html": "formal_kernel_dashboard",
    "render_formal_kernel_dashboard_svg": "formal_kernel_dashboard",
    "write_formal_kernel_dashboard": "formal_kernel_dashboard",
    "FormalismAtlas": "formalism_atlas",
    "atlas_projection_drift": "formalism_atlas",
    "build_formalism_atlas": "formalism_atlas",
    "render_formalism_atlas_html": "formalism_atlas",
    "render_formalism_atlas_svg": "formalism_atlas",
    "write_formalism_atlas": "formalism_atlas",
    "NUMERICAL_EVIDENCE_BOUNDARY": "formalism_presentation",
    "FormalismPresentation": "formalism_presentation",
    "PresentationArea": "formalism_presentation",
    "PresentationCapability": "formalism_presentation",
    "PresentationFamily": "formalism_presentation",
    "PresentationFormalModule": "formalism_presentation",
    "PresentationRelation": "formalism_presentation",
    "PresentationTopic": "formalism_presentation",
    "build_formalism_presentation": "formalism_presentation",
    "build_lean_catalogue_markdown": "manuscript",
    "build_manuscript_vars": "manuscript",
    "build_typeset_equations_markdown": "manuscript",
    "build_unified_formalism_appendix_markdown": "manuscript",
    "manuscript_projection_drift": "manuscript",
    "write_manuscript_vars": "manuscript",
    "write_unified_formalism_appendix_markdown": "manuscript",
    "PublicationManuscript": "release_bundle",
    "ReleaseBundleError": "release_bundle",
    "ReleaseBundleValidation": "release_bundle",
    "build_numerical_witness_receipt": "release_bundle",
    "build_python_acceptance_receipt": "release_bundle",
    "build_release_bundle": "release_bundle",
    "publication_manuscript_errors": "release_bundle",
    "release_bundle_prerequisite_errors": "release_bundle",
    "render_publication_manuscript": "release_bundle",
    "validate_release_bundle": "release_bundle",
    "write_publication_manuscript": "release_bundle",
    "RenderLogDefects": "render_log",
    "render_log_defects": "render_log",
    "scan_render_log": "render_log",
    "ManuscriptRenderError": "rendering",
    "render_manuscript": "rendering",
    "unresolved_placeholders": "rendering",
    "Reporter": "reporter",
    "ReportPaths": "reporter",
    "validate_report_receipt": "reporter",
}


def __getattr__(name: str) -> Any:
    try:
        module = _EXPORT_MODULES[name]
    except KeyError:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}") from None
    value = getattr(_import_module(f".{module}", __name__), name)
    globals()[name] = value
    return value


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))


def _add_capture_arguments(parser: _argparse.ArgumentParser) -> None:
    """Register the publication capture command arguments."""
    parser.add_argument("--template", type=_Path, required=True)
    parser.add_argument("--journal", type=_Path)
    parser.add_argument(
        "--plan",
        action="store_true",
        help="print the fixed stage policy without running tools",
    )
    parser.add_argument(
        "--resume",
        action="store_true",
        help="revalidate and resume an existing journal",
    )
    parser.add_argument("--source-date-epoch", type=int, default=0)
    parser.add_argument("--timeout", type=float, default=21600)
