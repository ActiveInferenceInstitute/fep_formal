"""Single canonical command-line interface for fep_formal."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from collections.abc import Callable, Sequence
from contextlib import nullcontext
from dataclasses import asdict
from fractions import Fraction
from importlib import import_module as _import_module
from pathlib import Path
from typing import Any

from fep_formal._paths import (
    FepFormalError,
    _display,
    _emit_failure,
    explicit_project_root,
    project_root,
    project_root_context,
    project_root_errors,
    resolve_environment,
)
from fep_formal.bridge import operations
from fep_formal.catalogue.generation import check_or_write
from fep_formal.catalogue.topics import FEPTopicCatalogue
from fep_formal.output import _add_capture_arguments
from fep_formal.output.evidence import (
    NATIVE_RECEIPT,
    RENDER_RECEIPT,
    PublicationReadinessReport,
    SectionReport,
    StatusReport,
    bridge_pin_section,
    build_status_report,
    catalogue_products_section,
    native_receipt_section,
    render_receipt_section,
    report_to_json,
)
from fep_formal.verification.environment import _configure_logging
from fep_formal.verification.environment import setup_workspace as _setup
from fep_formal.verification.lean_verifier import LeanVerifier, verify_catalogue
from fep_formal.verification.lean_verifier import (
    add_cli_arguments as add_verify_arguments,
)
from fep_formal.verification.preflight import run_preflight

__all__ = [
    "NATIVE_RECEIPT",
    "RENDER_RECEIPT",
    "SOURCE_PIN",
    "FEPTopicCatalogue",
    "LeanVerifier",
    "PublicationReadinessReport",
    "SectionReport",
    "StatusReport",
    "bridge_pin_section",
    "build_parser",
    "build_status_report",
    "catalogue_products_section",
    "main",
    "native_receipt_section",
    "render_receipt_section",
    "report_to_json",
]


_DEFERRED_IMPORTS = {
    "atlas_projection_drift": "output.formalism_atlas",
    "formal_kernel_dashboard_drift": "output.formal_kernel_dashboard",
    "run_pipeline": "pipeline.orchestrator",
    "run_single_topic": "pipeline.orchestrator",
    "write_formal_kernel_dashboard": "output.formal_kernel_dashboard",
    "write_formalism_atlas": "output.formalism_atlas",
}


def _command_binding(name: str) -> Any:
    # Dispatch honors the same CLI attributes that callers can inspect or replace.
    if name in globals():
        return globals()[name]
    if name == "release_bundle":
        value = _import_module("fep_formal.output.release_bundle")
    elif name in _DEFERRED_IMPORTS:
        module = _import_module(f"fep_formal.{_DEFERRED_IMPORTS[name]}")
        value = getattr(module, name)
    else:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    globals()[name] = value
    return value


def __getattr__(name: str) -> Any:
    return _command_binding(name)


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(_DEFERRED_IMPORTS) | {"release_bundle"})


def _print_result(result: object) -> int:
    payload = result.as_dict() if hasattr(result, "as_dict") else result
    if not getattr(result, "complete", False):
        reason = payload.get("failure_reason") if isinstance(payload, dict) else None
        return _emit_failure(str(reason or "workflow is incomplete"), result=payload)
    print(json.dumps(payload, indent=2, default=str))
    return 0


def _atlas(root: Path, *, check: bool) -> int:
    """Write or fail-closed drift-check the formalism atlas projection."""
    return check_or_write(
        root,
        _command_binding("atlas_projection_drift"),
        _command_binding("write_formalism_atlas"),
        "formalism atlas projections are current",
        check=check,
        failure_emitter=_emit_failure,
    )


def _dashboard(root: Path, *, check: bool) -> int:
    """Write or fail-closed drift-check the formal-kernel dashboard."""
    return check_or_write(
        root,
        _command_binding("formal_kernel_dashboard_drift"),
        _command_binding("write_formal_kernel_dashboard"),
        "formal-kernel dashboard projections are current",
        check=check,
        failure_emitter=_emit_failure,
    )


def _verify(
    root: Path,
    topic_ids: list[str] | None,
    area: str | None,
    *,
    receipt_path: Path | None = None,
    fail_on_warnings: bool = True,
) -> int:
    outcome = verify_catalogue(
        root,
        topic_ids,
        area,
        receipt_path=receipt_path,
        fail_on_warnings=fail_on_warnings,
    )
    return outcome.emit_cli()


SOURCE_PIN = Path(operations.PIN)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="fep-formal",
        description="Strict FEP Lean catalog and verification pipeline",
    )
    parser.add_argument(
        "--project-root",
        type=Path,
        default=None,
        help="source checkout containing config/, lean/, manuscript/, and src/",
    )
    parser.add_argument("--verbose", action="store_true")
    sub = parser.add_subparsers(dest="command", required=True)
    methods = sub.add_parser(
        "methods", help="portable offline mathematical positioning and visual analysis"
    )
    methods_sub = methods.add_subparsers(dest="methods_operation", required=True)
    inspect = methods_sub.add_parser(
        "inspect", help="read exact topic or authored family contracts"
    )
    selection = inspect.add_mutually_exclusive_group()
    selection.add_argument("--topic")
    selection.add_argument("--family")
    neighbors = methods_sub.add_parser(
        "neighbors", help="read editorial incidence comparison candidates"
    )
    neighbors.add_argument("family")
    neighbors.add_argument("--limit", type=int, default=3)
    probe = methods_sub.add_parser(
        "probe", help="evaluate deterministic non-proof boundary probes"
    )
    probe.add_argument("name", nargs="?")
    gibbs = methods_sub.add_parser(
        "gibbs", help="evaluate finite Gibbs duality with numerical support diagnostics"
    )
    gibbs.add_argument(
        "--candidate", required=True, help="candidate law as a JSON array"
    )
    gibbs.add_argument(
        "--reference", required=True, help="reference law as a JSON array"
    )
    gibbs.add_argument(
        "--potential", required=True, help="finite potential as a JSON array"
    )
    map_value = methods_sub.add_parser(
        "map-value", help="calculate the exact gain in MAP classification accuracy"
    )
    decision_value = methods_sub.add_parser(
        "decision-value", help="calculate the exact reduction in expected decision loss"
    )
    for command in (map_value, decision_value):
        command.add_argument(
            "--counts",
            required=True,
            help="joint counts as a JSON matrix (rows are observations, columns are classes)",
        )
    decision_value.add_argument(
        "--losses",
        required=True,
        help="nonnegative integer losses as a JSON matrix (rows are classes, columns are actions)",
    )
    signal = decision_value.add_mutually_exclusive_group()
    signal.add_argument(
        "--groups",
        help="one nonnegative integer group label per observation, as a JSON array",
    )
    signal.add_argument(
        "--channel",
        help="integer channel tickets as a JSON matrix (observations by outputs, equal positive row sums)",
    )
    garbling = methods_sub.add_parser(
        "check-garbling",
        help="check whether a supplied postprocessor reproduces a target channel",
    )
    search = methods_sub.add_parser(
        "find-garbling", help="find an exact postprocessor or a separating payoff table"
    )
    deficiency = methods_sub.add_parser(
        "channel-deficiency",
        help="compute the exact worst-input error of optimal simulation",
    )
    deficiency.add_argument(
        "--bounds",
        action="store_true",
        help="return a certified interval even when the pivot budget expires",
    )
    deficiency.add_argument(
        "--certificate",
        action="store_true",
        help="emit a standalone v1 certificate as JSON",
    )
    for command in (garbling, search, deficiency):
        command.add_argument(
            "--source",
            required=True,
            help="input by source-output ticket matrix as JSON",
        )
        command.add_argument(
            "--target",
            required=True,
            help="input by target-output ticket matrix as JSON",
        )
    for command in (search, deficiency):
        command.add_argument(
            "--max-pivots",
            type=int,
            help="optional simplex pivot limit (default: unlimited)",
        )
    garbling.add_argument(
        "--postprocessor",
        required=True,
        help="source-output by target-output ticket matrix as JSON",
    )
    analysis = methods_sub.add_parser(
        "analyze", help="read source-grounded Lean statement and maintained prose"
    )
    analysis.add_argument("topic")
    theorem = methods_sub.add_parser(
        "theorem", help="inspect one exact qualified Lean declaration contract"
    )
    theorem.add_argument("qualified_name")
    ontology = methods_sub.add_parser(
        "ontology",
        help="look up reviewed links from ontology terms to finite Lean results",
    )
    query = ontology.add_mutually_exclusive_group()
    query.add_argument(
        "selector",
        nargs="?",
        help="exact term ID, topic ID, qualified theorem or reviewed GNN spelling",
    )
    query.add_argument(
        "--example",
        metavar="NAME",
        help="replay a named finite case with exact probabilities and log products",
    )
    methods_sub.add_parser(
        "embedding", help="inspect interpretable FEP/OpenAI corpus coordinates"
    )
    for operation in ("export", "check"):
        export = methods_sub.add_parser(
            operation,
            help="write visual methods artifacts"
            if operation == "export"
            else "read-only artifact and resource freshness check",
        )
        export.add_argument(
            "--output-root", type=Path, default=Path("output/mathematical-methods")
        )
    from fep_formal.bridge.cli import add_arguments

    add_arguments(sub.add_parser("bridge", help="source-bound GNN bridge operations"))

    from fep_formal.custody.cli import add_arguments

    add_arguments(
        sub.add_parser("custody", help="H2.7 evidence-custody census and apply")
    )
    sub.add_parser("setup", help="explicitly acquire/build the pinned Lean workspace")
    sub.add_parser("preflight", help="run read-only full-mode capability checks")
    verify = sub.add_parser("verify", help="compile catalog sketches with Lean only")
    add_verify_arguments(verify)
    catalogue = sub.add_parser(
        "catalogue", help="generate deterministic offline catalog artifacts"
    )
    catalogue.add_argument("--area")
    catalogue.add_argument("--topic", action="append", dest="topics")
    atlas = sub.add_parser(
        "atlas", help="generate the offline formalism composition atlas"
    )
    atlas.add_argument(
        "--check", action="store_true", help="fail if atlas projections are stale"
    )
    dashboard = sub.add_parser(
        "dashboard", help="generate the offline formal-kernel validation dashboard"
    )
    dashboard.add_argument(
        "--check", action="store_true", help="fail if dashboard projections are stale"
    )
    run = sub.add_parser("run", help="run full Hermes, Lean, and SQLite verification")
    run.add_argument("--area")
    run.add_argument("--topic", action="append", dest="topics")
    run.add_argument(
        "--workflow", choices=("verify", "draft", "prove", "review"), default="verify"
    )
    topic = sub.add_parser("topic", help="verify one exact topic")
    topic.add_argument("topic_id")
    topic.add_argument(
        "--workflow", choices=("verify", "draft", "prove", "review"), default="verify"
    )
    sub.add_parser("report", help="run catalog mode and emit a complete report")
    status = sub.add_parser(
        "status",
        help=(
            "read-only evidence-currency report composing existing checks; "
            "exit 0 means the report composed, not that evidence is current"
        ),
    )
    status.add_argument(
        "--gnn-root",
        type=Path,
        default=None,
        help=(
            "explicit GNN checkout for full source-pin comparison; omit to "
            "report pin presence and the fep_formal side only"
        ),
    )
    capture = sub.add_parser(
        "publication-capture",
        help="explicit bounded local publication evidence capture and resume",
    )
    _add_capture_arguments(capture)
    return parser


def _print_methods_result(
    version: str, origin: str, boundary: str, result: object
) -> int:
    print(
        json.dumps(
            {
                "status": "ok",
                "package_version": version,
                "source_origin": origin,
                "evidence_boundary": boundary,
                "result": result,
            },
            indent=2,
            allow_nan=False,
        )
    )
    return 0


def _gibbs_float(token: str) -> float:
    """Reject lost input support while the JSON significand is still available."""
    number = float(token)
    # Exponent digits do not make a literal zero such as -0.0e-400 nonzero.
    if number == 0.0 and token.lower().partition("e")[0].strip("-0."):
        raise ValueError("nonzero Gibbs input underflows to zero in binary64")
    return number


def _fraction_result(value: Fraction) -> dict[str, int]:
    return {"numerator": value.numerator, "denominator": value.denominator}


def _decision_value_result(args: argparse.Namespace) -> tuple[str, dict[str, Any]]:
    from fep_formal.methods import (
        finite_channel_decision_value,
        finite_decision_value,
        finite_grouped_decision_value,
        finite_map_value,
    )

    counts = json.loads(args.counts)
    if args.methods_operation == "map-value":
        mapped = finite_map_value(counts)
        return (
            "Exact classification accuracy for the supplied counts under zero-one loss.",
            {**asdict(mapped), "gain": _fraction_result(mapped.gain)},
        )

    losses = json.loads(args.losses)
    if args.channel is not None:
        channel = finite_channel_decision_value(
            counts, losses, json.loads(args.channel)
        )
        return (
            "Exact expected loss when the reported output depends only on the observation row.",
            {
                **asdict(channel),
                "channel_risk": _fraction_result(channel.channel_risk),
                "channel_gain": _fraction_result(channel.channel_gain),
                "refinement_gain": _fraction_result(channel.refinement_gain),
                "gain": _fraction_result(channel.gain),
            },
        )
    if args.groups is not None:
        grouped = finite_grouped_decision_value(counts, losses, json.loads(args.groups))
        return (
            "Exact loss reduction from observing the group and then the individual row.",
            {
                **asdict(grouped),
                "group_gain": _fraction_result(grouped.group_gain),
                "refinement_gain": _fraction_result(grouped.refinement_gain),
                "gain": _fraction_result(grouped.gain),
            },
        )
    decision = finite_decision_value(counts, losses)
    return (
        "Exact expected loss for the supplied joint counts and action losses.",
        {**asdict(decision), "gain": _fraction_result(decision.gain)},
    )


def _methods(args: argparse.Namespace, root: Path | None) -> int:
    """Portable methods branch; no checkout is required for installed resources."""
    from fep_formal import __version__
    from fep_formal.methods import (
        ChannelDeficiencyCertificate,
        ChannelDeficiencyIntervalCertificate,
        analyze_topic,
        build_mathematical_positioning,
        channel_deficiency,
        channel_deficiency_bounds,
        check_channel_garbling,
        cross_corpus_embedding,
        evaluate_boundary_probes,
        export_mathematical_positioning,
        find_channel_garbling,
        gibbs_duality_diagnostics,
        inspect_family,
        inspect_ontology,
        inspect_theorem,
        inspect_topic,
        mathematical_positioning_drift,
        package_resource_drift,
        positioning_neighbors,
    )

    try:
        if args.methods_operation == "gibbs":
            diagnostic = gibbs_duality_diagnostics(
                json.loads(args.candidate, parse_float=_gibbs_float),
                json.loads(args.reference, parse_float=_gibbs_float),
                json.loads(args.potential, parse_float=_gibbs_float),
            )
            return _print_methods_result(
                __version__,
                "numerical-input",
                diagnostic["evidence_boundary"],
                diagnostic,
            )
        if args.methods_operation == "channel-deficiency":
            source = json.loads(args.source)
            target = json.loads(args.target)
            if args.bounds:
                bounds = channel_deficiency_bounds(
                    source, target, max_pivots=args.max_pivots
                )
                if args.certificate:
                    interval = ChannelDeficiencyIntervalCertificate(
                        tuple(map(tuple, source)),
                        tuple(map(tuple, target)),
                        bounds.postprocessor,
                        bounds.payoffs,
                        bounds.lower_bound,
                        bounds.upper_bound,
                    )
                    sys.stdout.write(interval.to_json())
                    return 0
                return _print_methods_result(
                    __version__,
                    "numerical-input",
                    "Certified bounds on the minimum worst-input total variation distance.",
                    {
                        **asdict(bounds),
                        "row_distances": [
                            _fraction_result(d) for d in bounds.row_distances
                        ],
                        "lower_bound": _fraction_result(bounds.lower_bound),
                        "upper_bound": _fraction_result(bounds.upper_bound),
                        "is_optimal": bounds.is_optimal,
                    },
                )
            optimum = channel_deficiency(source, target, max_pivots=args.max_pivots)
            if args.certificate:
                certificate = ChannelDeficiencyCertificate(
                    tuple(map(tuple, source)),
                    tuple(map(tuple, target)),
                    optimum.postprocessor,
                    optimum.payoffs,
                    optimum.distance,
                )
                sys.stdout.write(certificate.to_json())
                return 0
            return _print_methods_result(
                __version__,
                "numerical-input",
                "Exact minimum worst-input total variation distance for this source and target.",
                {**asdict(optimum), "distance": _fraction_result(optimum.distance)},
            )
        if args.methods_operation == "find-garbling":
            search = find_channel_garbling(
                json.loads(args.source),
                json.loads(args.target),
                max_pivots=args.max_pivots,
            )
            report = asdict(search)
            separation = search.separation
            if separation is not None:
                report["separation"] = {
                    "payoffs": separation.payoffs,
                    "target_score": _fraction_result(separation.target_score),
                    "source_bound": _fraction_result(separation.source_bound),
                    "separates": separation.separates,
                }
            return _print_methods_result(
                __version__,
                "numerical-input",
                "Exact postprocessing feasibility for these two finite channels.",
                report,
            )
        if args.methods_operation == "check-garbling":
            witness = check_channel_garbling(
                json.loads(args.source),
                json.loads(args.target),
                json.loads(args.postprocessor),
            )
            report = asdict(witness)
            mismatch = witness.first_mismatch
            if mismatch is not None:
                report["first_mismatch"] = {
                    **asdict(mismatch),
                    "expected": _fraction_result(mismatch.expected),
                    "simulated": _fraction_result(mismatch.simulated),
                }
            return _print_methods_result(
                __version__,
                "numerical-input",
                "Exact entrywise comparison of the target with this proposed postprocessing.",
                report,
            )
        if args.methods_operation in {"map-value", "decision-value"}:
            boundary, decision = _decision_value_result(args)
            return _print_methods_result(
                __version__, "numerical-input", boundary, decision
            )
        if root is not None and args.methods_operation == "check":
            resources = package_resource_drift(root)
            if resources:
                raise ValueError(
                    "generated methods resource drift: "
                    + ", ".join(_display(root, path) for path in resources)
                )
        model = build_mathematical_positioning(root)
        data = model.as_dict()
        payload: Any
        if args.methods_operation == "inspect":
            payload = (
                inspect_topic(model, args.topic)
                if args.topic
                else inspect_family(model, args.family)
                if args.family
                else data["counts"]
            )
        elif args.methods_operation == "neighbors":
            payload = positioning_neighbors(model, args.family, args.limit)
        elif args.methods_operation == "analyze":
            payload = analyze_topic(model, args.topic)
        elif args.methods_operation == "theorem":
            payload = inspect_theorem(model, args.qualified_name)
        elif args.methods_operation == "ontology":
            payload = inspect_ontology(model, args.selector, example=args.example)
        elif args.methods_operation == "embedding":
            payload = cross_corpus_embedding(model)
        elif args.methods_operation == "probe":
            probes = evaluate_boundary_probes()
            payload = [
                probe
                for probe in probes
                if args.name is None or probe["id"] == args.name
            ]
            if not payload:
                raise ValueError(f"unknown numerical probe: {args.name}")
        elif args.methods_operation == "export":
            payload = {
                "artifacts": [
                    str(path)
                    for path in export_mathematical_positioning(model, args.output_root)
                ]
            }
        else:
            drift = mathematical_positioning_drift(model, args.output_root)
            if drift:
                raise ValueError(
                    "methods artifact drift: " + ", ".join(str(path) for path in drift)
                )
            payload = {"fresh": True}
        return _print_methods_result(
            data["package_version"],
            model.origin.value,
            data["evidence_boundary"],
            payload,
        )
    except (OSError, ValueError) as exc:
        return _emit_failure(str(exc))


def _preflight(root: Path) -> int:
    return run_preflight(root=root)


def _status(root: Path, gnn_root: Path | None) -> int:
    print(report_to_json(build_status_report(root, gnn_root)))
    return 0


def _publication_capture(
    args: argparse.Namespace, root: Path, parser: argparse.ArgumentParser
) -> int:
    if args.plan and args.resume:
        parser.error("--plan and --resume are mutually exclusive")
    if not args.plan and args.journal is None:
        parser.error("publication-capture requires --journal unless --plan is used")
    release_bundle = _command_binding("release_bundle")
    try:
        plan = release_bundle.plan_publication_capture(
            root,
            template_root=args.template,
            source_date_epoch=args.source_date_epoch,
            timeout_s=args.timeout,
        )
        if args.plan:
            print(json.dumps(plan.record(), indent=2))
            return 0
        capture_result = release_bundle.run_publication_capture(
            plan, args.journal, resume=args.resume
        )
    except (OSError, release_bundle.ReleaseBundleError) as exc:
        return _emit_failure(str(exc), complete=False)
    if not capture_result.complete:
        return _emit_failure(
            "publication capture incomplete", result=capture_result.as_dict()
        )
    print(json.dumps(capture_result.as_dict(), indent=2))
    return 0


def _dispatch_command(
    args: argparse.Namespace, root: Path, parser: argparse.ArgumentParser
) -> int:
    from fep_formal.bridge.cli import run as run_bridge
    from fep_formal.custody.cli import run as run_custody

    handlers: dict[str, Callable[[], int]] = {
        "setup": lambda: _setup(
            root, failure_emitter=_emit_failure, progress_stream=sys.stderr
        ),
        "bridge": lambda: run_bridge(root, args),
        "custody": lambda: run_custody(root, args),
        "verify": lambda: _verify(
            root,
            args.topics,
            args.area,
            receipt_path=args.receipt,
            fail_on_warnings=args.fail_on_warnings,
        ),
        "catalogue": lambda: _print_result(
            _command_binding("run_pipeline")(
                mode="catalogue", area_filter=args.area, topic_filter=args.topics
            )
        ),
        "atlas": lambda: _atlas(root, check=args.check),
        "dashboard": lambda: _dashboard(root, check=args.check),
        "run": lambda: _print_result(
            _command_binding("run_pipeline")(
                mode="full",
                area_filter=args.area,
                topic_filter=args.topics,
                workflow=args.workflow,
            )
        ),
        "topic": lambda: _print_result(
            _command_binding("run_single_topic")(
                args.topic_id, mode="full", workflow=args.workflow
            )
        ),
        "report": lambda: _print_result(
            _command_binding("run_pipeline")(mode="catalogue")
        ),
        "preflight": lambda: _preflight(root),
        "status": lambda: _status(root, args.gnn_root),
        "publication-capture": lambda: _publication_capture(args, root, parser),
    }
    handler = handlers.get(args.command)
    if handler is None:
        parser.error(f"unsupported command: {args.command}")
        return 2
    return handler()


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if (
        args.command == "bridge"
        and args.operation != "ontology"
        and args.gnn_root is None
    ):
        parser.error("--gnn-root is required for this bridge operation")
    _configure_logging(
        args.verbose or resolve_environment("FEP_FORMAL_VERIFY_VERBOSE") == "1"
    )
    try:
        with (
            project_root_context(args.project_root)
            if args.project_root is not None
            else nullcontext()
        ):
            root = project_root()
            explicit_root = explicit_project_root()
            if args.command == "methods" or (
                args.command == "bridge" and args.operation == "ontology"
            ):
                selected = (
                    root
                    if args.project_root is not None
                    or explicit_root
                    or (not project_root_errors(root))
                    else None
                )
                if args.command == "bridge":
                    from fep_formal.bridge.cli import run_ontology

                    return run_ontology(selected, args)
                return _methods(args, selected)
            missing = project_root_errors(root)
            if missing:
                return _emit_failure(
                    "substantive fep-formal commands require a source checkout; pass --project-root /path/to/fep_formal. Missing: "
                    + ", ".join(missing),
                    indent=2,
                    complete=False,
                    project_root=str(root),
                )
            return _dispatch_command(args, root, parser)
    except (FepFormalError, OSError, ValueError, subprocess.SubprocessError) as exc:
        return _emit_failure(str(exc))


def legacy_main() -> int:
    """Run the deprecated console alias without altering stdout or exit status."""
    import warnings

    warnings.warn(
        "fep-lean is deprecated; use fep-formal instead. "
        "Compatibility is retained throughout the 2.x release line.",
        FutureWarning,
        stacklevel=2,
    )
    return main()


if __name__ == "__main__":
    raise SystemExit(main())
