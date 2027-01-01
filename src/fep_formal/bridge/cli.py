"""Thin argparse adapter for explicit bridge operations."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from fep_formal._paths import _emit_failure
from fep_formal.bridge import operations
from fep_formal.bridge.custody import write_json


def add_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument(
        "operation",
        choices=(
            "ontology",
            "status",
            "pin",
            "emit",
            "certify",
            "verify-certificate",
            "verify-document",
            "audit-semantic",
        ),
    )
    parser.add_argument(
        "--gnn-root",
        type=Path,
        help="explicit GNN checkout (optional owner check for ontology, otherwise required)",
    )
    parser.add_argument(
        "--ontology-root", type=Path, help="ontology: compare ontology export owners"
    )
    parser.add_argument(
        "--trace",
        action="store_true",
        help="ontology: join methods and crosswalk reviews with exact source statements",
    )
    lookup = parser.add_mutually_exclusive_group()
    lookup.add_argument("--symbol", help="ontology: exact qualified Lean theorem")
    lookup.add_argument("--term-id", help="ontology: exact canonical term ID")
    lookup.add_argument("--label", help="ontology: exact GNN annotation label")
    parser.add_argument("--model", choices=("finite", "continuous"))
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument(
        "--check", action="store_true", help="check emitted bytes without writes"
    )
    modes.add_argument(
        "--refresh-digests",
        action="store_true",
        help="rewrite only permitted Signature custody fields",
    )
    parser.add_argument(
        "--results",
        type=Path,
        help="explicit result JSON; audit-semantic accepts a self-contained GNN v2 witness",
    )
    parser.add_argument(
        "--receipt",
        type=Path,
        help="explicit certificate output/input; omitted certify is read-only",
    )
    parser.add_argument(
        "--document",
        type=Path,
        help="emitted GNN document for verify-document (md or lean)",
    )
    parser.add_argument(
        "--fail-on-warnings",
        action="store_true",
        help="verify-document: treat warnings as failures (fail-closed)",
    )


def run_ontology(root: Path | None, args: argparse.Namespace) -> int:
    """Run the portable operation without requiring a source checkout."""
    if any(
        (
            args.model is not None,
            args.results,
            args.receipt,
            args.document,
            args.check,
            args.refresh_digests,
            args.fail_on_warnings,
        )
    ):
        return _emit_failure("ontology accepts only lookup selectors and owner roots")
    try:
        query = (
            operations.ontology_trace if args.trace else operations.ontology_bindings
        )
        result = query(
            symbol=args.symbol,
            term_id=args.term_id,
            label=args.label,
            ontology_root=args.ontology_root,
            gnn_root=args.gnn_root,
            project_root=root,
        )
    except (ValueError, OSError) as exc:
        return _emit_failure(str(exc))
    print(json.dumps({"status": "ok", **result}, indent=2, ensure_ascii=False))
    return 0


def run(root: Path, args: argparse.Namespace) -> int:
    try:
        if args.operation != "emit" and (args.check or args.refresh_digests):
            raise ValueError("--check and --refresh-digests apply only to emit")
        if args.operation == "ontology":
            return run_ontology(root, args)
        if args.trace or any(
            value is not None
            for value in (args.ontology_root, args.symbol, args.term_id, args.label)
        ):
            raise ValueError(
                "ontology selectors and --ontology-root require bridge ontology"
            )
        if args.gnn_root is None:
            raise ValueError("--gnn-root is required for this operation")
        model = args.model or "finite"
        gnn = args.gnn_root.resolve()
        if args.operation == "status":
            result = operations.status(root, gnn)
        elif args.operation == "pin":
            if args.check or args.refresh_digests:
                raise ValueError("pin is an explicit mutation; use status to check")
            operations.pin_sources(root, gnn)
            result = {
                "status": "ok",
                "pin": operations.PIN,
                "note": "source custody only; existing receipts are not promoted",
            }
        elif args.operation == "emit":
            ok = operations.emit(
                root, gnn, model, check=args.check, refresh=args.refresh_digests
            )
            result = {
                "status": "ok" if ok else "error",
                "model": model,
                "read_only": args.check,
            }
        elif args.operation == "certify":
            if args.results is None:
                raise ValueError("certify requires --results")
            inputs = (*operations._bridge_input_paths(root, gnn), args.results)
            if args.receipt is not None:
                operations._require_distinct_outputs(
                    (args.receipt, args.receipt.with_suffix(".md")), inputs
                )
            receipt = operations.certificate_receipt(root, gnn, args.results)
            if args.receipt is not None:
                operations.emit_certificate(args.receipt, receipt, inputs=inputs)
            result = {
                "status": "ok" if receipt["all_certificates_pass"] else "error",
                "receipt": receipt,
            }
        elif args.operation == "verify-certificate":
            if args.receipt is None:
                raise ValueError("verify-certificate requires --receipt")
            errors = operations.validate_certificate(
                root, gnn, operations.read_object(args.receipt)
            )
            result = {"status": "error" if errors else "ok", "errors": errors}
        elif args.operation == "audit-semantic":
            if args.results is None:
                raise ValueError("audit-semantic requires --results")
            if args.receipt is not None:
                operations._require_distinct_outputs(
                    (args.receipt,),
                    (*operations._bridge_input_paths(root, gnn), args.results),
                )
            receipt = operations.semantic_witness_audit(root, gnn, args.results)
            if args.receipt is not None:
                write_json(args.receipt, receipt)
            result = {
                "status": "ok" if receipt["status"] == "passed" else "error",
                "receipt": receipt,
            }
        else:
            if args.document is None:
                raise ValueError("verify-document requires --document")
            receipt = operations.verify_document(
                root,
                gnn,
                args.document,
                model=model,
                receipt=args.receipt,
                fail_on_warnings=args.fail_on_warnings,
            )
            result = {"status": receipt["status"], "receipt": receipt}
        if result["status"] != "ok":
            return _emit_failure("bridge operation refused", result=result)
        print(json.dumps(result, indent=2, allow_nan=False))
        return 0 if result["status"] == "ok" else 1
    except (
        OSError,
        ImportError,
        ValueError,
        KeyError,
        TypeError,
        RecursionError,
        OverflowError,
    ) as exc:
        return _emit_failure(str(exc))
