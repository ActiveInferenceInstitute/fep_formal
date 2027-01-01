"""Replay the filter results from source in the built, pinned Lake environment."""

import os
import sys
import tempfile
from importlib import import_module
from pathlib import Path

HERE = Path(__file__).resolve().parent
MARGINS = HERE.parent / "robust-policy-margins"
REPLAY = HERE.parent / "mathematical-foundations" / "replay"
EXAMPLES = (
    "ActiveSeries",
    "HiddenSeries",
    "PairedSeries",
    "RegimeForecast",
    "ContinuingSensor",
    "SensorExpansion",
    "VectorBelief",
    "ForecastChoice",
    "BeliefTable",
    "PortfolioExecution",
    "PortfolioHorizon",
    "PortfolioPanel",
    "PortfolioStream",
)
INTEGRATIONS = {
    "PortfolioEntry": ("PortfolioHorizon",),
    "PortfolioFinite": ("PortfolioHorizon",),
    "PortfolioPlan": ("PortfolioFinite", "PortfolioEntry"),
    "PortfolioReturns": ("PortfolioPanel",),
    "PortfolioRefit": ("PortfolioReturns",),
    "JointForecast": ("ForecastChoice", "VectorBelief"),
    "PriceBounds": ("ForecastChoice",),
    "PriceSolution": ("ForecastChoice", "VectorBelief"),
    "PriceCutoff": ("PriceBounds", "PriceSolution"),
    "MemorySensor": ("PriceSolution",),
    "SensorTable": ("BeliefTable", "MemorySensor", "PriceCutoff"),
    "MarketTable": ("SensorTable",),
    "MarketCalibration": ("MarketTable",),
    "MarketPackets": ("MemorySensor",),
    "MarketDelivery": ("MarketPackets",),
    "MarketParity": ("PriceCutoff",),
    "MarketLight": ("PriceCutoff",),
    "MarketIdle": ("PriceCutoff",),
    "MarketProbe": ("MarketIdle",),
    "MarketReach": ("MarketIdle",),
    "MarketCeiling": ("MarketReach",),
    "MarketApproach": ("MarketProbe", "MarketLight"),
    "MarketPhase": ("MarketParity", "MarketApproach", "MarketReach"),
    "MarketFrontier": ("MarketPhase", "MarketCeiling"),
}
MODULES = (
    "FilterBounds",
    "ActionTrace",
    "PersistentSignal",
    "MemoryLimit",
    "ExpectedGap",
    "Anytime",
    "MemoryWindow",
    "ModelError",
    "GaussianActions",
    "Planning",
    "InformationPlanning",
    "Acquisition",
    "AcquisitionLimit",
    "PairedReadings",
    "Hellinger",
    "AdaptiveStop",
)


def main() -> None:
    # Reuse the project's Lean declaration lexer and strict axiom allowlist.
    sys.path.insert(0, str(REPLAY))
    compiler = import_module("compiler")
    source = import_module("lean_source")
    if {path.stem for path in HERE.glob("*.lean")} != set(MODULES):
        raise ValueError("Review the filter study module inventory")
    examples = HERE / "examples"
    if {path.stem for path in examples.glob("*.lean")} != set(EXAMPLES):
        raise ValueError("Review the aggregate consumer inventory")
    integration = HERE / "integration"
    if {path.stem for path in integration.glob("*.lean")} != set(INTEGRATIONS):
        raise ValueError("Review the integration inventory")
    consumers_by_name: dict[str, tuple[str, ...]] = {
        name: ("FepSketches.composed",) for name in EXAMPLES
    }
    consumers_by_name.update(INTEGRATIONS)
    expected: list[str] = []
    consumers: list[str] = []
    with tempfile.TemporaryDirectory(prefix="filter-actions-") as tmp:
        build = Path(tmp)
        env = {**os.environ, "LEAN_PATH": tmp + os.pathsep + os.environ["LEAN_PATH"]}
        for name in (
            "PolicyMargins",
            "InformationMargins",
            *MODULES,
            *consumers_by_name,
        ):
            directory = HERE if name in MODULES else MARGINS
            if name in EXAMPLES:
                directory = examples
            if name in INTEGRATIONS:
                directory = integration
            path = directory / f"{name}.lean"
            parsed = source.parse(name, source.read_file(path))
            output = compiler.execute(
                [
                    "lean",
                    "-DwarningAsError=true",
                    f"--root={directory}",
                    "-o",
                    str(build / f"{name}.olean"),
                    str(path),
                ],
                Path.cwd(),
                env,
                combined=True,
            )
            if name in MODULES or name in consumers_by_name:
                if output or not parsed.declarations:
                    raise ValueError(
                        f"Unexpected compiler output or empty module {name}: {output}"
                    )
                if name in consumers_by_name:
                    if parsed.imports != consumers_by_name[name]:
                        raise ValueError(f"Unexpected public imports for {name}")
                    consumers.extend(parsed.declarations)
                expected.extend(parsed.declarations)
            else:
                compiler.parse_reports(output, parsed.declarations)
            print(f"{name}  {len(parsed.declarations)} theorems  {parsed.sha256}")
        # Ask Lean about the compiled declarations, using fully qualified names.
        audit = build / "Audit.lean"
        audit.write_text(
            "".join(f"import {name}\n" for name in (*MODULES, *consumers_by_name))
            + "".join(f"#print axioms {name}\n" for name in expected),
            encoding="utf-8",
        )
        output = compiler.execute(
            ["lean", "-DwarningAsError=true", str(audit)],
            Path.cwd(),
            env,
            combined=True,
        )
        if len(expected) != len(set(expected)):
            raise ValueError("Duplicate declaration across modules")
        reports = compiler.parse_reports(output, expected)
        print(output, end="")
        count = len(reports) - len(consumers)
        print(f"Verified {count} filter and action theorems")
        print(f"Verified {len(consumers)} aggregate consumer theorems")


if __name__ == "__main__":
    main()
