"""Keep the live W2 pointer distinct from the historical Q7 qualification."""

from __future__ import annotations

import hashlib
import os
from pathlib import Path

from fep_formal.bridge import operations

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT / operations.PIN
Q7 = ROOT / "specs/gnn-bridge-q7-continuous-ou-proof"


def test_maintained_guides_link_the_owner_record_and_pinned_gnn_revision() -> None:
    pin = operations.read_object(PIN)
    pointer = ROOT / ".github/GNN.md"
    assert f"/commit/{pin['gnn']['commit']})" in pointer.read_text(encoding="utf-8")
    for guide in (
        pointer,
        ROOT / "docs/design/gnn-bridge/README.md",
        ROOT / "docs/publication/release.md",
    ):
        relative = Path(os.path.relpath(PIN, guide.parent)).as_posix()
        assert f"]({relative})" in guide.read_text(encoding="utf-8")


def test_working_q7_fixture_has_its_own_source_pair() -> None:
    raw = (Q7 / "fixtures/FepLeanContinuousOU.md").read_bytes()
    fixture = raw.decode("utf-8")
    record = operations.read_object(Q7 / "render_provenance.json")
    assert hashlib.sha256(raw).hexdigest() == record["input"]["sha256"]
    signature = dict(
        line.split(": ", 1)
        for line in fixture.split("## Signature\n", 1)[1].splitlines()
        if line.startswith(("source_commit: ", "pipeline_commit: "))
    )
    guide = (Q7 / "README.md").read_text(encoding="utf-8")
    current = guide.split("## Working source pair", 1)[1].split("\n## ", 1)[0]
    assert signature["source_commit"] in current
    assert signature["pipeline_commit"] in current


def test_historical_q7_run_stays_with_the_retained_source_pair() -> None:
    renewal = (
        (Q7 / "README.md")
        .read_text(encoding="utf-8")
        .split("## Rewritten history renewal (2026-12-25)", 1)[1]
        .split("\n## ", 1)[0]
    )
    # The historical run keeps its actual inputs when the working fixture changes.
    assert "0e32b259fee25c537d9a9d9d49ad995cee2163a8" in renewal
    assert "16188499178b1c6249eb16315900a8961108b850" in renewal
    run = "51875888436"
    assert f"/actions/runs/{run}" in renewal
    changelog = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    assert run not in changelog.split("\n## ", 1)[0]
    assert run in changelog.split("## 2.5.0 ", 1)[1].split("\n## ", 1)[0]
