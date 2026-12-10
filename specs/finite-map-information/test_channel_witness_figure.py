"""Reproduce the comparison figure and exercise its exact offline controls."""

import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from xml.etree import ElementTree

from fep_formal.output import browser_capture as chrome

HERE = Path(__file__).resolve().parent


def test_witness_assets_reproduce_and_detect_drift(tmp_path):
    generator = [sys.executable, str(HERE / "render_channel_witness.py")]
    subprocess.run([*generator, "--check"], check=True)
    subprocess.run([*generator, "--output-dir", str(tmp_path)], check=True)
    for filename in (
        "channel-witness.html",
        "channel-witness.svg",
        "channel-region.svg",
    ):
        assert (tmp_path / filename).read_bytes() == (HERE / filename).read_bytes()
    svg = ElementTree.parse(tmp_path / "channel-witness.svg").getroot()
    assert svg.get("role") == "img"
    assert svg.findtext("{http://www.w3.org/2000/svg}title")
    assert "7/12" in svg.findtext("{http://www.w3.org/2000/svg}desc")
    region = ElementTree.parse(tmp_path / "channel-region.svg").getroot()
    assert region.get("role") == "img"
    description = region.findtext("{http://www.w3.org/2000/svg}desc")
    assert all(value in description for value in ("(7/16,9/16)", "3/4", "5/8"))
    (tmp_path / "channel-witness.svg").write_text("stale")
    result = subprocess.run(
        [*generator, "--output-dir", str(tmp_path), "--check"],
        check=False,
        text=True,
        capture_output=True,
    )
    assert result.returncode == 1 and "channel-witness.svg" in result.stdout
    assert (tmp_path / "channel-witness.svg").read_text() == "stale"


def test_offline_keyboard_selection_agrees_with_independent_ticket_counts():
    executable = os.environ.get("CHROME_BIN")
    _, binary, _, _ = chrome.resolve_browser_executable(
        executable=Path(executable) if executable else None
    )
    with chrome._chrome_client(binary) as (client, session):
        client.call(
            "Network.emulateNetworkConditions",
            {
                "offline": True,
                "latency": 0,
                "downloadThroughput": 0,
                "uploadThroughput": 0,
            },
            session_id=session,
        )
        # Install the standalone file in the browser's blank document with
        # the network already disabled. All controls are native radio inputs.
        tree = client.call("Page.getFrameTree", session_id=session)
        client.call(
            "Page.setDocumentContent",
            {
                "frameId": tree["frameTree"]["frame"]["id"],
                "html": (HERE / "channel-witness.html").read_text(),
            },
            session_id=session,
        )

        def js(expression):
            return chrome._evaluate(client, session, expression)

        def key(name, code):
            for kind in ("keyDown", "keyUp"):
                client.call(
                    "Input.dispatchKeyEvent",
                    {
                        "type": kind,
                        "key": name,
                        "code": name,
                        "windowsVirtualKeyCode": code,
                    },
                    session_id=session,
                )

        key("Tab", 9)
        assert js("document.activeElement.id") == "n2"
        for j in (2, 3, 0, 1):
            assert js("document.activeElement.id") == f"n{j}"
            assert js(
                "[...document.querySelectorAll('.case')].filter(x=>x.offsetWidth).map(x=>x.id)"
            ) == [f"case-{j}"]
            contents = js(
                f"[...document.querySelectorAll('#case-{j} tbody tr')].map(r=>[...r.querySelectorAll('td')].map(c=>c.textContent))"
            )
            # Of four sensor tickets, input 0 has three first-label tickets,
            # input 1 has none. The other contributions stay fixed.
            exact = (Fraction(3 * j + 1, 12), Fraction(1, 6))
            target = (Fraction(7, 12), Fraction(1, 6))
            assert [tuple(map(Fraction, row)) for row in contents] == [
                (p, q, p - q) for p, q in zip(exact, target, strict=True)
            ]
            key("ArrowRight", 39)
        chrome._set_viewport(client, session, width=375, height=780, mobile=True)
        assert js("document.documentElement.scrollWidth <= innerWidth")
        assert js("performance.getEntriesByType('resource').length") == 0
