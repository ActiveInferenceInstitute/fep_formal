"""Validate the published relay trajectories independently and operate the offline chart."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from contextlib import ExitStack
from fractions import Fraction
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from itertools import product
from pathlib import Path
from threading import Thread
from xml.etree import ElementTree

from fep_formal.output import browser_capture as chrome

HERE = Path(__file__).resolve().parent
PAGE = HERE / "relay-risk.html"


def test_rendered_probabilities_agree_with_enumerated_flip_sequences():
    # Enumerate all noise strings and initial classification successes/failures.
    # This never calls the evaluator, composes kernels or uses the closed form.
    match = re.search(
        r'<script type="application/json" id="scenario-data">(.*?)</script>',
        PAGE.read_text(),
    )
    assert match is not None
    series = json.loads(match.group(1))
    assert set(series) == {str(Fraction(i, 8)) for i in range(9)}
    for value, stages in series.items():
        p = Fraction(value)
        assert len(stages) == 7
        for n, stage in enumerate(stages):
            q = Fraction()
            follow = Fraction()
            for flips in product((0, 1), repeat=n):
                parity = sum(flips) % 2
                weight = p ** sum(flips) * (1 - p) ** (n - sum(flips))
                q += parity * weight
                for input_error, prior in ((0, Fraction(4, 5)), (1, Fraction(1, 5))):
                    follow += weight * prior * (input_error ^ parity)
            assert Fraction(stage["crossover"]) == q
            assert Fraction(stage["follow"]) == follow
            assert Fraction(stage["risk"]) == min(follow, 1 - follow)
            if follow == Fraction(1, 2):
                assert stage["rule"] == "Either class is optimal"
            elif follow > Fraction(1, 2):
                assert stage["rule"] == "Reverse the output"
            else:
                assert stage["rule"] == "Follow the output"


def test_relay_figures_reproduce_and_refuse_stale_assets(tmp_path):
    argv = [sys.executable, str(HERE / "render_relay_risk.py")]
    subprocess.run([*argv, "--check"], check=True)
    subprocess.run([*argv, "--output-dir", str(tmp_path)], check=True)
    for name in ("relay-risk.svg", "relay-risk.html"):
        assert (tmp_path / name).read_bytes() == (HERE / name).read_bytes()
    svg = ElementTree.parse(tmp_path / "relay-risk.svg").getroot()
    assert svg.attrib["role"] == "img"
    assert svg.findtext("{http://www.w3.org/2000/svg}title")
    assert "65%" in svg.findtext("{http://www.w3.org/2000/svg}desc")
    stale = tmp_path / "relay-risk.html"
    stale.write_text("stale")
    result = subprocess.run(
        [*argv, "--output-dir", str(tmp_path), "--check"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 1 and "relay-risk.html" in result.stdout
    assert stale.read_text() == "stale"


def test_relay_explorer_runs_offline_and_supports_keyboard():
    executable = os.environ.get("CHROME_BIN")
    _, binary, _, _ = chrome.resolve_browser_executable(
        executable=Path(executable) if executable else None
    )
    with ExitStack() as stack:
        server = stack.enter_context(
            ThreadingHTTPServer(
                ("127.0.0.1", 0), partial(SimpleHTTPRequestHandler, directory=str(HERE))
            )
        )
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        stack.callback(thread.join)
        stack.callback(server.shutdown)
        client, session = stack.enter_context(chrome._chrome_client(binary))
        # Some browsers restrict file navigation. Serve only the local document,
        # then switch offline before inspecting or changing any control.
        url = f"http://127.0.0.1:{server.server_port}/{PAGE.name}"
        client.call("Network.setBlockedURLs", {"urls": []}, session_id=session)
        client.clear_events()
        client.call("Page.navigate", {"url": url}, session_id=session)
        client.wait_event("Page.loadEventFired", session_id=session)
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

        def js(source):
            return chrome._evaluate(client, session, source)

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

        def results():
            return js(
                "['rule','optimal','follow','net-flip'].map(id=>document.getElementById(id).textContent)"
            )

        assert results() == ["Reverse the output", "7/20", "13/20", "3/4"]
        key("Tab", 9)
        assert js("document.activeElement.id") == "chance"
        key("Tab", 9)
        assert js("document.activeElement.id") == "depth"
        key("ArrowRight", 39)
        assert results() == ["Follow the output", "17/40", "17/40", "3/8"]
        assert js("document.querySelector('#series tr.selected th').textContent") == "2"
        assert js("document.getElementById('status').textContent").startswith(
            "2 relays"
        )
        assert js("document.getElementById('optimal-dot').getAttribute('cx')") == "212"
        js("document.getElementById('chance').focus(); true")
        key("ArrowUp", 38)
        key("ArrowUp", 38)
        assert results() == ["Either class is optimal", "1/2", "1/2", "1/2"]
        assert js(
            "document.getElementById('optimal-line').getAttribute('points')"
        ) == js("document.getElementById('follow-line').getAttribute('points')")
        chrome._set_viewport(client, session, width=375, height=850, mobile=True)
        assert js("document.documentElement.scrollWidth <= innerWidth")
        assert (
            js(
                "performance.getEntriesByType('resource').filter(x => !x.name.startsWith('data:')).length"
            )
            == 0
        )
