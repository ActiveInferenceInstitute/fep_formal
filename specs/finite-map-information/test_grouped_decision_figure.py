"""Check exact partition values, reproducibility and keyboard interaction."""

from __future__ import annotations

import os
import subprocess
import sys
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread
from xml.etree import ElementTree

from fep_formal.output import browser_capture as chrome

HERE = Path(__file__).resolve().parent
GENERATOR = HERE / "render_grouped_decision.py"


def test_generated_figure_and_explorer_are_current(tmp_path):
    run = [sys.executable, str(GENERATOR)]
    subprocess.run([*run, "--check"], check=True)
    subprocess.run([*run, "--output-dir", str(tmp_path)], check=True)
    svg = tmp_path / "grouped-decision.svg"
    tree = ElementTree.fromstring(svg.read_bytes())
    assert tree.attrib["role"] == "img"
    description = tree.findtext("{http://www.w3.org/2000/svg}desc")
    for label in (
        "All rows together: 14",
        "Rows 1 and 2 together: 12",
        "Rows 1 and 3 together: 11",
        "Rows 2 and 3 together: 4",
        "Every row separate: 4",
    ):
        assert label in description
    for name in ("grouped-decision.svg", "grouped-decision.html"):
        assert (tmp_path / name).read_bytes() == (HERE / name).read_bytes()
    svg.write_text("stale")
    result = subprocess.run(
        [*run, "--check", "--output-dir", str(tmp_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 1
    assert "grouped-decision.svg" in result.stdout
    assert svg.read_text() == "stale"


def test_grouped_explorer_keyboard_and_all_partitions():
    binary = os.environ.get("CHROME_BIN")
    _, executable, _, _ = chrome.resolve_browser_executable(
        executable=Path(binary) if binary else None
    )
    # The same local-server entry point works on installations that block file: navigation.
    with ThreadingHTTPServer(
        ("127.0.0.1", 0), partial(SimpleHTTPRequestHandler, directory=str(HERE))
    ) as server:
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with chrome._chrome_client(executable) as (client, session):
                url = f"http://127.0.0.1:{server.server_port}/grouped-decision.html"
                client.call("Network.setBlockedURLs", {"urls": []}, session_id=session)
                client.call("Page.navigate", {"url": url}, session_id=session)
                client.wait_event("Page.loadEventFired", session_id=session)
                # Loading is complete. Every remaining interaction must work offline.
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
                    for event in ("keyDown", "keyUp"):
                        client.call(
                            "Input.dispatchKeyEvent",
                            {
                                "type": event,
                                "key": name,
                                "code": name,
                                "windowsVirtualKeyCode": code,
                            },
                            session_id=session,
                        )

                visible = "document.querySelector('.result:not([hidden])')"
                assert js(visible + ".id") == "p-001-4"
                assert js(
                    f"[...{visible}.querySelectorAll('.gain-grid strong')].map(x=>x.textContent)"
                ) == ["1/7", "4/7"]
                key("Tab", 9)
                assert (
                    js("document.activeElement.getAttribute('aria-label')")
                    == "Group for observation row 1"
                )
                key("ArrowDown", 40)
                assert js(visible + ".id") == "p-010-4"  # labels 1,0,1
                assert js("document.getElementById('notice').textContent").startswith(
                    "Rows 1 and 3 together"
                )
                key("Tab", 9)
                key("ArrowDown", 40)
                assert js(visible + ".id") == "p-000-4"  # labels 1,1,1
                key("Tab", 9)
                key("ArrowDown", 40)
                key("Tab", 9)
                key("ArrowDown", 40)
                assert js(visible + ".id") == "p-001-6"
                assert (
                    js(
                        visible
                        + ".querySelector('tbody tr:last-child td:last-child').textContent"
                    )
                    == "Predict B, Defer"
                )

                for labels, expected in (
                    ("000", 14),
                    ("001", 12),
                    ("010", 11),
                    ("011", 4),
                    ("012", 4),
                ):
                    values = js(f"""(() => {{
                        const selects = document.querySelectorAll('.group');
                        [...'{labels}'].forEach((label,i) => selects[i].value=label);
                        const cost = document.getElementById('cost');
                        cost.value='4'; cost.dispatchEvent(new Event('change'));
                        const panel={visible};
                        return [...panel.querySelectorAll('.bars strong')].map(x=>Number(x.textContent));
                    }})()""")
                    assert values == [14, expected, 4]

                chrome._set_viewport(
                    client, session, width=375, height=850, mobile=True
                )
                assert js("document.documentElement.scrollWidth <= innerWidth")
                assert not [
                    resource
                    for resource in js(
                        "performance.getEntriesByType('resource').map(x=>x.name)"
                    )
                    if not resource.startswith(
                        f"http://127.0.0.1:{server.server_port}/"
                    )
                ]
        finally:
            server.shutdown()
            thread.join(timeout=5)
