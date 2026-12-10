"""Drive the offline coupling explorer and score its full ticket grid independently."""

import os
from fractions import Fraction
from itertools import product
from pathlib import Path

from fep_formal.output import browser_capture as chrome


def test_explorer_matches_all_realizable_couplings():
    executable = os.environ.get("CHROME_BIN")
    _, binary, _, _ = chrome.resolve_browser_executable(
        executable=Path(executable) if executable else None
    )
    page = Path(__file__).with_name("erasure-coupling.html")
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
        tree = client.call("Page.getFrameTree", session_id=session)
        client.call(
            "Page.setDocumentContent",
            {"frameId": tree["frameTree"]["frame"]["id"], "html": page.read_text()},
            session_id=session,
        )

        def evaluate(expression):
            return chrome._evaluate(client, session, expression)

        outcomes = evaluate("""(() => {
          const id = name => document.getElementById(name);
          const set = (name, v) => {
            id(name).value = v;
            id(name).dispatchEvent(new Event('input'));
          };
          const rows = [];
          for (let k = 0; k <= 8; ++k) {
            set('marginal', k);
            const slider = id('overlap');
            for (let b = +slider.min; b <= +slider.max; ++b) {
              set('overlap', b);
              rows.push([k, b, ...['both','first','second','neither','single','pair']
                .map(key => id(key).textContent)]);
            }
          }
          return rows;
        })()""")
        # Enumerate the entire possible set of ordered mask counts. At a
        # fair bit each reading row costs the smaller of its two truth counts.
        expected = {}
        for b in range(65):
            for a in range((64 - b) // 2 + 1):
                if (e := b + a) % 8:
                    continue
                masks = (b, a, a, 64 - b - 2 * a)
                joint = {}
                single = {}
                for truth in (0, 1):
                    for (x, y), count in zip(
                        product((False, True), repeat=2), masks, strict=True
                    ):
                        label = (truth if x else None, truth if y else None)
                        joint.setdefault(label, [0, 0])[truth] += count
                        single.setdefault(label[0], [0, 0])[truth] += count
                expected[e // 8, b] = (
                    *(Fraction(count, 64) for count in masks),
                    Fraction(sum(map(min, single.values())), 128),
                    Fraction(sum(map(min, joint.values())), 128),
                )
        assert len(outcomes) == len(expected) == 137
        assert {
            (k, b): tuple(map(Fraction, values)) for k, b, *values in outcomes
        } == expected

        assert evaluate("""(() => {
          const m = document.getElementById('marginal');
          m.value = 4; m.dispatchEvent(new Event('input'));
          return [...document.querySelectorAll('button[data-mode]')].map(b => {
            b.click(); return [b.getAttribute('aria-pressed'), document.getElementById('pair').textContent];
          });
        })()""") == [["true", "0"], ["true", "1/8"], ["true", "1/4"]]
        assert (
            evaluate(
                "document.getElementById('overlap').focus(); document.activeElement.id"
            )
            == "overlap"
        )
        for kind in ("keyDown", "keyUp"):
            client.call(
                "Input.dispatchKeyEvent",
                {
                    "type": kind,
                    "key": "ArrowLeft",
                    "code": "ArrowLeft",
                    "windowsVirtualKeyCode": 37,
                },
                session_id=session,
            )
        assert evaluate("document.getElementById('pair').textContent") == "31/128"
