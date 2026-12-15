"""Exercise the saved explorer offline at four widths in Chromium."""

import json
import math
import shutil
from pathlib import Path

from playwright.sync_api import sync_playwright
from sensor import check as calculate

if not __debug__:
    raise RuntimeError("Run browser checks with assertions enabled")

root = Path(__file__).parent.resolve()
br = shutil.which("google-chrome") or shutil.which("chromium")
if (
    not br
    and Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome").exists()
):
    br = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
with sync_playwright() as pw:
    browser = pw.chromium.launch(executable_path=br)
    page = browser.new_page(offline=True)
    errors = []
    page.on("pageerror", lambda e: errors.append(str(e)))
    page.on(
        "request", lambda r: errors.append(r.url) if r.url.startswith("http") else None
    )
    page.goto((root / "sensor.html").as_uri())
    results = calculate()
    rows = results["sample_L_clear_noisy"]

    def values():
        return page.evaluate(
            """() => ['mc','mn','status','value'].map(id=>document.getElementById(id).textContent)"""
        )

    def check(i):
        a, b, status, value = values()
        if i in (7, 8):
            assert value.startswith("3 ln(4/3)" if i == 7 else "ln 16")
        for raw, m in zip((a, b), rows[i][1:], strict=True):
            v = 0 if raw == "0 (tie)" else float(raw.replace("−", "-"))
            assert abs(v - float(m)) <= 0.000000500001, (i, a, b, m)
        assert ("ties" in status) == (i == 7) and ("just reached" in status) == (i == 8)
        assert ("Only clear" in status) == (i not in (0, 1, 7))
        assert page.evaluate(
            "document.documentElement.scrollWidth <= window.innerWidth"
        )

    for w in (320, 390, 768, 1240):
        page.set_viewport_size({"width": w, "height": 900})
        for j, i in enumerate((0, 7, 3, 8, 6)):
            page.locator("button").nth(j).click()
            check(i)
        for i in [1, 2, 3, 4, 5]:
            page.locator("#L").evaluate(
                '(slider,n)=>{slider.value=n;slider.dispatchEvent(new Event("input"))}',
                round(float(rows[i][0]) * 1000),
            )
            check(i)
    page.locator("button").nth(2).click()
    grid = page.evaluate("""() => {
      const out=[], s=document.querySelector('#L');
      for(let i=0;i<=4200;i++){
        s.value=i; s.dispatchEvent(new Event("input"));
        out.push([document.querySelector('#mc').textContent,document.querySelector('#mn').textContent,document.querySelector('#status').textContent])
      }
      return out;
    }""")
    for i, (a, b, words) in enumerate(grid):
        x = min(i / 1000, math.log(16))

        def kl(p, span=x):
            q = 16 / (16 + math.exp(span))
            return p * math.log(p / q) + (1 - p) * math.log((1 - p) / (1 - q))

        m = min(kl(0.25), kl(0.75)) + math.log(2) / 2 - kl(0.5)
        for v, expected in [(a, m), (b, m - math.log(2))]:
            assert abs(float(v.replace("−", "-")) - expected) < 5.0001e-7
        assert ("Only clear" in words) == (m > 0)
        assert ("unused" in words) == (i >= 2773)
    page.locator("button").nth(2).click()
    page.emulate_media(media="print")
    assert page.locator("svg").is_visible()
    assert not errors, errors
    print(
        json.dumps(
            {
                "widths": [320, 390, 768, 1240],
                "controls_per_width": 10,
                "slider_cases": len(grid),
                "displayed_margins": 2 * len(grid),
                "network_and_page_errors": errors,
                "version": browser.version,
            },
            indent=2,
        )
    )
    browser.close()
