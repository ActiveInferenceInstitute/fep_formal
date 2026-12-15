"""Check exact and adjacent decisions in the offline budget explorer."""

import json
import math
import shutil
from decimal import Decimal as D
from decimal import getcontext
from pathlib import Path

from playwright.sync_api import sync_playwright

if not __debug__:
    raise RuntimeError("Run browser checks with assertions enabled")

getcontext().prec = 70
root = Path(__file__).resolve().parent
threshold = D("6.75").ln()
upper = float(threshold)
lower = math.nextafter(upper, 0)
assert D(lower) < threshold < D(upper)

# Read the rendered rows, labels and status independently of the JS formulas.
snapshot = """() => {
 const el=id=>document.getElementById(id);
 return {value:el('budget').value,span:el('L').textContent,
   label:el('budget').getAttribute('aria-valuetext'),
   margin:el('rho').textContent,status:el('status').textContent,
   hits:Array.from(el('lines').rows,(r,i)=>r.classList.contains('active')?i:-1).filter(i=>i>=0),
   stars:Array.from(el('lines').rows,(r,i)=>r.innerText.includes('★')?i:-1).filter(i=>i>=0),
   bad:el('plot').innerHTML.includes('NaN') || document.documentElement.scrollWidth>innerWidth};
}"""
events = (
    """({values,direct})=>values.map(v=>{
 const input=document.getElementById('budget');
 if(direct) draw(v);
 else { input.value=v; input.dispatchEvent(new Event('input')); }
 return ("""
    + snapshot
    + """)()
})"""
)


def check(i, x, data, symbolic=False):
    L = D(x)
    if i == 0:
        margin = D(0) if symbolic else (L - threshold) / 6
        active = [0, 1, 2, 3] if L == 0 else [1, 2]
    elif i == 3:
        margin, active = D("0.25"), [1]
    else:
        start = 2 if i == 1 else 4
        margin = min(L / 2, D(1)) if i == 1 else min(L / 2 - 2, D(0))
        active = [2] if start > L else [1] if start < L else [1, 2]
    status = (
        "Tie at best"
        if margin == 0
        else "Strict win possible"
        if margin > 0
        else "No joint win"
    )
    assert data["status"] == status, (i, x, margin, data)
    assert data["stars"] == data["hits"] == active, (i, x, active, data)
    assert not data["bad"] and data["label"] == data["span"], data
    assert (data["span"] == "ln(27/4)") == symbolic, data
    shown = data["margin"].split()[0].replace("−", "-")
    if shown.startswith("<"):
        assert D(0) < margin < D(shown[1:])
    else:
        value = D(shown)
        assert (value > 0) == (margin > 0) and (value < 0) == (margin < 0)
        assert abs(value - margin) <= D("0.000051")


widths = [320, 390, 768, 1220]
network, errors = [], []
tested = controls = edges = adjacent = resizes = 0
chrome = shutil.which("google-chrome") or shutil.which("chromium")
mac = Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
if mac.is_file():
    chrome = str(mac)

with sync_playwright() as p:
    browser = p.chromium.launch(executable_path=chrome)
    page = browser.new_page(offline=True)
    page.on("pageerror", lambda exc: errors.append(str(exc)))
    page.on(
        "request",
        lambda req: (
            network.append(req.url) if req.url.startswith(("http:", "https:")) else None
        ),
    )
    page.goto((root / "index.html").as_uri())
    presets = page.locator("nav button")
    assert presets.count() == 4
    for width in widths:
        page.set_viewport_size({"width": width, "height": 940})
        for i, key in enumerate([upper, 2.0, 4.0, 1.0]):
            presets.nth(i).click()
            assert presets.nth(i).get_attribute("aria-pressed") == "true"
            for control, expected in [("#zero", 0), ("#end", 6), ("#key", key)]:
                page.click(control)
                data = page.evaluate(snapshot)
                symbolic = i == 0 and control == "#key"
                assert abs(float(data["value"]) - expected) <= 2e-14
                check(i, expected, data, symbolic)
                controls += 1
                if control == "#key":
                    page.evaluate("window.dispatchEvent(new Event('resize'))")
                    assert data == page.evaluate(snapshot)
                    resizes += 1

            # Real range controls can round incoming binary64 values. Test
            # distinct slider inputs, then exercise adjacent doubles directly.
            values = [k / 10 for k in range(61)] + [1e-10, key - 1e-10, key + 1e-10]
            rows = page.evaluate(events, {"values": values, "direct": False})
            for k, data in enumerate(rows):
                check(i, float(data["value"]), data)
                tested += int(k < 61)
                edges += int(k >= 61)
            values = [math.nextafter(key, 0), key, math.nextafter(key, math.inf)]
            if i == 1:
                values.append(math.nextafter(0, 1))
            rows = page.evaluate(events, {"values": values, "direct": True})
            for value, data in zip(values, rows, strict=True):
                check(i, value, data)
                adjacent += 1
    browser.close()
assert not errors and not network
print(
    json.dumps(
        {
            "controls": controls,
            "points": tested,
            "slider_edges": edges,
            "adjacent_checks": adjacent,
            "preserved_after_resize": resizes,
            "widths": widths,
            "errors": errors,
            "network": network,
        },
        indent=2,
    )
)
