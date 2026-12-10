"""Compare the offline erasure explorers with independently enumerated histories."""

import os
from contextlib import contextmanager
from fractions import Fraction
from itertools import product
from pathlib import Path

from fep_formal.output import browser_capture as chrome


@contextmanager
def offline_page(filename):
    executable = os.environ.get("CHROME_BIN")
    _, binary, _, _ = chrome.resolve_browser_executable(
        executable=Path(executable) if executable else None
    )
    page = Path(__file__).with_name(filename)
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

        yield client, session


def test_explorer_matches_all_realizable_couplings():
    with offline_page("erasure-coupling.html") as (client, session):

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


def score_histories(prior, penalty, e0, e1, depth):
    states = {(): prior}
    for _ in range(depth):
        states = {
            (*history, r): [
                mass * (e if r is None else (4 - e) * (r == t))
                for t, (mass, e) in enumerate(zip(weights, (e0, e1), strict=True))
            ]
            for history, weights in states.items()
            for r in (0, 1, None)
        }
    denom = sum(sum(weights) for weights in states.values())
    loss = sum(min(z, penalty * o) for z, o in states.values())
    z, o = states[(None,) * depth]
    return Fraction(loss, denom), Fraction(z + o, denom), z, o


def test_finite_horizon_table_against_ordered_observations():
    """Enumerate conditional outcome masses before choosing the best report."""
    with offline_page("blank-readings.html") as (client, session):

        def evaluate(js):
            return chrome._evaluate(client, session, js)

        rows = evaluate("""(() => {
          const get = id => document.getElementById(id);
          const set = (id,v) => {get(id).value=v;};
          const result = [];
          for (const p of ['1/5','1/2','4/5']) for (const c of [1,2,4]) {
            set('prior',p); set('loss',c);
            for (let a=0;a<=4;++a) for (let b=0;b<=4;++b) for(let n=0;n<=4;++n) {
              set('blank0',a);set('blank1',b);set('horizon',n);
              get('horizon').dispatchEvent(new Event('input'));
              result.push([p,c,a,b,n,...['blankChance','posterior','report','freshRisk','copyRisk']
                .map(id=>get(id).textContent)]);
            }
          }
          return result;
        })()""")
        assert len(rows) == 1125
        for p, penalty, e0, e1, n, blanks, posterior, report, fresh, copied in rows:
            p1 = Fraction(p)
            prior = [p1.denominator - p1.numerator, p1.numerator]

            full, blank_mass, z, o = score_histories(prior, penalty, e0, e1, n)
            short, _, _, _ = score_histories(prior, penalty, e0, e1, min(n, 1))
            assert (Fraction(fresh), Fraction(copied), Fraction(blanks)) == (
                full,
                short,
                blank_mass,
            )
            if not blank_mass:
                assert (posterior, report) == ("undefined", "impossible")
                continue
            assert Fraction(posterior) == Fraction(o, z + o)
            assert report == (
                "either" if z == penalty * o else "0" if penalty * o < z else "1"
            )

        high = evaluate("""(() => {
           const id = name => document.getElementById(name);
           for (const [k,v] of Object.entries({prior:'1/2',blank0:1,blank1:1,loss:1,horizon:12}))
             id(k).value = v;
           id('horizon').dispatchEvent(new Event('input'));
           return [id('freshRisk').textContent, id('copyRisk').textContent];
        })()""")
        assert high == ["1/33554432", "1/8"]


def paid_bellman(prior, blank, cap, price):
    """Backward induction on the complete observation tree, including reveals."""

    def visit(joint, remaining):
        if not sum(joint):
            return Fraction()
        stop = min(joint)
        if not remaining:
            return stop
        outcomes = (
            [joint[0] * (1 - blank[0]), 0],
            [0, joint[1] * (1 - blank[1])],
            [mass * rate for mass, rate in zip(joint, blank, strict=True)],
        )
        buy = price * sum(joint) + sum(
            visit(outcome, remaining - 1) for outcome in outcomes
        )
        return min(stop, buy)

    return visit(prior, cap)


def test_paid_explorer_agrees_with_full_observation_trees():
    models = {
        "unequal": ([4, 1], [1, 3]),
        "fair": ([1, 1], [2, 2]),
        "perfect": ([1, 1], [0, 0]),
        "blind": ([1, 1], [4, 4]),
    }
    with offline_page("paid-readings.html") as (client, session):
        records = chrome._evaluate(
            client,
            session,
            """(() => {
          const field = id => document.getElementById(id);
          const records = [];
          for (const model of ['unequal','fair','perfect','blind']) {
            field('model').value = model;
            for (const cap of [0,1,2,3,4,8]) {
              field('cap').value = cap;
              for (const price of [0,17,18,19,30,39,40,41,89,90,91,180]) {
                field('price').value = price;
                field('price').dispatchEvent(new Event('input'));
                const rows = [...field('rows').rows];
                records.push([model,cap,price,field('summary').textContent,
                  rows.map(row => [...row.cells].map(cell => cell.textContent))]);
              }
            }
          }
          return records;
        })()""",
        )
    assert len(records) == len(models) * 6 * 12
    for model, cap, ticks, summary, rows in records:
        weights, tickets = models[model]
        prior = [Fraction(weight, sum(weights)) for weight in weights]
        erasure = [Fraction(ticket, 4) for ticket in tickets]
        price = Fraction(ticks, 360)
        # For the deeper configurations use the optimal fixed-cutoff policy
        # costs checked below. Enumerate the full branching tree up to four.
        expected = []
        for cutoff, (label, mistake, purchases, cost) in enumerate(rows):
            assert label.split(" ·")[0] == str(cutoff)
            risks = [p * e**cutoff for p, e in zip(prior, erasure, strict=True)]
            paid = sum(
                p * sum(e**i for i in range(cutoff))
                for p, e in zip(prior, erasure, strict=True)
            )
            expected.append(min(risks) + price * paid)
            assert (Fraction(mistake), Fraction(purchases), Fraction(cost)) == (
                min(risks),
                paid,
                expected[-1],
            )
        assert len(expected) == cap + 1
        best = min(expected)
        if cap <= 4:
            assert paid_bellman(prior, erasure, cap, price) == best
        assert [i for i, row in enumerate(rows) if "optimal" in row[0]] == [
            i for i, x in enumerate(expected) if x == best
        ]
        chosen = expected.index(best)
        action = (
            "Stop immediately"
            if not chosen
            else (
                f"Buy until a reveal or {chosen} "
                + ("blank" if chosen == 1 else "blanks")
            )
        )
        assert summary == f"{action}. Expected total loss is {best}."
