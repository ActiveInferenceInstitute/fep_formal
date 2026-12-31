"""Compare forward enumeration, Bellman backups, manuscript and figure."""

import json
import runpy
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "specs/mathematical-foundations/feedback"


@pytest.fixture(scope="module")
def model() -> SimpleNamespace:
    """Load the research consumer only at execution, keeping test discovery pure."""
    return SimpleNamespace(**runpy.run_path(str(SPEC / "experiment.py")))


def test_illustration_is_reproduced(model: SimpleNamespace) -> None:
    checked = model.numerical()
    assert checked["feedback_cases"] == 72
    assert checked["deadline_cases"] == 1584
    paper = (ROOT / "docs/manuscript/04g_finite_active_inference_kernel.md").read_text()
    r = checked["illustration"]
    assert r["adapted_error"] < r["base_error"]
    assert 0 < r["control_regret"] < r["recognition_saving"]
    assert 0 < r["transfer_regret"] < r["transfer_bound"]
    for key in (
        "base_action",
        "adapted_action",
        "base_error",
        "adapted_error",
        "recognition_saving",
        "control_regret",
        "joint_saving",
        "path_kl",
        "last_report",
        "biased_seen",
        "biased_hidden",
    ):
        assert format(r[key], ".4f") in paper
    for pair in checked["deadline_examples"]:
        for number in pair:
            assert format(number, ".4f") in paper


def test_no_recognition_or_transfer_penalty(model: SimpleNamespace) -> None:
    world = model.World(0.8, 0.75, 0)
    r = model.episode(world, world)
    for key in (
        "control_regret",
        "recognition_saving",
        "transfer_regret",
        "transfer_bound",
        "joint_saving",
    ):
        assert abs(r[key]) < model.TOL


def test_sparse_reference_and_domain_guards(model: SimpleNamespace) -> None:
    value, policy = model.gibbs((-1000, 3), 4, (0, 1))
    assert policy == (0, 1) and value == 3
    with pytest.raises(ValueError, match="support mismatch"):
        model.kl((1, 0), (0, 1))
    with pytest.raises(ValueError, match="precision"):
        model.deadline(0.2, 0.8, 0.3, 0)
    with pytest.raises(ValueError, match="normalization"):
        model.law((0.1, 0.8))
    with pytest.raises(ValueError, match="invalid mass"):
        model.law((float("nan"), 0.1))
    with pytest.raises(ValueError, match="support"):
        model.World(0.5, 1, 0.65)


def test_misses_and_no_actuation(model: SimpleNamespace) -> None:
    deadline = model.deadline
    assert deadline(0, 1, 0.12, 4) == deadline(1, 0, 0.12, 4)
    assert deadline(0, 1, 0, 4) == (0, 0.5)
    critical, _ = deadline(0.75, 0.8, 0.12, 4)
    assert deadline(0.75, 0.8, critical, 4)[1] == pytest.approx(0.5)


def test_unpriced_and_priced_policy_can_differ_even_at_zero_authority(
    model: SimpleNamespace,
) -> None:
    world = model.World(0, 0.75, 0.65)
    r = model.episode(world, world)
    assert r["base_action"] == pytest.approx(0.5)
    assert r["adapted_action"] < 0.5
    assert r["joint_saving"] > 0


def test_foreign_receipt_cannot_certify_figure(
    model: SimpleNamespace, tmp_path: Path
) -> None:
    bad = tmp_path / "audit.json"
    bad.write_text("[]")
    with pytest.raises(ValueError, match="JSON object"):
        model.bind_audit(bad)


def test_figure_refresh_and_selected_row(model: SimpleNamespace) -> None:
    subprocess.run([sys.executable, str(SPEC / "render.py"), "--check"], check=True)
    source = (SPEC / "figure.html").read_text()
    rows = json.loads(source.split('id="cases">')[1].split("</script>")[0])
    powers = json.loads(source.split('id="power-data">')[1].split("</script>")[0])
    assert len(powers) == 81 and powers == sorted(powers)
    assert powers[63] < 0.9 <= powers[64]
    assert [r["recognition_price"] for r in rows] == [i / 4 for i in range(17)]
    assert rows[8]["joint_saving"] == pytest.approx(0.5613401419919244)
    assert all(r["joint_saving"] >= -model.TOL for r in rows)


def test_biased_retention_rejects_the_constant_correction(
    model: SimpleNamespace,
) -> None:
    world = model.World(0.8, 0.75, 0.65)
    r = model.episode(world, world)
    assert r["path_kl"] == pytest.approx(4 * r["control_regret"])
    assert 0 < r["last_report"] < r["biased_seen"] < r["path_kl"]
    assert r["biased_seen"] + r["biased_hidden"] == pytest.approx(r["path_kl"])
    assert abs(r["biased_seen"] / r["biased_retained"] - r["path_kl"]) > 0.1


def test_constant_erasure_handles_both_endpoints(model: SimpleNamespace) -> None:
    p = (0.8, 0.2)
    q = (0.5, 0.5)
    full = model.kl(p, q)
    for a in (0, 0.01, 0.25, 0.5, 1):
        r = model.censored(p, q, (a, a))
        assert r["seen"] == pytest.approx(a * full)
        assert r["hidden"] == pytest.approx((1 - a) * full)
    with pytest.raises(ValueError, match="retention"):
        model.censored(p, q, (0.3, 1.002))


def test_partial_histories_retain_extra_information(model: SimpleNamespace) -> None:
    world = model.World(0.8, 0.75, 0.65)
    r = model.episode(world, world)
    assert r["last_report"] < r["external"] < r["path_kl"]
    assert r["complete_half"] == pytest.approx(r["path_kl"] / 8)
    assert r["complete_half"] < r["patch_half"] < r["path_kl"]
    assert r["complete_selective"] < r["patch_selective"] < r["path_kl"]
    profile = [r[f"mask_{j}"] for j in range(4)]
    assert model.iid_mask(profile, 0.5) == pytest.approx(r["patch_half"])
    assert model.iid_mask(profile, 0) == pytest.approx(0)
    assert model.iid_mask(profile, 1) == pytest.approx(r["path_kl"])


def test_passive_invisibility_despite_internal_choice(model: SimpleNamespace) -> None:
    world = model.World(0, 0.75, 0.65)
    r = model.episode(world, world)
    assert r["path_kl"] > 0
    assert r["external"] == pytest.approx(0, abs=model.TOL)
    assert r["last_report"] == pytest.approx(0, abs=model.TOL)


def test_complete_case_floor_needs_conditional_independence(
    model: SimpleNamespace,
) -> None:
    # The two policies differ only in parity. Each one-step marginal agrees.
    histories = list(model.product((0, 1), repeat=2))
    p, q = (0.4, 0.1, 0.1, 0.4), (0.25,) * 4
    d = model.kl(p, q)
    seen, whole = model.patchy(histories, p, q, lambda _i, _z: 0.5)
    assert seen == pytest.approx(whole)
    assert seen == pytest.approx(d / 4)
    # One of two times chosen uniformly, never both. Same marginal retention.
    one_time = model.mask_profile(histories, p, q)[1]
    assert one_time == pytest.approx(0)
    assert one_time < d / 4


@pytest.fixture(scope="module")
def impact() -> SimpleNamespace:
    return SimpleNamespace(**runpy.run_path(str(SPEC / "impact.py")))


def test_sparse_background_examples(
    impact: SimpleNamespace, model: SimpleNamespace
) -> None:
    results = impact.examples()
    assert list(results) == ["regular", "mixed", "disjoint"]
    paper = (ROOT / "docs/manuscript/04g_finite_active_inference_kernel.md").read_text()
    r = model.numerical()["illustration"]
    for key in ("complete_half", "patch_half", "external"):
        assert format(r[key], ".4f") in paper
    for mode, row in results.items():
        assert format(row["full"], ".4f") in paper
        assert format(row["fifth"], ".4f") in paper
        assert (row["curvature"] == 0) == (mode == "disjoint")
        assert (row["slope"] == 0) == (mode == "regular")
        assert abs(row["slope_estimate"] - row["slope"]) < impact.D("1e-34")
        assert abs(row["curvature_estimate"] - row["curvature"]) < impact.D("1e-17")
    assert format(results["mixed"]["slope"], ".4f") in paper
    assert (
        results["regular"]["fifth"]
        < results["mixed"]["fifth"]
        < results["disjoint"]["fifth"]
    )


def test_hidden_replacement_support(impact: SimpleNamespace) -> None:
    z, u = impact.D(0), impact.D(1)
    p, q = (z, u), (u, z)
    for w in (z, u, u / 3):
        with pytest.raises(ValueError, match="support mismatch"):
            impact.response(q, w, p, q)
    for w in (-u, u + u, impact.D("NaN")):
        with pytest.raises(ValueError, match="replacement"):
            impact.response(p, w)
    with pytest.raises(ValueError, match="law"):
        impact.response((u, u), z)
    assert impact.response(p, u / 2, q, q) == 0


def test_reliable_link_can_remove_the_informative_retry(model: SimpleNamespace) -> None:
    curve = [model.retry(i / 100) for i in range(101)]
    assert max(curve, key=lambda r: r["visible"])["w"] == 0.5
    assert curve[0]["visible"] == pytest.approx(0)
    assert curve[-1]["visible"] == pytest.approx(0)
    assert curve[0]["full"] == pytest.approx(4 * curve[50]["visible"])
    assert curve[-1]["full"] == pytest.approx(0)
    assert model.retry(0.5, (1, 0))["visible"] == pytest.approx(
        model.kl((1, 0), model.FAIR) / 4
    )
    assert model.retry(0.5, model.FAIR)["visible"] == pytest.approx(0)
    with pytest.raises(ValueError, match="transmission"):
        model.retry(1.01)
    with pytest.raises(ValueError, match="support"):
        model.retry(0.5, (1, 0), (0, 1))
    paper = (ROOT / "docs/manuscript/04g_finite_active_inference_kernel.md").read_text()
    assert format(curve[50]["visible"], ".4f") in paper


def test_public_reports_and_private_memory(model: SimpleNamespace) -> None:
    for w in (0, 0.001, 0.25, 0.8, 1):
        world = model.World(w, 0.75, 0.65)
        row = model.episode(world, world)
        assert row["external"] <= row["exposure"] + model.TOL
        assert row["exposure"] == pytest.approx(w * row["path_kl"])
        assert (1 - w) * row["external"] <= w * w * row["curvature_budget"] + model.TOL
    # Private memory can copy a command even if the instantaneous report ignores it.
    # Initial memory is zero. The passive sensor reports memory, then memory takes a.
    # Observing the second report gives the entire first action, even at authority zero.
    paths = [(a, b) for a in model.ACTIONS for b in model.ACTIONS]
    p, q = (tuple(r[a] * 0.5 for a, _ in paths) for r in ((0.8, 0.2), model.FAIR))
    public = model.aggregate([(0, 0) for _ in paths], p, q)
    private = model.aggregate([(0, a) for a, _ in paths], p, q)
    assert public == pytest.approx(0)
    assert private == pytest.approx(model.kl(p, q))
    assert private > public


def test_exact_retry_testing_boundary() -> None:
    """Convolve one-episode count laws independently of the multinomial code."""
    from collections import defaultdict
    from fractions import Fraction

    testing = SimpleNamespace(**runpy.run_path(str(SPEC / "testing.py")))
    previous, first = testing.boundary()
    assert (previous["n"], first["n"]) == (63, 64)
    assert previous["power"] < Fraction(9, 10) <= first["power"]
    assert testing.best(0)["power"] == Fraction(1, 10)
    assert testing.best(1)["power"] == Fraction(4, 25)
    for bad in (0, 1, Fraction(-1, 10), float("nan")):
        with pytest.raises(ValueError, match="rational"):
            testing.best(1, bad)
    with pytest.raises(ValueError, match="negative"):
        testing.counts(-1)

    # The two observed commands after an initial miss have likelihood ratios
    # 8/5 and 2/5. Other patterns have ratio one. Track their counts separately.
    law = {(0, 0): (1, 1)}
    for n in range(1, 65):
        out = defaultdict(lambda: (0, 0))
        for (i, j), (p, q) in law.items():
            for x, y, v, w in ((i, j, 30, 30), (i + 1, j, 8, 5), (i, j + 1, 2, 5)):
                a, b = out[x, y]
                out[x, y] = (a + p * v, b + q * w)
        law = out
        if n >= 63:
            tally = {Fraction(p, q): (p, q) for p, q in law.values()}
            assert len(tally) == len(law)
            assert tally == testing.counts(n)
            row = previous if n == 63 else first
            cutoff = Fraction(2**35, 5**15)
            assert row["cutoff"] == cutoff
            coin = row["tie_probability"]

            def evaluated(d, coin=coin, cutoff=cutoff, tally=tally, n=n):
                return (
                    sum(
                        (coin if key == cutoff else int(key > cutoff)) * vals[d]
                        for key, vals in tally.items()
                    )
                    / 40**n
                )

            assert evaluated(1) == Fraction(1, 10)
            assert evaluated(0) == row["power"]
    paper = (ROOT / "docs/manuscript/04g_finite_active_inference_kernel.md").read_text()
    for row in (previous, first):
        assert format(float(row["power"]), ".6f") in paper


def test_replaying_a_draw_breaks_the_independent_budget() -> None:
    """Replay one of nine raw report pairs 64 times under either hypothesis."""
    from fractions import Fraction
    from itertools import product

    testing = SimpleNamespace(**runpy.run_path(str(SPEC / "testing.py")))
    rule = testing.best(64)
    fair = {None: Fraction(1, 2), 0: Fraction(1, 4), 1: Fraction(1, 4)}
    changed = {None: Fraction(1, 2), 0: Fraction(2, 5), 1: Fraction(1, 10)}
    reports = list(product(fair, repeat=2))
    p = {z: fair[z[0]] * (changed if z[0] is None else fair)[z[1]] for z in reports}
    q = {z: fair[z[0]] * fair[z[1]] for z in reports}
    assert sum(p.values()) == sum(q.values()) == 1
    assert max(p[z] / q[z] for z in reports) == Fraction(8, 5)

    # On a replay the nominal iid rule raises the one-draw ratio to power 64.
    nominal, robust = {}, {}
    for z in reports:
        ratio = (p[z] / q[z]) ** 64
        nominal[z] = (
            rule["tie_probability"]
            if ratio == rule["cutoff"]
            else int(ratio > rule["cutoff"])
        )
        robust[z] = Fraction(4, 5) if z == (None, 0) else 0
    assert sum(q[z] * nominal[z] for z in reports) == Fraction(1, 8)
    assert sum(p[z] * nominal[z] for z in reports) == Fraction(1, 5)
    assert sum(q[z] * robust[z] for z in reports) == Fraction(1, 10)
    assert sum(p[z] * robust[z] for z in reports) == Fraction(4, 25)


def test_sparse_metadata_minimum_and_cross_check() -> None:
    from fractions import Fraction

    calc = runpy.run_path(str(SPEC / "recorder.py"))["calculate"]
    study = {
        "schema": "observable-evidence/v1",
        "four": {
            "marked": {
                "false_positive": "1/10",
                "cutoff": "8/5",
                "power": "482359/2560000",
                "tie_probability": "11919/31360",
            },
            "hidden": {
                "false_positive": "1/10",
                "cutoff": "128/75",
                "power": "89621/480000",
                "tie_probability": "6559/9180",
            },
        },
    }
    data = calc(study)
    assert data == calc()
    assert data["subsets_checked"] == 638
    assert data["minimum_words"] == 5
    assert sum(data["penalties"].values()) == Fraction(13141, 7680000)
    assert set(data["restorations"]) == {"--00", "00--"}
    for result in data["restorations"].values():
        assert result["flagged_mass"] == [Fraction(1743, 40000), Fraction(117, 4096)]
    study["four"]["hidden"]["power"] = "1/2"
    with pytest.raises(ValueError, match="hidden"):
        calc(study)


def test_public_frontier_and_whole_episode_mixture() -> None:
    from fractions import Fraction as Q

    command = [sys.executable, "-B", str(SPEC / "curve.py")]
    rows = json.loads(subprocess.check_output(command, cwd=SPEC))
    assert rows["classes"] == {
        "raw": 192,
        "hidden": 81,
        "five": 86,
        "alternative": 86,
        "all": 137,
        "ratio_only": 15,
    }
    assert rows["mean_bits"][1] == "6183/16384"
    assert rows["maxima"]["five"]["gap"] == "12977/1080000"
    assert rows["maxima"]["five"]["at"] == ["889/32768"]
    assert rows["five_pair"]["lower"] == "1/600"
    data = {Q(a): (Q(x), Q(y), Q(z)) for a, x, y, z in rows["grid"]}
    assert len(data) == len(rows["grid"]) == 50
    assert data[Q(1, 10)][:2] == (Q(482359, 2560000),) * 2
    for a, (full, five, hidden) in data.items():
        assert a <= hidden <= five <= full <= 1
    codes = {r["word"]: len(r["ratios"]) for r in rows["menu"]}
    assert len(codes) == 81
    assert {w for w, k in codes.items() if k > 1} == {
        w for w in codes if "00" in w or "11" in w
    }
    assert {w for w, k in codes.items() if k == 4} == {"0000", "0011", "1100", "1111"}
