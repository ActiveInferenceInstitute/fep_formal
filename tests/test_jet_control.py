"""Exact witnesses for the finite scenario model."""

from fractions import Fraction as Q
from itertools import permutations

import pytest

from fep_formal.methods.jet_control import (
    BoundaryProbeError,
    Command,
    Packet,
    forecast,
    fuse,
    trade_risk,
    transport,
)

up = (100, 1, 0)
down = (100, -1, 0)
prior = {up: Q(1, 2), down: Q(1, 2)}


def test_transport():
    for n in range(1, 9):
        x = tuple(range(n))
        t = Q(7, 9)
        assert transport(transport(x, t), -t) == x
        assert transport(transport(x, t), 3) == transport(x, t + 3)
    assert transport((0, 0, 0, 6), 2) == (8, 12, 12, 6)


def test_late_fusion():
    position = Packet("p", 1, 4, lambda x: Q(3 if x[0] > 100 else 1, 4))
    speed = Packet("v", 2, 2, lambda x: Q(2 if x[1] > 0 else 1, 3))
    for packets in permutations([position, speed]):
        assert fuse(prior, packets, 0) == (prior, 1)
        assert fuse(prior, packets, 2) == (
            {(102, 1, 0): Q(2, 3), (98, -1, 0): Q(1, 3)},
            Q(1, 2),
        )
        assert fuse(prior, packets, 4) == (
            {(104, 1, 0): Q(6, 7), (96, -1, 0): Q(1, 7)},
            Q(7, 24),
        )
    with pytest.raises(BoundaryProbeError, match="duplicate"):
        fuse(prior, [speed, speed], 2)
    with pytest.raises(BoundaryProbeError, match="impossible"):
        fuse(prior, [Packet("bad", 0, 0, lambda _: 0)], 0)


def brake(x, u):
    return x[0], x[1], -u * x[1] ** 2


def test_delayed_feedback():
    p = {up: 1}
    cmd = Command(0, 1, 2, Q(1, 4))
    assert forecast(p, [cmd], Q(1, 2), brake) == {(Q(201, 2), 1, 0): 1}
    assert forecast(p, [cmd], 3, brake) == {(103, 1, 0): Q(3, 4), (99, -3, -2): Q(1, 4)}
    assert forecast(p, [Command(0, 2, 1, 1), Command(1, 0, 3, 1)], 3, brake) == {
        (Q(193, 2), -6, -4): 1
    }
    assert forecast(prior, [Command(0, 0, 1, 1)], 1, lambda x, u: (0, 0, 0)) == {
        (0, 0, 0): 1
    }
    with pytest.raises(BoundaryProbeError):
        forecast(p, [Command(0, 1, 2, 2)], 3, brake)


def test_trade_switch():
    p, _ = fuse(prior, [Packet("trend", 0, 0, lambda x: Q(3 if x[1] > 0 else 1, 4))], 0)

    def score(q, w):
        return trade_risk(p, q, 1, 3, w, brake, Q(1, 4), 0)

    assert score(0, 1) == 0
    assert score(1, 0) == Q(-3, 4)
    assert score(1, 1) == Q(5, 4)
    assert score(1, Q(3, 8)) == 0
    assert trade_risk(p, 1, 1, 3, 0, brake, 0, 1) == 0


def test_rare_evidence_amplifies_small_authority():
    w = Q(1, 1000)
    mix = forecast({up: 1}, [Command(0, 0, 0, w)], 0, lambda x, u: down)
    signal = Packet("rare", 0, 0, lambda x: 1 if x == down else w)
    post, evidence = fuse(mix, [signal], 0)
    assert post[down] == Q(1000, 1999)
    assert post[down] * evidence == w


def test_sensor_value_against_exact_branch_enumeration():
    """Compare the Lean exposure curve with the executable price paths."""
    for i in range(33):
        w = Q(i, 32)
        losses = {
            (x, q): trade_risk({x: 1}, q, 1, 3, w, brake, Q(1, 4), 0)
            for x in prior
            for q in (0, 1)
        }
        fixed = min(sum(p * losses[x, q] for x, p in prior.items()) for q in (0, 1))
        informed = sum(p * min(losses[x, q] for q in (0, 1)) for x, p in prior.items())
        assert fixed - informed == max(Q(7, 8) - w, 0)


def test_late_sensor_changes_action():
    reports = [
        Packet("position", 1, 4, lambda x: Q(3 if x[0] > 100 else 1, 4)),
        Packet("velocity", 2, 2, lambda x: Q(2 if x[1] > 0 else 1, 3)),
    ]
    for now, critical in ((2, Q(5, 24)), (4, Q(33, 56))):
        belief, _ = fuse(prior, reports, now)
        for w in (0, critical, Q(1, 2), 1):
            loss = trade_risk(belief, 1, 1, 3, w, brake, Q(1, 4), 0)
            assert loss == 2 * (w - critical)


def test_absorbing_gate_attains_path_bound():
    for w in (0, Q(1, 100), Q(1, 3), 1):
        for n in range(7):
            law = forecast(
                {(0,): 1},
                [Command(t, 0, 1, w) for t in range(n)],
                n,
                lambda _x, _u: (1,),
            )
            assert law.get((1,), 0) == 1 - (1 - w) ** n
