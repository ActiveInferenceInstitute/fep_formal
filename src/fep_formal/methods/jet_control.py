"""Exact finite scenario probes for asynchronous sensing and delayed control.

All times share an origin. A jet stores derivatives, without factorial scaling.
A law is a dictionary of rational masses. These are offline diagnostics.
"""

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from fractions import Fraction as Q
from math import factorial

from .probes import BoundaryProbeError

Jet = tuple[Q, ...]
Law = dict[Jet, Q]
Response = Callable[[Jet, Q], Jet]


def _exact(x: Q) -> Q:
    if type(x) not in (int, Q):
        raise BoundaryProbeError("expected rational input")
    return Q(x)


def _jet(x: Jet) -> Jet:
    if not x:
        raise BoundaryProbeError("empty jet")
    return tuple(map(_exact, x))


def _law(prior: Mapping[Jet, Q]) -> Law:
    p = {_jet(x): _exact(m) for x, m in prior.items()}
    if len({len(x) for x in p}) != 1 or min(p.values()) < 0 or sum(p.values()) != 1:
        raise BoundaryProbeError(
            "expected one jet dimension and normalized nonnegative masses"
        )
    return {x: m for x, m in p.items() if m}


def transport(x: Jet, dt: Q) -> Jet:
    """Translate a polynomial jet exactly, including backward translation."""
    x = _jet(x)
    t = _exact(dt)
    return tuple(
        sum((v * t**j / factorial(j) for j, v in enumerate(x[i:])), Q(0))
        for i in range(len(x))
    )


@dataclass(frozen=True)
class Packet:
    """One independent likelihood factor. Bundle dependent sensors in one callback."""

    key: str
    sampled: Q
    arrived: Q
    likelihood: Callable[[Jet], Q]


def fuse(prior: Mapping[Jet, Q], packets: Iterable[Packet], now: Q) -> tuple[Law, Q]:
    """Return current jet law and joint evidence. Replay from the origin each call."""
    weights = _law(prior)
    seen: set[str] = set()
    now = _exact(now)
    for packet in packets:
        t = _exact(packet.sampled)
        arrival = _exact(packet.arrived)
        if t < 0 or arrival < t:
            raise BoundaryProbeError("invalid packet chronology")
        if arrival > now:
            continue
        if packet.key in seen:
            raise BoundaryProbeError("duplicate packet")
        seen.add(packet.key)
        for x in weights:
            likelihood = _exact(packet.likelihood(transport(x, t)))
            if not 0 <= likelihood <= 1:
                raise BoundaryProbeError("expected discrete likelihood")
            weights[x] *= likelihood
    evidence = sum(weights.values(), Q(0))
    if not evidence:
        raise BoundaryProbeError("impossible observation")
    return {transport(x, now): m / evidence for x, m in weights.items() if m}, evidence


@dataclass(frozen=True)
class Command:
    """Times relative to forecast start. Successful execution applies response once."""

    issued: Q
    delay: Q
    amount: Q
    authority: Q


def forecast(
    prior: Mapping[Jet, Q], commands: Iterable[Command], horizon: Q, response: Response
) -> Law:
    """Independent execution gates. Equal execution times retain input order."""
    p = _law(prior)
    horizon = _exact(horizon)
    if horizon < 0:
        raise BoundaryProbeError("negative horizon")
    queue = []
    for c in commands:
        start, lag, u, w = map(_exact, (c.issued, c.delay, c.amount, c.authority))
        if min(start, lag, w) < 0 or w > 1:
            raise BoundaryProbeError("invalid command")
        queue.append((start + lag, u, w))
    last = Q(0)
    for t, u, w in sorted(queue, key=lambda item: item[0]):
        if t > horizon:
            break
        out: Law = {}
        for x, m in p.items():
            y = transport(x, t - last)
            if w < 1:
                out[y] = out.get(y, Q(0)) + m * (1 - w)
            if w:
                z = _jet(response(y, u))
                if len(z) != len(y):
                    raise BoundaryProbeError("response changed jet order")
                out[z] = out.get(z, Q(0)) + m * w
        p, last = out, t
    return {transport(x, horizon - last): m for x, m in p.items()}


def trade_risk(
    prior: Mapping[Jet, Q],
    quantity: Q,
    delay: Q,
    horizon: Q,
    authority: Q,
    impact: Response,
    fee: Q,
    penalty: Q,
) -> Q:
    """Expected negative P&L plus squared downside, with exogenous liquidation.

    Buy signed quantity at the pre-impact quote, mark at horizon. The gate
    affects only the external price path. Fees are per absolute unit.
    """
    q, lag, end, cost, risk = map(_exact, (quantity, delay, horizon, fee, penalty))
    if not 0 <= lag <= end or min(cost, risk) < 0:
        raise BoundaryProbeError("invalid trade terms")
    command = Command(Q(0), lag, q, authority)
    loss = Q(0)
    for x, m in _law(prior).items():
        entry = transport(x, lag)[0]
        for y, r in forecast({x: Q(1)}, [command], end, impact).items():
            pnl = q * (y[0] - entry) - cost * abs(q)
            loss += m * r * (-pnl + risk * min(pnl, Q(0)) ** 2)
    return loss
