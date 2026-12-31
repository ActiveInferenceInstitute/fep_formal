# /// script
# requires-python = ">=3.11"
# dependencies = ["cryptography==51.0.1"]
# ///
"""Offline Ed25519 adapter for FEPComposed.AuthenticatedReports.

A packet is a fixed 43-byte message followed by its 64-byte signature.
The receiver pins a caller-supplied public key and stream domain. Only the
expected sequence can move its cursor and exact Bayesian posterior together.
The demo generates temporary keys. Provisioning, durable state and the
assumption of one authoritative payload per stream tick remain external.
"""

from collections.abc import Iterable
from dataclasses import dataclass, replace
from fractions import Fraction as F
from struct import Struct

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey,
    Ed25519PublicKey,
)

PREFIX = b"fep_formal/report/bool/v1\x00"
FIELDS = Struct("!QQB")
BODY = len(PREFIX) + FIELDS.size
SIGNATURE = 64
END = 1 << 64


def uint64(value: object) -> int:
    """Disallow implicit conversions, including Python's Boolean integers."""
    if type(value) is not int or not 0 <= value < END:
        raise ValueError("Expected a uint64")
    return value


def message(domain: object, seq: object, payload: object) -> bytes:
    if type(payload) is not bool:
        raise ValueError("Expected a Boolean report")
    return PREFIX + FIELDS.pack(uint64(domain), uint64(seq), int(payload))


def sign(key: Ed25519PrivateKey, domain: int, seq: int, payload: bool) -> bytes:
    body = message(domain, seq, payload)
    return body + key.sign(body)


def posterior(x: F, payload: bool) -> F:
    """Use the push rule from the synthetic model, based on the prior only."""
    u = int(x > F(1, 2))
    p = (1 + 2 * x + u**2) / 5
    return 3 * p / (1 + 2 * p) if payload else p / (3 - 2 * p)


@dataclass(frozen=True, slots=True)
class Receiver:
    key: Ed25519PublicKey
    domain: int
    cursor: int
    belief: F

    def __post_init__(self) -> None:
        if not isinstance(self.key, Ed25519PublicKey):
            raise TypeError("Expected an Ed25519 public key")
        uint64(self.domain)
        if type(self.cursor) is not int or not 0 <= self.cursor <= END:
            raise ValueError("Expected a uint64 cursor or the exhausted sentinel")
        if type(self.belief) is not F or not 0 <= self.belief <= 1:
            raise ValueError("Expected a rational probability")

    def eligible(self, packet: object) -> bool | None:
        """None means rejection. False is a valid negative observation."""
        if self.cursor == END or type(packet) is not bytes:
            return None
        if len(packet) != BODY + SIGNATURE or not packet.startswith(PREFIX):
            return None
        domain, seq, bit = FIELDS.unpack_from(packet, len(PREFIX))
        if domain != self.domain or seq != self.cursor or bit not in (0, 1):
            return None
        try:
            self.key.verify(packet[BODY:], packet[:BODY])
        except InvalidSignature:
            return None
        return bool(bit)

    def consume(self, packets: Iterable[object]) -> tuple["Receiver", tuple[bool, ...]]:
        state = self
        accepted: list[bool] = []
        for packet in packets:
            bit = state.eligible(packet)
            if bit is None:
                continue
            state = replace(
                state, cursor=state.cursor + 1, belief=posterior(state.belief, bit)
            )
            accepted.append(bit)
        return state, tuple(accepted)


def require(ok: bool, label: str) -> None:
    if not ok:
        raise AssertionError(label)


def check_encoding(key: Ed25519PrivateKey) -> int:
    golden = bytes.fromhex(
        "6665705f666f726d616c2f7265706f72742f626f6f6c2f763100"
        "0000000000000007 0000000000000001 01"
    )
    packet = sign(key, 7, 1, True)
    require(len(packet) == 107 and packet[:43] == golden, "canonical body")
    key.public_key().verify(packet[43:], golden)
    require(message(0, 0, False) == PREFIX + bytes(17), "zero fields")
    require(
        message(END - 1, END - 1, True) == PREFIX + b"\xff" * 16 + b"\x01",
        "uint64 maximum",
    )
    malformed: list[tuple[object, object, object]] = []
    for bad in (True, False, -1, END, 1.0, None, "1", b"1"):
        malformed.extend(((bad, 1, True), (7, bad, True)))
    malformed.extend((7, 1, bad) for bad in (0, 1, 2, "1", b"1", None, 1.0))
    for args in malformed:
        try:
            message(*args)
        except ValueError:
            continue
        raise AssertionError("Noncanonical field accepted")
    return len(malformed)


def check_rejections(key: Ed25519PrivateKey, receiver: Receiver) -> int:
    good = sign(key, 7, 1, True)
    # A correctly signed body with a different type tag or non-Boolean
    # final byte must still fail the wire-format checks.
    invalid_bit = good[: BODY - 1] + b"\x02"
    invalid_tag = b"X" + good[1:BODY]
    bad: tuple[object, ...] = (
        None,
        True,
        1,
        good.hex(),
        bytearray(good),
        memoryview(good),
        b"",
        good[:BODY],
        good[:-1],
        good + b"\x00",
        good + good,
        invalid_bit + key.sign(invalid_bit),
        invalid_tag + key.sign(invalid_tag),
        message(7, 1, False) + good[BODY:],
        good[:BODY] + sign(key, 8, 1, True)[BODY:],
        good[:BODY] + sign(key, 7, 2, True)[BODY:],
        sign(Ed25519PrivateKey.generate(), 7, 1, True),
        sign(key, 8, 1, True),
        sign(key, 7, 0, True),
        sign(key, 7, 2, False),
    )
    for packet in bad:
        state, accepted = receiver.consume([packet])
        require(state is receiver and not accepted, "rejection changed state")
    state, accepted = receiver.consume([*bad, good])
    require(accepted == (True,) and state.cursor == 2, "recovery after rejection")
    return len(bad)


def enumerate_posterior(x: F, reports: tuple[bool, ...]) -> F:
    """Independently accumulate weights over both old and new hidden bits."""
    weights = (1 - x, x)
    for report in reports:
        u = int(weights[1] > weights[0])
        mass = [F(0), F(0)]
        for old, weight in enumerate(weights):
            up = F(1 + 2 * old + u, 5)
            for new, chance in enumerate((1 - up, up)):
                likelihood = F(3 if new == report else 1, 4)
                mass[new] += weight * chance * likelihood
        weights = (mass[0], mass[1])
    return weights[1] / sum(weights)


def check_batches(key: Ed25519PrivateKey, receiver: Receiver) -> int:
    reports = (True, False, False, True)
    ordered = tuple(sign(key, 7, i, bit) for i, bit in enumerate(reports, 1))
    a, b, c, d = ordered
    packets = (b, a, a, d, b, sign(key, 8, 3, False), d, c, a, d, b)
    final, accepted = receiver.consume(packets)
    require(accepted == reports, "ordered delivery")
    require(final.cursor == receiver.cursor + len(reports), "cursor count")
    require(final.belief == enumerate_posterior(receiver.belief, reports), "posterior")
    require(receiver.consume(ordered) == (final, reports), "clean replay")
    prefix, seen = receiver.consume(packets[:7])
    require(seen == reports[:2], "accepted prefix")
    require(prefix.consume(ordered) == (final, reports[2:]), "redelivery")
    require(final.consume(ordered) == (final, ()), "duplicate batch")
    for x in (F(0), F(1, 2), F(1)):
        start = replace(receiver, belief=x)
        end, bits = start.consume(ordered)
        require(
            bits == reports and end.belief == enumerate_posterior(x, reports),
            "boundary",
        )
    count = 0
    for i in range(len(packets) + 1):
        first, xs = receiver.consume(packets[:i])
        for j in range(i, len(packets) + 1):
            second, ys = first.consume(packets[i:j])
            third, zs = second.consume(packets[j:])
            require(third == final and xs + ys + zs == reports, "batch partition")
            count += 1
    return count


def check_exhaustion(key: Ed25519PrivateKey, receiver: Receiver) -> None:
    last = replace(receiver, domain=END - 1, cursor=END - 1)
    final = sign(key, last.domain, last.cursor, False)
    zero = sign(key, last.domain, 0, True)
    state, accepted = last.consume([final, zero, final])
    require(accepted == (False,) and state.cursor == END, "last report")
    require(state.belief == posterior(last.belief, False), "last posterior")
    require(state.consume([zero]) == (state, ()), "exhaustion wrapped")
    require(replace(last, cursor=0).eligible(zero) is True, "zero tick")


def check_market_tape(key: Ed25519PrivateKey, receiver: Receiver) -> None:
    """Replay the exact byte-stream example in MarketPackets.lean."""
    tape = [
        sign(key, 7, i, y) for i, y in ((1, True), (1, True), (3, True), (2, False))
    ]
    first, ys = receiver.consume(tape[:3])
    require(
        ys == (True,) and first.cursor == 2 and first.belief == F(16, 19), "first fill"
    )
    last, ys = receiver.consume(tape)
    require(
        ys == (True, False) and last.cursor == 3 and last.belief == F(14, 29),
        "two fills",
    )

    ordered = (tape[0], tape[3], tape[2])
    recovered, suffix = last.consume(ordered)
    expected, _ = receiver.consume(ordered)
    require(recovered == expected and suffix == (True,), "bounded redelivery")
    require(recovered.consume(ordered) == (recovered, ()), "duplicate delivery")

    def position(x: F) -> F:
        m, fee = 2 * x - 1, F(1, 8)
        return (max(F(0), m - fee) - max(F(0), -m - fee)) / 2

    require(position(receiver.belief) == F(3, 80), "prior size")
    require(position(first.belief) == F(85, 304), "second size")
    require(position(last.belief) == 0, "final no-trade region")


def main() -> None:
    key = Ed25519PrivateKey.generate()
    receiver = Receiver(key.public_key(), 7, 1, F(3, 5))
    fields = check_encoding(key)
    packets = check_rejections(key, receiver)
    splits = check_batches(key, receiver)
    check_exhaustion(key, receiver)
    tape_key = Ed25519PrivateKey.generate()
    check_market_tape(tape_key, replace(receiver, key=tape_key.public_key()))
    print(
        f"Ed25519 reports OK · {fields} invalid fields · {packets} rejected packets · "
        f"{splits} batch partitions · exact posterior, redelivery and exhaustion"
    )


if __name__ == "__main__":
    main()
