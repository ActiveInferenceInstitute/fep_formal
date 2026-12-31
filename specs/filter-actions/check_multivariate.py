"""Exact multichannel HMM checks by chronological scans and hidden path sums."""

from fractions import Fraction as F
from itertools import product

BITS = (0, 1)
ZERO, ONE = F(0), F(1)
PRIOR = (F(3, 4), F(1, 4))
# Probability of moving to state one, indexed by time and previous state.
MOVES = ((F(1, 4), F(3, 4)), (F(1, 8), F(5, 8)), (F(1, 3), F(7, 8)))
# Conditional probabilities of 00, 01, 10, 11, indexed by time and new state.
SENSORS = (
    ((F(1, 2), ZERO, ZERO, F(1, 2)), (F(1, 8), F(3, 8), F(3, 8), F(1, 8))),
    ((ONE, ZERO, ZERO, ZERO), (ZERO, F(1, 4), ZERO, F(3, 4))),
    ((F(1, 8), F(1, 8), F(1, 4), F(1, 2)), (F(1, 2), F(1, 8), F(1, 4), F(1, 8))),
)
Row = tuple[F, ...]
Word = tuple[int, ...]


def disagreement() -> None:
    prior = F(1, 4)
    predicted = (1 - prior) / 4 + prior * F(3, 4)
    joint, independent = [], []
    for s, mass in enumerate((1 - predicted, predicted)):
        row = SENSORS[0][s]
        x1, y0 = row[2] + row[3], row[0] + row[2]
        if (x1, y0) != (F(1, 2), F(1, 2)):
            raise ArithmeticError("marginals", s)
        joint.append(mass * row[2])
        independent.append(mass * x1 * y0)
    if sum(joint) != F(9, 64) or joint[1] / sum(joint) != 1:
        raise ArithmeticError("joint posterior")
    if independent[1] / sum(independent) != F(3, 8):
        raise ArithmeticError("independent posterior")
    print("Disagreement 10: posterior 1 with the joint, 3/8 with independent marginals")


def likelihood(row: Row, code: int, missing: bool) -> F:
    return row[code & 2] + row[(code & 2) + 1] if missing else row[code]


def scan(word: Word, missing: int) -> list[Row]:
    """Advance once per time, checking both orders and both point-mass fallbacks."""
    history: list[Row] = [PRIOR]
    for t, code in enumerate(word):
        last = history[-1]
        one = sum((last[i] * MOVES[t][i] for i in BITS), ZERO)
        new = []
        for s, mass in enumerate((sum(last, ZERO) - one, one)):
            row = SENSORS[t][s]
            weight = mass * likelihood(row, code, t == missing)
            if t != missing:
                # Vary the unobserved bit to sum over it.
                for flip in (1, 2):
                    marginal = row[code] + row[code ^ flip]
                    for fallback in (ZERO, ONE):
                        residual = row[code] / marginal if marginal else fallback
                        if mass * marginal * residual != weight:
                            raise ArithmeticError("split", word, t, s, flip)
            new.append(weight)
        history.append(tuple(new))
    return history


def normalize(word: Word, missing: int, raw: list[Row]) -> None:
    """Run the ordinary normalized filter until the first impossible reading."""
    p, z = PRIOR[1], ONE
    for t, code in enumerate(word):
        predicted = (1 - p) * MOVES[t][0] + p * MOVES[t][1]
        ones = predicted * likelihood(SENSORS[t][1], code, t == missing)
        zeros = (1 - predicted) * likelihood(SENSORS[t][0], code, t == missing)
        z *= ones + zeros
        if not z:
            if any(sum(row) for row in raw[t + 1 :]):
                raise ArithmeticError("impossible prefix", word, t)
            break
        p = ones / (ones + zeros)
        if raw[t + 1] != ((1 - p) * z, p * z):
            raise ArithmeticError("normalized filter", word, missing, t)


def check_record(word: Word, missing: int = -1) -> Row:
    """Compare forward times backward at every cut with direct path enumeration."""
    raw = scan(word, missing)
    normalize(word, missing, raw)
    joint = [[ZERO, ZERO] for _ in raw]
    for path in product(BITS, repeat=len(raw)):
        mass = PRIOR[path[0]]
        for t, code in enumerate(word):
            s = path[t + 1]
            trans = MOVES[t][path[t]]
            mass *= trans if s else 1 - trans
            # A hidden second bit contributes every value consistent with the first.
            row = SENSORS[t][s]
            if t == missing:
                mass *= sum((row[j] for j in range(4) if j // 2 == code // 2), ZERO)
            else:
                mass *= row[code]
        for t, s in enumerate(path):
            joint[t][s] += mass
    msg: Row = (ONE, ONE)
    for k in range(len(word), -1, -1):
        if [raw[k][s] * msg[s] for s in BITS] != joint[k]:
            raise ArithmeticError("smoothing", word, missing, k)
        if k:
            t = k - 1
            u, v = (
                msg[s] * likelihood(SENSORS[t][s], word[t], t == missing) for s in BITS
            )
            msg = tuple((1 - p) * u + p * v for p in MOVES[t])
    return tuple(joint[-1])


def records() -> None:
    if any(sum(row) != 1 or min(row) < 0 for sensor in SENSORS for row in sensor):
        raise ArithmeticError("sensor rows")
    full = {word: check_record(word) for word in product(range(4), repeat=3)}
    if sum(sum(row) for row in full.values()) != 1:
        raise ArithmeticError("record normalization")
    possible = useful = earlier = 0
    for t in range(3):
        for word in full:
            if word[t] % 2:
                continue
            masked = check_record(word, t)
            completions = [
                full[word[:t] + (word[t] + y,) + word[t + 1 :]] for y in BITS
            ]
            if masked != tuple(sum(row[s] for row in completions) for s in BITS):
                raise ArithmeticError("mixture", word, t)
            z = sum(masked, ZERO)
            if not z:
                continue
            possible += 1
            # Mismatch loss. A null completion contributes zero for either action.
            gain = (min(masked) - sum(min(row) for row in completions)) / z
            common = any(all(row[a] == max(row) for row in completions) for a in BITS)
            if gain < 0 or (gain == 0) != common:
                raise ArithmeticError("decision value", word, t)
            if gain > 0:
                useful += 1
                earlier += int(t < 2)
            if t == 1 and word == (2, 0, 1):
                weights = [sum(row, ZERO) / z for row in completions]
                posterior = [row[1] / sum(row, ZERO) for row in completions]
                if (
                    weights != [F(12, 17), F(5, 17)]
                    or posterior != [F(1, 3), F(7, 8)]
                    or masked[1] / z != F(67, 136)
                    or gain != F(15, 68)
                ):
                    raise ArithmeticError("middle-coordinate example")
    positive = sum(bool(sum(row)) for row in full.values())
    if (positive, possible, useful, earlier) != (48, 80, 16, 12):
        raise ArithmeticError("record counts", positive, possible, useful, earlier)
    print(f"Positive records: {positive}/64 complete, {possible}/96 masked")
    print(f"Positive recovery value in {useful} cases, {earlier} before the last time")
    print("10, 0?, 01: posterior 67/136 and recovery value 15/68")


if __name__ == "__main__":
    disagreement()
    records()
