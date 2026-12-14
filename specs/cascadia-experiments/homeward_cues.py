"""Exact first-observation arithmetic for verified Homeward model pairs."""

from __future__ import annotations

import math
from decimal import Decimal
from fractions import Fraction

# GEO saves the agent's posterior and F in float64, separately from pymdp scores.
TRACE_TOLERANCE = 1e-12


def ratio(value: Fraction) -> dict[str, int]:
    return {"numerator": value.numerator, "denominator": value.denominator}


def compare_distribution(field, step, expected):
    """Support (including all zeros) must agree even below the numerical tolerance."""
    saved = step.get(field)
    if not isinstance(saved, list) or len(saved) != len(expected):
        raise ValueError(f"invalid first {field} length")
    for i, (number, exact) in enumerate(zip(saved, expected, strict=True)):
        if not (
            type(number) in (int, Decimal)
            and 0 <= number <= 1
            and (number == 0) == (exact == 0)
            and abs(float(number) - float(exact)) <= TRACE_TOLERANCE
        ):
            raise ValueError(f"first {field} differs at cell {i}")


def first_update(agent, process, ids, step):
    """Use the agent's prior for inference and the known true start for sampling."""
    cue = step["observation"]
    if type(cue) is not int or not 0 <= cue < len(agent["A"]):
        raise ValueError("invalid first cue")
    process_likelihood = Fraction(process["A"][cue][0])
    if process_likelihood <= 0:
        raise ValueError("impossible process cue")
    prior = [Fraction(p) for p in agent["D"]]
    likelihood = [Fraction(p) for p in agent["A"][cue]]
    joint = [d * a for d, a in zip(prior, likelihood, strict=True)]
    evidence = sum(joint)
    if evidence <= 0:
        raise ValueError("zero agent predictive evidence")
    posterior = [p / evidence for p in joint]
    compare_distribution("prior", step, prior)
    compare_distribution("posterior", step, posterior)
    energy = step.get("free_energy")
    if not (
        type(energy) in (int, Decimal)
        and abs(float(energy) + math.log(evidence)) <= TRACE_TOLERANCE
    ):
        raise ValueError("first free energy differs from negative log evidence")

    return {
        "cue": cue,
        "true_start_h3": ids[0],
        "process_cue_given_start": ratio(process_likelihood),
        "agent_evidence": ratio(evidence),
        "agent_by_h3": {
            h3: {
                "index": i,
                "prior": ratio(prior[i]),
                "likelihood": ratio(likelihood[i]),
                "joint": ratio(joint[i]),
                "posterior": ratio(posterior[i]),
            }
            for i, h3 in enumerate(ids)
            if prior[i]
        },
    }
