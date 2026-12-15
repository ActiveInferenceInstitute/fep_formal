"""Finite-channel information checked against independent entropy calculations."""

import math
from decimal import Decimal, localcontext

import pytest

from fep_formal.methods import BoundaryProbeError, finite_channel_information


def entropy(law):
    return -math.fsum(value * math.log(value) for value in law if value)


def test_information_matches_output_entropy_minus_conditional_entropy():
    prior = (0.5, 0.25, 0.25)
    channel = ((0.25, 0.25, 0.5), (0.0, 1.0, 0.0), (0.5, 0.0, 0.5))
    marginal = (0.25, 0.375, 0.375)
    expected = entropy(marginal) - sum(
        mass * entropy(row) for mass, row in zip(prior, channel, strict=True)
    )
    assert finite_channel_information(prior, channel) == pytest.approx(
        expected, abs=1e-15
    )


def test_deterministic_channel_with_unused_and_zero_prior_only_outputs():
    prior = (0.25, 0.75, 0.0)
    channel = ((1.0, 0.0, 0.0, 0.0), (0.0, 1.0, 0.0, 0.0), (0.0, 0.0, 1.0, 0.0))
    assert finite_channel_information(prior, channel) == pytest.approx(entropy(prior))


@pytest.mark.parametrize(
    ("prior", "channel"),
    [
        ((0.1, 0.9), ((0.3, 0.7), (0.3, 0.7))),
        ((1.0, 0.0), ((0.3, 0.7, 0.0), (0.0, 0.0, 1.0))),
        ((0.5, 0.5), ((1.0,), (1 - 2**-40,))),
    ],
)
def test_uninformative_channels_have_zero_information(prior, channel):
    assert finite_channel_information(prior, channel) == 0.0


def test_tiny_positive_report_mass_is_not_a_support_failure():
    tiny = math.ulp(0.0)
    oracle = 0.5 * (1 - math.log(2) - math.log(tiny)) * tiny
    observed = finite_channel_information((1.0, tiny), ((1.0, 0.0), (0.5, 0.5)))
    assert observed == oracle


def test_a_nearby_channel_retains_its_quadratic_information():
    delta = 2.0**-38
    near = ((0.5 + delta, 0.5 - delta), (0.5 - delta, 0.5 + delta))
    observed = finite_channel_information((0.25, 0.75), near)
    # Fisher expansion around the common binary midpoint. The neglected
    # higher-order terms are below the tolerance at this scale.
    assert observed == pytest.approx(1.5 * delta**2, rel=1e-10, abs=0)


def test_weak_signal_avoids_signed_rounding_error():
    prior = (0.897822883602477, 0.10217711639752303)
    channel = (
        (0.5845859902235405, 0.4154140097764595),
        (0.5845860902235405, 0.4154139097764595),
    )

    def normalize(values):
        masses = tuple(map(Decimal.from_float, values))
        return tuple(value / sum(masses) for value in masses)

    def decimal_entropy(values):
        return -sum(value * value.ln() for value in values)

    with localcontext() as context:
        context.prec = 70
        weights = normalize(prior)
        rows = tuple(map(normalize, channel))
        marginal = tuple(
            sum(weight * value for weight, value in zip(weights, column, strict=True))
            for column in zip(*rows, strict=True)
        )
        expected = decimal_entropy(marginal) - sum(
            weight * decimal_entropy(row)
            for weight, row in zip(weights, rows, strict=True)
        )
    assert finite_channel_information(prior, channel) == pytest.approx(
        float(expected), abs=0, rel=1e-8
    )


@pytest.mark.parametrize(
    ("prior", "channel"),
    [
        ((), ()),
        ((1.0,), ()),
        ((0.5, 0.4), ((1.0,), (1.0,))),
        ((1.0,), ((),)),
        ((1.0, 0.0), ((1.0, 0.0), (1.0,))),
        ((1.0, 0.0), ((1.0, 0.0), (0.0, 0.8))),
        ((1.0, 0.0), ((1.0, 0.0), (-0.2, 1.2))),
        ((1.0, 0.0), ((1.0,), (math.nan,))),
        ((1.0, 0.0), ((1.0,), (math.inf,))),
        ((True,), ((1.0,),)),
        ((1.0,), ((True,),)),
    ],
)
def test_invalid_laws_and_dimensions_are_rejected(prior, channel):
    with pytest.raises(BoundaryProbeError):
        finite_channel_information(prior, channel)
