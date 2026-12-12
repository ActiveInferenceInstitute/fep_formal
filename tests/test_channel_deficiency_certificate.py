"""Portable JSON and arithmetic checks for the directed-deficiency certificate."""

import json
from fractions import Fraction
from pathlib import Path

import pytest

from fep_formal import cli
from fep_formal.methods import ChannelDeficiencyCertificate

FIXTURE = (
    Path(__file__).resolve().parents[1]
    / "specs/finite-map-information/rectangular-deficiency.json"
)


def test_real_cli_emits_a_standalone_certificate(capsys):
    source = "[[1,1],[1,1]]"
    target = "[[3,1,0],[0,1,3]]"
    args = ["methods", "channel-deficiency", "--source", source, "--target", target]
    assert cli.main([*args, "--certificate"]) == 0
    emitted = capsys.readouterr().out
    parsed = ChannelDeficiencyCertificate.from_json(emitted)
    assert parsed.distance == Fraction(3, 8)
    assert parsed.source == ((1, 1), (1, 1))
    assert parsed.target == ((3, 1, 0), (0, 1, 3))
    assert parsed == ChannelDeficiencyCertificate.from_json(parsed.to_json())
    # The fixture remains a valid proof even if simplex later selects a different optimum.
    assert (
        ChannelDeficiencyCertificate.from_json(FIXTURE.read_bytes()).distance
        == parsed.distance
    )
    assert cli.main(args) == 0
    assert json.loads(capsys.readouterr().out)["result"]["distance"] == {
        "numerator": 3,
        "denominator": 8,
    }


def test_gnn_single_to_pair_certificate_encodes_conditional_product():
    certificate = ChannelDeficiencyCertificate.from_json(
        FIXTURE.with_name("gnn-one-to-two-deficiency.json").read_bytes()
    )
    assert certificate.source == ((6, 2, 0), (1, 3, 4))
    assert certificate.target == tuple(
        tuple(x * y for x in row for y in row) for row in certificate.source
    )
    assert certificate.distance == Fraction(19, 160)


def test_rescaled_matrices_payoffs_and_distinct_simulator_round_trip():
    record = json.loads(FIXTURE.read_bytes())
    record["postprocessor"] = [[3, 2, 3], [3, 2, 3]]
    for key, factor in (("source", 5), ("target", 7), ("postprocessor", 2)):
        record[key] = [[x * factor for x in row] for row in record[key]]
    record["payoffs"] = [
        [2 + 3 * x for x in record["payoffs"][0]],
        [6 + 3 * x for x in record["payoffs"][1]],
    ]
    cert = ChannelDeficiencyCertificate.from_json(json.dumps(record))
    assert cert.distance == Fraction(3, 8)
    assert json.loads(cert.to_json()) == record


@pytest.mark.parametrize(
    ("field", "bad"),
    [
        ("schema", 1),
        ("schema", "fep-formal.channel-deficiency/v2"),
        ("source", [[], []]),
        ("source", [[0, 0], [0, 0]]),
        ("source", [[1, 1], [1, 1, 1]]),
        ("source", [[1, 1], [0, 1]]),
        ("target", [[3, 1, 0]]),
        ("target", [[3, 1, 0], [-1, 1, 4]]),
        ("postprocessor", [[1, 1], [1, 1]]),
        ("postprocessor", [[0, 1, 3], [0, 1, 3]]),
        ("payoffs", [[1, 1, 0], [0, 0, False]]),
        ("payoffs", [[1, 1, 0], [0, 0, 1.0]]),
        ("payoffs", [[0, 0, 0], [0, 0, 0]]),
        ("payoffs", "by native_decide"),
        ("distance", {"numerator": 3, "denominator": 0}),
        ("distance", {"numerator": 6, "denominator": 16}),
        ("distance", {"numerator": True, "denominator": 8}),
        ("distance", {"numerator": 3, "denominator": 4}),
        ("distance", {"numerator": -3, "denominator": 8}),
        ("distance", {"numerator": 9, "denominator": 8}),
        ("distance", "import MyReplacement"),
    ],
)
def test_invalid_certificates_fail_before_proof_emission(field, bad):
    record = json.loads(FIXTURE.read_bytes())
    record[field] = bad
    with pytest.raises(ValueError):
        ChannelDeficiencyCertificate.from_json(json.dumps(record))


def test_schema_rejects_additional_missing_duplicate_and_nonfinite_fields():
    original = FIXTURE.read_text()
    record = json.loads(original)
    for missing in record:
        with pytest.raises(ValueError):
            ChannelDeficiencyCertificate.from_json(
                json.dumps({k: v for k, v in record.items() if k != missing})
            )
    for extra in ("imports", "lean", "source_denominator"):
        with pytest.raises(ValueError):
            ChannelDeficiencyCertificate.from_json(
                json.dumps(record | {extra: "injected"})
            )
    with pytest.raises(ValueError, match="duplicate"):
        ChannelDeficiencyCertificate.from_json(
            original.replace('"numerator": 3', '"numerator": 3, "numerator": 2')
        )
    with pytest.raises(ValueError, match="nonfinite"):
        ChannelDeficiencyCertificate.from_json(
            original.replace('"numerator": 3', '"numerator": NaN')
        )


def test_portable_bytes_use_utf8():
    document = FIXTURE.read_text()
    for encoding in ("utf-16", "utf-32", "utf-8-sig"):
        with pytest.raises(ValueError):
            ChannelDeficiencyCertificate.from_json(document.encode(encoding))


def test_constant_rewards_cannot_certify_the_rectangular_optimum():
    from fep_formal.methods import check_channel_deficiency

    p = [[1, 1], [1, 1]]
    q = [[3, 1, 0], [0, 1, 3]]
    k = [[3, 2, 3], [3, 2, 3]]
    zero = check_channel_deficiency(p, q, k, [[2, 2, 2], [5, 5, 5]])
    sharp = check_channel_deficiency(p, q, k, [[1, 1, 0], [0, 0, 1]])
    assert zero.lower_bound == 0
    assert zero.upper_bound == sharp.upper_bound == sharp.lower_bound == Fraction(3, 8)
