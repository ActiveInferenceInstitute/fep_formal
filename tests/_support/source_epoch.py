"""Exact current-to-historical test views; never production evidence or execution."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from tests._support.series_review import (
    BELIEF_MODULES,
    FINITE_SERIES_MODULES,
    MARKET_MODULES,
    PORTFOLIO_MODULES,
)

TRANSITION_PATH = "tests/fixtures/source_epoch_20261026.json"
TRANSITION_SHA256 = "a0a9f208c9bb721361c328c76ee093974ea9922dd1dd035ba04559872e831049"
MANIFEST = "src/fep_lean/formal/manifest.py"
_SCALAR = "src/fep_lean/formal/scalar_gaussian_semigroup.lean"
_H3_COST_FEEDBACK = "src/fep_lean/formal/compositions/h3_case_study_cost_feedback.lean"
_AGENCY_MANIFEST_SHA256 = (
    "03562ac1f521e619f55a8f1b0fba3610cf33a44d0e240a46ccc48abbcb8fe547"
)
_SERIES_MANIFEST_SHA256 = (
    "d9147f5b9819d0e1b5124ad5a703af8b9a5369ac57a48b8884cd18f9169fae42"
)


_BELIEF_MANIFEST_SHA256 = (
    "90ba3a7b1e2aa2f131b294de9322a3a30aa2267707fa7788a990025251cd99e0"
)
_BELIEF_AGGREGATE_SHA256 = (
    "6fec9153b9ce325a4bb32ec597f711f8eb61734dc24e5f5ffdc171ecb2110ace"
)


_MARKET_MANIFEST_SHA256 = (
    "b375efb3e422b9af67ab8c154eb5b2fa55e02baecb98d4a07d49988483ef386c"
)
_MARKET_AGGREGATE_SHA256 = (
    "2c36e88c65dff2cfc69521f5a50476a25dfa1739d21ec403d96bcb83cb537339"
)


_COMBINED_MANIFEST_SHA256 = (
    "605c1c80281cf91f485a2fc939294b84bf1ce595ea5bb40707279a488359d162"
)
_RESOLUTION_MANIFEST_SHA256 = (
    "11f5ab56def02426d0c8a297788212369e8be052662fed6f9a5e74289aebd401"
)
_PORTFOLIO_MANIFEST_SHA256 = (
    "23c41b1fb62093917ad3d5b2f58ea48764e83f5e0f61573529beafc7c2b0f3df"
)
_PORTFOLIO_AGGREGATE_SHA256 = (
    "d2baf2b5a138fcbc369c731d3bf60b35e083bfc199c81f4cdaf6028a6e2e06c3"
)


def _sha(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _transition(root: Path) -> dict:
    raw = (root / TRANSITION_PATH).read_bytes()
    assert _sha(raw) == TRANSITION_SHA256, "static source transition identity changed"
    data = json.loads(raw)
    assert data["kind"] == "exact-source-epoch-static-test-adapter"
    assert (
        data["native_execution"]
        is data["scientific_acceptance"]
        is data["historical_evidence_renewed"]
        is False
    )
    return data


def current_source_path(relative: str) -> str:
    """Resolve a frozen source-epoch ID at its maintained package path."""
    return relative.replace("src/fep_lean/", "src/fep_formal/", 1)


def before_resolution_manifest(raw: bytes) -> bytes:
    """Reverse the exact shared foundations in either reviewed manifest."""
    expected = {
        _RESOLUTION_MANIFEST_SHA256: _AGENCY_MANIFEST_SHA256,
        _COMBINED_MANIFEST_SHA256: _PORTFOLIO_MANIFEST_SHA256,
    }
    digest = _sha(raw)
    assert digest in expected, "unexpected resolution manifest"
    start = raw.index(b'    FormalModule(\n        resource="state_resolution.lean"')
    stop = raw.index(
        b'    FormalModule(\n        resource="compositions/core.lean"', start
    )
    prior = raw[:start] + raw[stop:]
    assert _sha(prior) == expected[digest]
    return prior


def before_portfolio_manifest(raw: bytes) -> bytes:
    """Authenticate the seven portfolio owners and the complete prior roster."""
    if _sha(raw) == _COMBINED_MANIFEST_SHA256:
        raw = before_resolution_manifest(raw)
    assert _sha(raw) == _PORTFOLIO_MANIFEST_SHA256, "portfolio manifest changed"
    rows = "".join(
        "    FormalModule(\n"
        f'        resource="compositions/{module}.lean",\n'
        f'        lean_module="FepSketches.compositions.{module}",\n'
        "        role=FormalModuleRole.COMPOSITION,\n"
        f'        declaration_namespace="{namespace}",\n'
        "    ),\n"
        for module, (namespace, _, _) in PORTFOLIO_MODULES.items()
    ).encode()
    assert raw.count(rows) == 1
    prior = raw.replace(rows, b"", 1)
    assert _sha(prior) == _MARKET_MANIFEST_SHA256
    return prior


def before_portfolio_aggregate(raw: bytes) -> bytes:
    """Check the companion import-only file separately from historical custody."""
    assert _sha(raw) == _PORTFOLIO_AGGREGATE_SHA256, "portfolio aggregate changed"
    imports = "".join(
        f"public import FepSketches.compositions.{module}\n"
        for module in PORTFOLIO_MODULES
    ).encode()
    assert raw.count(imports) == 1
    prior = raw.replace(imports, b"", 1)
    assert _sha(prior) == _MARKET_AGGREGATE_SHA256
    return prior


def before_market_manifest(raw: bytes) -> bytes:
    """Authenticate the seven market and report owners and the complete prior roster."""
    assert _sha(raw) == _MARKET_MANIFEST_SHA256, "market manifest changed"
    rows = "".join(
        "    FormalModule(\n"
        f'        resource="compositions/{module}.lean",\n'
        f'        lean_module="FepSketches.compositions.{module}",\n'
        "        role=FormalModuleRole.COMPOSITION,\n"
        f'        declaration_namespace="{namespace}",\n'
        "    ),\n"
        for module, (namespace, _, _) in MARKET_MODULES.items()
    ).encode()
    assert raw.count(rows) == 1
    prior = raw.replace(rows, b"", 1)
    assert _sha(prior) == _BELIEF_MANIFEST_SHA256
    return prior


def before_market_aggregate(raw: bytes) -> bytes:
    """Check the companion import-only file separately from historical custody."""
    assert _sha(raw) == _MARKET_AGGREGATE_SHA256, "market aggregate changed"
    imports = "".join(
        f"public import FepSketches.compositions.{module}\n"
        for module in MARKET_MODULES
    ).encode()
    assert raw.count(imports) == 1
    prior = raw.replace(imports, b"", 1)
    assert _sha(prior) == _BELIEF_AGGREGATE_SHA256
    return prior


def before_belief_manifest(raw: bytes) -> bytes:
    """Authenticate the twelve additional belief owners and the complete prior roster."""
    assert _sha(raw) == _BELIEF_MANIFEST_SHA256, "belief manifest changed"
    rows = "".join(
        "    FormalModule(\n"
        f'        resource="compositions/{module}.lean",\n'
        f'        lean_module="FepSketches.compositions.{module}",\n'
        "        role=FormalModuleRole.COMPOSITION,\n"
        f'        declaration_namespace="{namespace}",\n'
        "    ),\n"
        for module, (namespace, _, _) in BELIEF_MODULES.items()
    ).encode()
    assert raw.count(rows) == 1
    prior = raw.replace(rows, b"", 1)
    assert _sha(prior) == _SERIES_MANIFEST_SHA256
    return prior


def before_belief_aggregate(raw: bytes) -> bytes:
    """Check the companion import-only file separately from historical custody."""
    assert _sha(raw) == _BELIEF_AGGREGATE_SHA256, "belief aggregate changed"
    imports = "".join(
        f"public import FepSketches.compositions.{module}\n"
        for module in BELIEF_MODULES
    ).encode()
    assert raw.count(imports) == 1
    prior = raw.replace(imports, b"", 1)
    assert (
        _sha(prior)
        == "b61257652622d44992ac96e362bd2a9a75b032449f494435d55cdc956efcb16e"
    )
    return prior


def before_series_manifest(raw: bytes) -> bytes:
    """Authenticate the seven contiguous owner rows and the complete prior roster."""
    assert _sha(raw) == _SERIES_MANIFEST_SHA256, "series manifest changed"
    rows = "".join(
        "    FormalModule(\n"
        f'        resource="compositions/{module}.lean",\n'
        f'        lean_module="FepSketches.compositions.{module}",\n'
        "        role=FormalModuleRole.COMPOSITION,\n"
        f'        declaration_namespace="{namespace}",\n'
        "    ),\n"
        for module, (namespace, _, _) in FINITE_SERIES_MODULES.items()
    ).encode()
    assert raw.count(rows) == 1
    prior = raw.replace(rows, b"", 1)
    assert _sha(prior) == _AGENCY_MANIFEST_SHA256
    return prior


def before_series_aggregate(raw: bytes) -> bytes:
    """Check the companion import-only file separately from historical custody."""
    assert (
        _sha(raw) == "b61257652622d44992ac96e362bd2a9a75b032449f494435d55cdc956efcb16e"
    ), "series aggregate changed"
    imports = "".join(
        f"public import FepSketches.compositions.{module}\n"
        for module in FINITE_SERIES_MODULES
    ).encode()
    assert raw.count(imports) == 1
    prior = raw.replace(imports, b"", 1)
    assert (
        _sha(prior)
        == "592fcfd4fd8b365a8fcf7b4c5231908bf88dead1513df4f2f92e232bce89b239"
    )
    return prior


def before_agency_manifest(raw: bytes) -> bytes:
    """Reverse only the reviewed series and agency additions in historical views."""
    if _sha(raw) in {_COMBINED_MANIFEST_SHA256, _RESOLUTION_MANIFEST_SHA256}:
        raw = before_resolution_manifest(raw)
    if _sha(raw) == _PORTFOLIO_MANIFEST_SHA256:
        raw = before_portfolio_manifest(raw)
    if _sha(raw) == _MARKET_MANIFEST_SHA256:
        raw = before_market_manifest(raw)
    if _sha(raw) == _BELIEF_MANIFEST_SHA256:
        raw = before_belief_manifest(raw)
    if _sha(raw) == _SERIES_MANIFEST_SHA256:
        raw = before_series_manifest(raw)
    if _sha(raw) != _AGENCY_MANIFEST_SHA256:
        return raw
    start = raw.index(b'    FormalModule(\n        resource="jet_transport.lean"')
    stop = raw.index(
        b'    FormalModule(\n        resource="compositions/core.lean"', start
    )
    prior = raw[:start] + raw[stop:]
    assert (
        _sha(prior)
        == "6dc70d9154cc4362df3cc9f450771aea124d2ceb876c4e81c8013bdd963b6b75"
    )
    return prior


def _epoch_postimage(relative: str, raw: bytes) -> bytes:
    """Reverse the package move and subsequent reviewed Lean 4.36 and 4.37 edits."""
    if relative == MANIFEST:
        raw = before_agency_manifest(raw)
    digest = _sha(raw)
    if relative == _SCALAR and digest == (
        "cdf2ef5c2912bfa481e276895d3810c1b04d79dec7e6c922f15e2130b78b26ff"
    ):
        return raw.replace(
            b"(hOne.sub (model.decay_tendsto_zero.pow 2)) using 1\n  norm_num\n",
            b"(hOne.sub (model.decay_tendsto_zero.pow 2)) using 1\n  all_goals norm_num\n",
            1,
        )
    if relative == _H3_COST_FEEDBACK and digest == (
        "95ff41cd3f89db6aeb7373c3b8b11e6b6a1063d44d06097b9fdc554727087c13"
    ):
        # Restore the exact 4.36 argument order at the six affected sites.
        for term in ("(-(1 / 2 : ℝ))", "(-1 : ℝ)", "(-2 * (time : ℝ))"):
            exponent = term.encode()
            raw = raw.replace(
                b"Real.exp_natCast_mul 2 " + exponent,
                b"Real.exp_nat_mul " + exponent + b" 2",
            )
        digest = _sha(raw)
        assert (
            digest == "fa7ef6448d44eaedb3e7c9f0d1fbebb82c8bbd2e58fa9bed6308462910816e20"
        )
    if relative == _H3_COST_FEEDBACK and digest == (
        "fa7ef6448d44eaedb3e7c9f0d1fbebb82c8bbd2e58fa9bed6308462910816e20"
    ):
        return raw.replace(
            b"tripleLinear, forwardCoordinateCoefficient, Fin.sum_univ_three]\n  ring\n",
            b"tripleLinear, forwardCoordinateCoefficient, Fin.sum_univ_three]\n  all_goals ring\n",
            1,
        )
    if relative == MANIFEST and digest in {
        "6dc70d9154cc4362df3cc9f450771aea124d2ceb876c4e81c8013bdd963b6b75",
        "997620c550ac2b5ffc256cd173042afa4dc507af60a5b2e94ee069929fb1de1a",
    }:
        from tests._support.lean435_migration import _FACTORIZED_OWNER_BLOCK

        return (
            raw.replace(
                b"from fep_formal.lean_source import ",
                b"from fep_lean.lean_source import ",
                1,
            )
            .replace(b'"fep_formal"', b'"fep_lean"')
            .replace(
                b"  # noqa: UP042 - Preserve the public Enum string representation.",
                b"",
                1,
            )
            .replace(_FACTORIZED_OWNER_BLOCK, b"", 1)
        )
    return raw


def authenticate_h3_partition(root: Path) -> None:
    """Reconstruct the exact pre-split monolith before any historical replay."""
    partition = _transition(root)["h3_partition"]
    facade = root / current_source_path(partition["facade_path"])
    assert (
        not facade.is_symlink()
        and _sha(facade.read_bytes()) == partition["facade_sha256"]
    ), "H3 facade changed"
    reconstructed = partition["original_prefix"].encode()
    for part in partition["parts"]:
        path = root / current_source_path(part["path"])
        assert not path.is_symlink(), "H3 leaf symlink"
        raw = _epoch_postimage(part["path"], path.read_bytes())
        assert _sha(raw) == part["sha256"], "H3 leaf identity changed"
        prefix, suffix = part["prefix"].encode(), part["suffix"].encode()
        assert raw.startswith(prefix) and raw.endswith(suffix)
        body = raw[len(prefix) : len(raw) - len(suffix)]
        assert _sha(body) == part["body_sha256"], "H3 proof fragment changed"
        reconstructed += body
    reconstructed += partition["original_suffix"].encode()
    assert _sha(reconstructed) == partition["original_sha256"], (
        "H3 monolith reconstruction changed"
    )


def predecessor_source(root: Path, relative: str, live: bytes) -> bytes:
    """Authenticate an exact approved postimage before returning static history."""
    transition = _transition(root)
    pair = transition["pairs"][relative]
    assert _sha(_epoch_postimage(relative, live)) == pair["after_sha256"], (
        f"unrecognized current source epoch: {relative} "
        f"(current path: {current_source_path(relative)})"
    )
    if relative == MANIFEST:
        authenticate_h3_partition(root)
    before = pair["before_text"].encode()
    assert len(before) == pair["before_size"] and _sha(before) == pair["before_sha256"]
    return before


def recognized_postimage(root: Path, relative: str, live: bytes) -> bool:
    """Recognize only this named transition; callers retain all other refusals."""
    return (
        _sha(_epoch_postimage(relative, live))
        == _transition(root)["pairs"][relative]["after_sha256"]
    )


def historical_h3_owner_view(declarations: dict, root: Path) -> dict:
    """Return a copied historical comparison view; never mutate live results."""
    transition = _transition(root)
    authenticate_h3_partition(root)
    moves = transition["h3_theorem_relocations"]
    current_names = {
        name for name in declarations if name.startswith("FEPComposed.H3CaseStudy.")
    }
    assert current_names == set(moves), "H3 declaration membership changed"
    result = dict(declarations)
    for name, move in moves.items():
        assert declarations[name]["source_owner"] == current_source_path(
            move["after_owner"]
        ), "H3 theorem owner changed"
        assert (
            _sha(declarations[name]["statement"].encode()) == move["statement_sha256"]
        ), "H3 statement changed"
        result[name] = {**declarations[name], "source_owner": move["before_owner"]}
    return result
