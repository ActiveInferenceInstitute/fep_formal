"""The GEO-INFER notation bridge checker fails closed on every drift class."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest
import yaml

REPO_ROOT = Path(__file__).resolve().parents[1]
SLICE = REPO_ROOT / "specs" / "geo-infer-notation-bridge"
if str(SLICE) not in sys.path:
    sys.path.insert(0, str(SLICE))

from check_geo_notation_bridge import MAP_REL, ROOT, main, validate_map

MATURITY = "config/theorem_maturity.yaml"
MAP = "specs/geo-infer-notation-bridge/data/notation-map.yaml"
VALID_ANCHOR = (
    "GEO-INFER-ACT/src/geo_infer_act/core/free_energy.py::FreeEnergyCalculator"
)


def entry(topic_id: str = "fep-002", symbol: str = "fep002_vfe_ge_surprisal") -> dict:
    return {
        "concept": "variational free energy",
        "fep_lean": {"topic_id": topic_id, "symbol": symbol},
        "geo_anchor": VALID_ANCHOR,
        "correspondence": "Correspondence of the bound construct; not a proof claim.",
        "reference": "Friston (2010), Nature Reviews Neuroscience 11(7)",
    }


def maturity_payload() -> dict:
    return {
        "schema_version": 2,
        "topics": [
            {
                "id": "fep-002",
                "primary_theorem": "fep002_vfe_ge_surprisal",
                "supporting_theorems": ["fep002_prob_measure_univ"],
                "boundary_theorems": [],
            },
            {
                "id": "fep-021",
                "primary_theorem": "fep021_efe_epistemic_balance",
                "supporting_theorems": [],
                "boundary_theorems": [],
            },
        ],
    }


def stage(root: Path, entries: list) -> Path:
    """Stage a minimal checkout with a map and maturity file under *root*."""
    (root / "specs" / "geo-infer-notation-bridge" / "data").mkdir(
        parents=True, exist_ok=True
    )
    (root / "config").mkdir(exist_ok=True)
    (root / MATURITY).write_text(yaml.safe_dump(maturity_payload()), encoding="utf-8")
    (root / MAP).write_text(
        yaml.safe_dump({"schema_version": 1, "entries": entries}, sort_keys=False),
        encoding="utf-8",
    )
    return root


def test_repository_map_validates_clean() -> None:
    assert validate_map(REPO_ROOT) == []


def test_cli_root_resolves_to_checkout() -> None:
    """The advertised CLI command resolves this checkout and its real map."""
    assert (ROOT / "pyproject.toml").is_file()
    assert (ROOT / MAP_REL).is_file()


def test_cli_main_check_is_the_registered_gate(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """The AGENTS-registered command exits 0 with its OK line on stdout."""
    assert main(["--check"]) == 0
    assert "notation rows validated" in capsys.readouterr().out


def test_unknown_topic_id_is_drift(tmp_path: Path) -> None:
    defects = validate_map(stage(tmp_path, [entry(topic_id="fep-999")]))
    assert any(
        "topic id not present in config/theorem_maturity.yaml" in defect
        for defect in defects
    )


def test_symbol_absent_from_maturity_surface_is_drift(tmp_path: Path) -> None:
    defects = validate_map(stage(tmp_path, [entry(symbol="fep999_madeUpTheorem")]))
    assert any(
        "does not appear in the maturity surface" in defect for defect in defects
    )


def test_supporting_theorem_symbols_are_accepted(tmp_path: Path) -> None:
    defects = validate_map(stage(tmp_path, [entry(symbol="fep002_prob_measure_univ")]))
    assert defects == []


@pytest.mark.parametrize(
    "anchor",
    [
        "GEO-INFER-ACT/src/geo_infer_act/core/free_energy.py",  # no ::Symbol
        "GEO-INFER-ACT/src/geo_infer_act/core/free_energy.py::free energy",  # space
        "GEO-INFER-ACT/src/geo_infer_act/core/free_energy.py::9Calc",  # bad symbol
        "GEO-INFER-act/src/geo_infer_act/core/free_energy.py::FreeEnergyCalculator",  # lowercase module
        "GEO-INFER-ACT/src/geo_infer_act/core/free_energy.txt::Calc",  # not .py
        "docs/gnn/gnn_syntax.md::GNNSection",  # wrong repo grammar
    ],
)
def test_anchor_grammar_violations_are_drift(tmp_path: Path, anchor: str) -> None:
    bad = entry()
    bad["geo_anchor"] = anchor
    defects = validate_map(stage(tmp_path, [bad]))
    assert any("does not match" in defect for defect in defects), anchor


def test_schema_version_drift_is_reported(tmp_path: Path) -> None:
    root = stage(tmp_path, [entry()])
    text = (root / MAP).read_text(encoding="utf-8")
    text = text.replace("schema_version: 1", "schema_version: 2")
    (root / MAP).write_text(text, encoding="utf-8")
    defects = validate_map(root)
    assert any("schema_version" in defect for defect in defects)


def test_missing_entry_key_is_drift(tmp_path: Path) -> None:
    bad = entry()
    del bad["reference"]
    defects = validate_map(stage(tmp_path, [bad]))
    assert any("keys" in defect for defect in defects)


def test_duplicate_topic_id_is_drift(tmp_path: Path) -> None:
    defects = validate_map(stage(tmp_path, [entry(), entry()]))
    assert any("duplicate topic id" in defect for defect in defects)


def test_unsorted_entries_are_drift(tmp_path: Path) -> None:
    defects = validate_map(
        stage(
            tmp_path,
            [
                entry(topic_id="fep-021", symbol="fep021_efe_epistemic_balance"),
                entry(),
            ],
        )
    )
    assert any("sorted by topic_id" in defect for defect in defects)


def test_unreadable_map_fails_closed(tmp_path: Path) -> None:
    root = stage(tmp_path, [entry()])
    (root / MAP).write_text("{a: [b: c}", encoding="utf-8")
    defects = validate_map(root)
    assert any("unreadable notation map" in defect for defect in defects)


def test_unreadable_maturity_fails_closed(tmp_path: Path) -> None:
    root = stage(tmp_path, [entry()])
    (root / MATURITY).write_text("{a: [b: c}", encoding="utf-8")
    defects = validate_map(root)
    assert any("theorem_maturity.yaml: unreadable" in defect for defect in defects)


def test_checker_output_is_deterministic(tmp_path: Path) -> None:
    stage(tmp_path, [entry()])
    assert validate_map(tmp_path) == validate_map(tmp_path) == []


@pytest.mark.parametrize("file", [MAP, MATURITY])
def test_duplicate_yaml_keys_are_drift(tmp_path: Path, file: str) -> None:
    root = stage(tmp_path, [entry()])
    path = root / file
    text = path.read_text(encoding="utf-8")
    schema_line = next(
        line for line in text.splitlines() if line.startswith("schema_version:")
    )
    path.write_text(text + schema_line + "\n", encoding="utf-8")
    assert validate_map(root)


@pytest.mark.parametrize("field", ["topic_id", "symbol"])
@pytest.mark.parametrize("value", [None, "", " ", 123, ["text"]])
def test_fep_bindings_require_nonempty_strings(tmp_path: Path, field, value) -> None:
    row = entry()
    row["fep_lean"][field] = value
    assert validate_map(stage(tmp_path, [row]))


@pytest.mark.parametrize("nested", [False, True])
def test_mixed_entry_key_types_are_drift(tmp_path: Path, nested: bool) -> None:
    row = entry()
    target = row["fep_lean"] if nested else row
    target[123] = "unexpected"
    assert validate_map(stage(tmp_path, [row]))


@pytest.mark.parametrize(
    ("file", "version"), [(MAP, True), (MAP, 1.0), (MATURITY, True), (MATURITY, 2.0)]
)
def test_schema_requires_an_exact_integer(tmp_path: Path, file: str, version) -> None:
    root = stage(tmp_path, [entry()])
    path = root / file
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    data["schema_version"] = version
    path.write_text(yaml.safe_dump(data), encoding="utf-8")
    assert validate_map(root)


@pytest.mark.parametrize("duplicate", ["topic", "symbol"])
def test_duplicate_maturity_topics_or_symbols_are_drift(
    tmp_path: Path, duplicate: str
) -> None:
    root = stage(tmp_path, [entry()])
    data = maturity_payload()
    first = data["topics"][0]
    if duplicate == "topic":
        data["topics"].append(first.copy())
    else:
        first["supporting_theorems"].append(first["primary_theorem"])
    (root / MATURITY).write_text(yaml.safe_dump(data), encoding="utf-8")
    assert validate_map(root)


@pytest.mark.parametrize(
    ("field", "value"),
    [
        ("primary_theorem", ["fep002_vfe_ge_surprisal"]),
        ("primary_theorem", 123),
        ("supporting_theorems", "fep002_prob_measure_univ"),
        ("supporting_theorems", ["fep002_prob_measure_univ", 123]),
        ("boundary_theorems", {"fep002_prob_measure_univ": True}),
    ],
)
def test_maturity_symbol_fields_reject_bad_types(tmp_path: Path, field, value) -> None:
    root = stage(tmp_path, [entry(symbol="fep002_prob_measure_univ")])
    data = maturity_payload()
    data["topics"][0][field] = value
    (root / MATURITY).write_text(yaml.safe_dump(data), encoding="utf-8")
    assert validate_map(root)


@pytest.mark.parametrize("segment", ["../", "./", "/", "\n"])
def test_anchor_rejects_noncanonical_paths(tmp_path: Path, segment: str) -> None:
    row = entry()
    row["geo_anchor"] = (
        VALID_ANCHOR + segment
        if segment == "\n"
        else VALID_ANCHOR.replace("/core/", f"/core/{segment}")
    )
    assert validate_map(stage(tmp_path, [row]))


@pytest.mark.parametrize("file", [MAP, MATURITY])
def test_invalid_utf8_is_reported_without_traceback(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    file: str,
) -> None:
    root = stage(tmp_path, [entry()])
    (root / file).write_bytes(b"\xff\n")
    defects = validate_map(root)
    assert defects and all(isinstance(defect, str) for defect in defects)

    monkeypatch.setattr("check_geo_notation_bridge.ROOT", root)
    assert main(["--check"]) == 1
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "MISMATCH:" in captured.err
    assert "Traceback" not in captured.err


def test_unexpected_top_level_field_is_reported(tmp_path: Path) -> None:
    root = stage(tmp_path, [entry()])
    with (root / MAP).open("a", encoding="utf-8") as stream:
        stream.write("entry: []\n")
    assert any("schema_version and entries" in defect for defect in validate_map(root))


def test_nested_duplicate_symbol_is_not_overwritten(tmp_path: Path) -> None:
    root = stage(tmp_path, [entry()])
    path = root / MAP
    text = path.read_text(encoding="utf-8")
    path.write_text(
        text.replace("    symbol:", "    symbol: wrong\n    symbol:"), encoding="utf-8"
    )
    assert any(
        "duplicate YAML key" in defect and "symbol" in defect
        for defect in validate_map(root)
    )
