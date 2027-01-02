# GEO_INFER notation bridge slice

The [notation map](data/notation-map.yaml) connects FEP_Formal theorem
symbols to Python classes and functions in GEO_INFER. Start with the
[local checker](#operations) to validate the map. Then
[check the Python declarations in GEO_INFER](#verify-the-python-declarations)
at the published companion revision.

See the [GNN bridge design](../../docs/design/gnn-bridge/README.md)
for the review criteria.

## What the map checks

The [checker](check_geo_notation_bridge.py) matches each topic and theorem
symbol to a single primary, supporting or boundary role in
[the maturity catalog](../../config/theorem_maturity.yaml). It checks the
grammar of each GEO_INFER anchor without opening a sibling checkout.
The map covers a reviewed subset of the constructs discussed in
`GEO-INFER-ACT/docs/fep_lean_notation_bridge.md`. Add a row only after
reviewing the assumptions on both sides.

A notation row cannot establish that Lean proves a Python implementation.
Review native compilation, semantic assumptions, numerical results and
Python execution separately. The [Cascadia example](#compare-the-smith-river-inputs)
shows how to check whether two implementations used the same inputs.

## Anchor grammar

```
GEO-INFER-<MOD>/<repo-relative path>::<Symbol>
```

- `<MOD>` starts with an uppercase ASCII letter and may contain uppercase
  letters, digits and hyphens. `GEO-INFER-ACT` is one module directory in
  the GEO_INFER repository.
- `<repo-relative path>` is a POSIX path from that module directory to a
  Python source file ending in `.py`, such as
  `src/geo_infer_act/core/free_energy.py`. Segments use ASCII letters,
  digits, underscores, dots and hyphens. Empty segments and the segments
  `.` and `..` are invalid.
- `<Symbol>` is a top-level Python class or function name. It starts with
  an ASCII letter or underscore and can then include digits.

The FEP_Formal checker validates the map and its maturity registry in
this repository. GEO_INFER also checks the other end of each anchor
against tracked Python source.

## Verify the Python declarations

Use a clean GEO_INFER checkout that includes
[PR #286](https://github.com/ActiveInferenceInstitute/GEO_INFER/pull/286)
and a clean FEP_Formal checkout at the published revision named in GEO's
companion manifest. From the GEO_INFER root, with PyYAML installed in the
GEO environment, run the following command.

```bash
fep=/absolute/path/to/published/fep_formal
PYTHONPATH=GEO-INFER-TEST/src .venv/bin/python -B -m geo_infer_test.companion_links --fep-root "$fep"
```

The command checks each topic and theorem symbol against the tracked
maturity catalog and uses Python's AST to locate a unique top-level
declaration. In CI, the published companion identity job retains the
result as `notation.json`, with source revisions, map and catalog digests,
anchor lines, and maturity roles and dispositions. See the
[GEO_INFER companion guide](https://github.com/ActiveInferenceInstitute/GEO_INFER/blob/cb6b021f6db3c4a11daf90126836730267c38701/GEO-INFER-INTRA/docs/integration/companion_releases.md#check-model-annotations-and-formal-references).
The command does not compile Lean, execute the referenced Python code or
establish an equivalence between them.

The [USGS gauge replay](https://github.com/ActiveInferenceInstitute/GEO_INFER/blob/cb6b021f6db3c4a11daf90126836730267c38701/GEO-INFER-INTRA/docs/examples/gauge_replay.md)
uses rows 017 (posterior reconstruction), 021 (the balance between expected
cost and information gain), and 157 (forward filtering) as reading aids.
Row 157 points to GEO's [Markov decision process](https://github.com/ActiveInferenceInstitute/GEO_INFER/blob/cb6b021f6db3c4a11daf90126836730267c38701/GEO-INFER-ACT/src/geo_infer_act/core/markov_decision_process.py).
The [gauge runner](https://github.com/ActiveInferenceInstitute/GEO_INFER/blob/cb6b021f6db3c4a11daf90126836730267c38701/GEO-INFER-ACT/src/geo_infer_act/runners/gauge_replay.py)
implements its own conditioning step. The historical FEP revision linked
by the gauge guide (`f01baca5`) has a byte-identical notation map and a
different theorem maturity catalog from the published companion revision
used by GEO's check (`11137e71`). Use the published revision to reproduce
the receipt.

## Compare the Smith River inputs

The [Cascadia example](../cascadia-geo-act-proof/README.md) models homing
across 26 H3 cells. Measured river geometry constrains the possible routes.
The observations and behavior come from the model. This is separate from
the three-gauge discharge replay above.

From the FEP_Formal root, compare the three [manifest inputs](../cascadia-geo-act-proof/generated/manifest.json)
with the [GEO_INFER data at cb6b021f](https://github.com/ActiveInferenceInstitute/GEO_INFER/tree/cb6b021f6db3c4a11daf90126836730267c38701/GEO-INFER-ACT/examples/cascadia/data).

```bash
geo=/absolute/path/to/GEO_INFER
data="$geo/GEO-INFER-ACT/examples/cascadia/data"
proof=specs/cascadia-geo-act-proof
python3 "$proof/generate_probe.py" --check || exit 1
for suffix in gnn.md geo-infer.json domain.json; do
  file="smith_river_homing.$suffix"
  cmp "$proof/fixtures/$file" "$data/$file" || exit 1
done
```

All three files match at that revision. The two `smith_river_homing.export.json`
records differ in GNN revision, tag presence, Python version and H3 version.
Both report the same canonical artifact digest. Preserve the
[original provenance](../cascadia-geo-act-proof/fixtures/provenance.json)
when comparing versions. The generator checks the retained artifacts
without compiling Lean or testing a biological prediction.

## Operations

```bash
uv run python specs/geo-infer-notation-bridge/check_geo_notation_bridge.py --check
```

The command reads the map and `config/theorem_maturity.yaml` once each.
It rejects duplicate YAML keys, repeated topics, ambiguous theorem roles
within a topic and malformed anchor paths. A successful run prints the
validated row count and exits 0. On failure, inspect the `MISMATCH` lines
on stderr. The command exits 1 and leaves both inputs unchanged. Omitting
`--check` runs the same validation.
