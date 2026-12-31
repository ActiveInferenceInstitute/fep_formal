# /// script
# requires-python = ">=3.11"
# dependencies = ["jsonschema==4.26.0"]
# ///
"""Exercise the portable trace schema on the public export and altered copies.

Run with uv run specs/ontology-bridge/check_trace_schema.py. The isolated
schema validator is optional for readers and is never imported by read_trace.
"""

from __future__ import annotations

import unittest
from copy import deepcopy
from pathlib import Path

from jsonschema import Draft202012Validator
from read_trace import _decode_json

HERE = Path(__file__).resolve().parent
EXPORT = HERE.parents[1] / "docs/mathematical-positioning/ontology-trace.json"
OBSERVED = "FEP.StateResolution.observed_gap"


class TraceSchemaTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        schema = _decode_json((HERE / "ontology-trace-v1.schema.json").read_bytes())
        Draft202012Validator.check_schema(schema)
        cls.validator = Draft202012Validator(schema)
        cls.document = _decode_json(EXPORT.read_bytes())

    def test_reject_lossy_json_before_schema_validation(self):
        for raw in (
            b'{"line": 1, "line": 2}',
            b'{"line": 1.0}',
            b'{"line": 1e0}',
            b'{"line": NaN}',
            b'{"line": Infinity}',
            '{"line": 1}'.encode("utf-16"),
        ):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                _decode_json(raw)

    def reject(self, path, *values):
        for value in values:
            with self.subTest(path=path, value=str(value)[:60]):
                data = deepcopy(self.document)
                parent = data
                for key in path[:-1]:
                    parent = parent[key]
                if value is ...:
                    del parent[path[-1]]
                else:
                    parent[path[-1]] = value
                self.assertFalse(self.validator.is_valid(data))

    def test_current_export(self):
        self.validator.validate(self.document)
        self.reject(("illustrations", "VFE"), ..., "FEP.StateResolution.predictive_gap")
        self.reject(("declarations", OBSERVED), ...)
        self.reject(("policy", "bindings_sha256"), None, "a" * 64 + "\n")
        self.reject(("policy", "gnn_labels", "ExpectedFreeEnergy"), None, "unlisted")
        self.reject(("extra",), True)

    def test_links_and_qualified_names(self):
        base = ("policy", "links", "term-risk")
        self.reject((*base, "topics"), ["fep-021", "fep-021"], ["fep-21"], [])
        self.reject((*base, "declarations"), ["local"], [OBSERVED + "\n"])
        self.reject((*base, "role"), "equivalent", None)
        self.reject((*base, "label"), " ", "\u0085", "\u3000\t")
        data = deepcopy(self.document)
        data["policy"]["links"]["term-risk"]["label"] = "\ufeff"
        self.validator.validate(data)

    def test_owner_and_coordinate_kind(self):
        row = ("declarations", OBSERVED)
        self.reject((*row, "source_line"), 0, -1, True, 1.5, "1", 2**53)
        self.reject((*row, "line_coordinate_kind"), "canonical_topic_body_literal")
        self.reject(
            (*row, "source_owner"),
            "src/fep_formal/formal/../x.lean",
            "src/fep_formal/formal/x.py",
            "src/fep_formal/catalogue/bodies/x.lean",
            "src/fep_formal/formal/x.lean\n",
        )
        data = deepcopy(self.document)
        owner = "src/fep_formal/catalogue/bodies/example.py"
        data["owners_sha256"][owner] = "0" * 64
        data["declarations"][OBSERVED].update(
            source_owner=owner,
            source_line=2**53 - 1,
            line_coordinate_kind="canonical_topic_body_literal",
            namespace_variable_context=[],
        )
        self.validator.validate(data)
        data["declarations"][OBSERVED]["line_coordinate_kind"] = "formal_resource_file"
        self.assertFalse(self.validator.is_valid(data))

    def test_policy_and_rational_tokens(self):
        self.reject(("joint_policy", "trial"), "partition-posterior")
        self.reject(("joint_policy", "alternative"), "partition-mismatch")
        path = ("joint_policy", "odds_multipliers", "fine")
        self.reject(path, "0", "1/1", "2/0", "1/02", "1\n", 1, "1" * 7401)
        for value in ("1", "3/10", "1" * 7400):
            data = deepcopy(self.document)
            data["joint_policy"]["odds_multipliers"]["fine"] = value
            self.validator.validate(data)

    def test_shape_alone_does_not_check_digests_or_joins(self):
        data = deepcopy(self.document)
        data["declarations"][OBSERVED]["statement_sha256"] = "0" * 64
        data["policy"]["links"]["term-risk"]["declarations"] = ["Example.missing"]
        self.validator.validate(data)


if __name__ == "__main__":
    unittest.main()
