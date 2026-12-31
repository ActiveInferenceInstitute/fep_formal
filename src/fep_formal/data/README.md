# FEP_Formal packaged data

These YAML and JSON resources let the installed package load the catalog and portable
methods inputs without relying on a checkout.

- `topics.yaml` is the byte-identical generated projection of
  `config/topics.yaml`. Its canonical metadata, semantic review, novelty ledger
  and family-owned bodies are joined by
  [`_maint_build_topics_catalogue.py`](../../../scripts/_maint_build_topics_catalogue.py).
- `ontology.yaml` and `formal-exchange.json` are exact copies of the
  [link policy and exchange](../../../specs/ontology-bridge/README.md).
  The selected v5 definitions and aliases are from the Active Inference
  Institute's [Active Inference Ontology](https://doi.org/10.5281/zenodo.7972289)
  under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- `ontology-gnn.yaml` mirrors the [reviewed crosswalk](../../../specs/ontology-gnn/bindings.yaml).
  Run `uv run python specs/ontology-gnn/check.py` for its default read-only
  check. Its [refresh procedure](../../../specs/ontology-gnn/README.md#verify-and-update)
  checks both upstream vocabularies before writing.
- The remaining portable inputs copy maintained configuration and positioning
  policy. [`generate_package_methods.py`](../../../specs/openai-math-methods/generate_package_methods.py)
  uses the same `RESOURCE_OWNERS` as the [methods model](../methods/model.py).

Use each generator's `--check` mode to inspect freshness. Never edit a package
copy to hide drift in its canonical input.

`FEPTopicCatalogue.default()` validates the packaged catalog it reads; it does
not compare it with an external checkout. Generator checks establish that
checkout/package byte parity at a named source epoch. Methods analysis has its
own source/runtime consistency checks, described in the
[methods contract](../methods/AGENTS.md). Schema validity, projection freshness
and native evidence remain separate facts.
