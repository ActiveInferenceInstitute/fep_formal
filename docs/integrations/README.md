# Integrations

Configure external providers and persistence used by the documented execution tiers.

| Document | Use |
| --- | --- |
| [Hermes](hermes.md) | HTTP client setup, requests, retries, caching, and response validation. |
| [Session state and SQLite](opengauss.md) | SQLite session state and artifact persistence; the upstream OpenGauss CLI is not a dependency. |
| [Prove2me](prove2me.md) | Credentials, Lean missions, proposals, and proof verification. |
| [Active Inference Ontology and GNN](../../specs/ontology-gnn/README.md) | Query theorem bindings, inspect model labels and compare the recorded vocabularies. |
| [GNN bridge operations](../design/gnn-bridge/README.md#operating-the-bridge) | Source custody, document emission, and the order for updating pins. |

## GNN checks

Use the [bridge command reference](../reference/cli-reference.md#operator-support-and-exit-contracts)
to run the read-only `fep-formal bridge status --gnn-root PATH` check of the
selected source pair's owner digests. The [GNN conformance job](../../.github/GNN.md)
checks the recorded pin, workflow pointer, and checked-in fixture with the
pinned GNN reader. The [local gate guide](../development/gates.md) explains
how to prepare that reader for an offline run.

## Related

- [External full-mode tier](../guides/getting-started.md#external-full-mode-tier)

[Documentation map](../README.md)
