# Documentation map

FEP_Formal is a catalog of Lean 4 formalizations for the Free Energy Principle,
Active Inference, Bayesian mechanics, information geometry, and thermodynamics.
The Python distribution and command are `fep-formal`. Python code imports
`fep_formal`.

| If you want to | Start here |
| --- | --- |
| Install the checkout or resolve a failed run | [Operator guides](guides/README.md) |
| Look up a command, Python interface, setting, or topic | <a id="reference"></a>[Reference](reference/README.md) |
| Trace one topic from its scientific assumptions to its Lean statement | [Read one formalism](guides/getting-started.md#read-one-formalism) |
| Explore information, decisions, geometry, bridges, currents and feedback | [Six offline experiments](../specs/mathematical-foundations/README.md#six-experiments) · [Check the calculations](research/formal-kernel-methods.md#reproduce-a-result) · [Read the paper by question](manuscript/README.md#read-the-mathematical-argument) |
| Follow an order across periods and test a lagged forecast | [Carried portfolios](research/portfolio-control.md) · [Two rates and a synthetic ledger](../specs/filter-actions/portfolio.html) |
| See when fees change the sensing policy | [Synthetic market and signed reports](research/market-control.md) · [Explore the boundary](../specs/filter-actions/market.html) |
| Control a hidden state over an unlimited horizon | [Continuous beliefs and average cost](research/belief-control.md) · [Steer a hidden bit](../specs/filter-actions/belief.html) |
| Choose a continuous action from a multivariate series | [Mathematics and Lean examples](research/active-series.md) · [Interactive horizon comparison](../specs/filter-actions/discounted.html) |
| Compare a moving state with a static observer | [Scalar filtering experiment, Lean bounds and interactive replay](../specs/ou-filter/README.md) |
| Compare sensors or decide whether to pay for another reading | [Finite decision examples](../specs/finite-map-information/README.md) · [Illustrated manuscript excerpt (PDF)](../specs/finite-map-information/decision-risk-excerpt.pdf) |
| Strengthen a theorem or review its assumptions | [Formalism authorship guide](development/authorship-guide.md) |
| Change the code or choose a test tier | [Development](development/README.md) |
| Choose a module and inspect downstream dependencies | [Growing the formal library](development/modular-growth.md) |
| Trace a GNN annotation to a theorem | [Ontology and GNN crosswalk](../specs/ontology-gnn/README.md) |
| Configure Hermes, OpenGauss, Prove2me, or the GNN bridge | [Integrations](integrations/README.md) |
| Understand the reviewed mathematics and Lean scope | [Research and formal methods](research/README.md) |
| Render the paper, inspect a run report, or publish a release | [Publication](publication/README.md) |
| Read prior reviews and migration checkpoints | <a id="historical-reviews"></a>[Dated reviews](reviews/README.md) |

## Research and evidence

- The [formalism coverage report](formalism-coverage.md) and [interactive atlas](formalism-atlas.html) show declared coverage and relationships. The [static atlas](formalism-atlas.svg) presents the same graph as an image.
- The [theorem maturity audit](theorem-maturity-audit.md) records the semantic scope of reviewed theorem proxies. The [Lean landscape](lean-landscape.md) maps module dependencies.
- The [numerical witness dashboard](formal-kernel-dashboard.html) and [static dashboard](formal-kernel-dashboard.svg) show numerical examples for selected checked laws. Lean compilation and declaration audits carry their own evidence.
- The [mathematical positioning explorer](mathematical-positioning/README.md) connects topic contracts and numerical boundary cases. The [design programs](design/README.md) describe prospective work.
- The [manuscript](manuscript/README.md) owns the authored chapters and bibliographic inputs. The [publication guide](publication/README.md) explains how to request and validate the generated outputs.

The [flat index](documentation-index.md) lists canonical paths. Older paths
used by release records, generated reports, public instructions, or external
links route to their maintained pages. The [documentation specification](SPEC.md)
defines the evidence boundaries. The [repository execution contract](../AGENTS.md#required-checks)
owns the required checks and [TODO.md](../TODO.md) tracks current work.
