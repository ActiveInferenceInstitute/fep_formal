# Finite decision replay records

These JSON files retain exact numerical results at the Git revisions recorded
inside them. Fractions are in lowest terms. Select the report for the
experiment and compare results using its own inputs and prices.

| Record | Experiment | A value to check |
| --- | --- | --- |
| [Single reading and grouping](companion-risk-replay.json) | Nine risks from the GNN model, geographic warning table and ontology example at FEP `6d2a836`. | Grouping GNN reports raises classification error from 3/16 to 1/4. Erasing them raises it to 1/2. |
| [Fresh and copied readings](companion-repeat-replay.json) | Two-reading posteriors, risks and directed deficiencies on the positive-prior classes. The geographic table compares four resolutions at 24 missed-flood cost ratios. This record identifies the three companion commits only. | For GNN the fresh pair has error 11/128 and the copy has error 3/16. One reading simulates a fresh pair with minimum worst-input total variation 19/160. |
| [Fixed horizons](public-horizon-replay.json) | Ordered histories, sufficient statistics, and geographic warning losses at FEP `15c0b03`. Geographic entries here report total loss across 40 cases. | At five independent ontology readings the error is 903/6250, including when histories are grouped by signed balance. |
| [Paid decisions](public-paid-decisions.json) | Optional measurements, paid cell lookup and rectangular channel simulation at FEP `7c2610b`. | Minimum total costs are 9/32 for GNN, 67/250 for the ontology, 61/120 per case for GEO and 13/80 for the FEP blank-or-reveal sensor. |

For a fixed-horizon replay, run the GNN checker at `34bacbf` with
`--rounds 8` and compare the three columns for eight readings. The repeat
record's geographic `scores` array gives expected loss per case for cell
and reading, zone and reading, reading only, and one fixed action, in that
order. Run the geographic example at `03d8eb7` with `--cost-ratio 4` to
recover 13/40, 11/20, 3/5 and 7/10. [GNN horizon table](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/blob/34bacbf3330cf2a10d37bb00d7e186c9d5ce5e8c/examples/finite_decisions/README.md) · [GEO sensitivity example](https://github.com/ActiveInferenceInstitute/GEO_INFER/blob/03d8eb76daf5104fd99c251bdfe3e6ac0226455f/docs/guides/flood-warning-zones.md)

## Reproduce the paid decisions

Use each linked commit and its project environment. Run the GNN and GEO
commands from their respective repository roots.

- **GNN.** The model supplies the prior and the observation likelihood. Both
  readings cost 1/8. Check the first action, the rule after each outcome, and
  the expected number of purchases with the command below. [Model and checker at `d03466c`](https://github.com/ActiveInferenceInstitute/Generalized_Notation_Notation/tree/d03466c921f46a3ca04bd6e2123356aff2c26ada/examples/finite_decisions)

  ```sh
  uv run --frozen --no-sync python examples/finite_decisions/check.py --rounds 2 --read-cost 1/8
  ```

- **Ontology.** Run the guide's four Python blocks in order from the repository
  root. The first reading is free. The last block scores all 1,000 complete
  policies. Buying only after reading 2 adds a fee of 1/125 to error 13/50.
  [Tables and executable examples at `160a57d`](https://github.com/ActiveInferenceInstitute/Active_Inference_Ontology/blob/160a57d4c64cd662fcda73e7480fa6fe080cb2b1/docs/integration/finite-decision-annotations.md)

- **GEO.** Replay the certificate for the 40 cases before pricing the lookup.
  With a lookup fee of 1/3, only the ten Upper/high cases justify buying.
  Dividing warning loss 17 and fees 10/3 by 40 gives 61/120.
  [Worked table and certificate at `315d04b`](https://github.com/ActiveInferenceInstitute/GEO_INFER/blob/315d04b23c8acf6eed182c9393b0098098a40081/docs/guides/flood-warning-zones.md)

  ```sh
  uv run --frozen --package geo-infer-water --no-default-groups python \
    GEO-INFER-WATER/examples/price_cell_location.py --fee 1/3 \
    --certificate docs/guides/flood-warning-zones-certificate.json
  ```

- **FEP.** A reveal identifies the truth. After consecutive blanks, a decision
  maker can stop or buy another reading for 1/12. The short calculation below
  scores all three possible limits on purchases. The strict minimum is 13/80.
  For the rectangular channel, the saved simulator and payoff certify bounds
  of 1/3 and 2/3 at twelve pivots. [Paid-reading proof at `7c2610b`](https://github.com/ActiveInferenceInstitute/fep_formal/blob/7c2610bf65ae22295aad91a2b92c5ad6808f0c8d/specs/finite-map-information/PaidReading.lean) · [Interval and replay instructions](../../../docs/reference/cli-reference.md#save-bounds-under-a-pivot-budget)

  ```python
  from fractions import Fraction as F

  mass = [F(4, 5), F(1, 5)]
  blank = [F(1, 4), F(3, 4)]
  purchases = F(0)
  costs = []
  for limit in range(3):
      costs.append(min(mass) + purchases / 12)
      purchases += sum(mass)
      mass = [w * p for w, p in zip(mass, blank)]
  assert costs == [F(1, 5), F(7, 30), F(13, 80)]
  ```

These replays establish the reported calculations for their specified finite
inputs. Native Lean verification, the qualified Full run and publication
rendering have separate acceptance procedures. [Verification guide](../README.md#proofs-and-executable-checks)
