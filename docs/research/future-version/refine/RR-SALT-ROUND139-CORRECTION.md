# RR-SALT round 139 correction

Source inspection identifies an additional early retry input: private mask-expander answers. No corrected run, scope-complete classification, new theorem, or source refinement is proved here. Pairing, A1, Y2, X2, D0, A2, A3 and X4 remain open. Out of scope: the real program; any bit figure.

Obligation note: this inspection advances model work for RR obligation 15 toward obligation 13; it is not a composed security theorem.

## Correction of round 138

The section “Pinned-source retry fact finding” in `RR-SALT-ROUND138-RECORD.md` is superseded. At source revision `c88da9f6fbd`, `crates/aspis-prover/src/state_only_spend.rs:1003-1030` and `state_only_good_spend.rs:542` implement the earlier first-good grinding prover. Its caller outside that crate's source and tests is `crates/aspis-prover/examples/spend_production_miner.rs:221`; this is not the Aspis spend path.

The Aspis path uses `crates/aspis-r1-cost-probe/src/prover.rs:916-926,949-966`: the cap is eight (`:695`), secrets are requested once per attempt, success returns, `Rejected` alone retries, another error aborts, and the cap returns `AttemptsExhausted`. There is no proof-of-work or schedule-selection gate in that loop. Leaf salts are derived through `derive_pool_v1_leaf_salt_with_digest` (`:1057-1059`).

## Rejection inspection

`prove_masked_attempt_timed_with_digest` is a wrapper (`prover.rs:246-259`); the rejection paths below occur in its callees with `r1p-check` enabled. Production and test-only paths are distinguished.

| Location at the pin | Rejection input |
|---|---|
| `prover.rs:293,299,383-392`; `state_only_entropy.rs:602-632,636-641,1016-1037` | Mask sampling exhaustion maps to `Rejected`. The initial material is built from `field_mask_entropy` before salt derivation and before the transcript. The expander tests private hash-output words. It is not a test of received public challenges. |
| `prover.rs:325,395-402`; `host_semantic.rs:1615-1624,503-524,557-565` | A pole checks challenge values against values computed from `compiled.trace`; the scanner's verdict is thus also an input, not merely the challenge vector. |
| `prover.rs:325,395-402,1405-1411`; `host_semantic.rs:395-402` | Early rank/guard checks read sumcheck challenges; equal-circle rejection compares two transcript-derived circle points. |
| `prover.rs:405-408,465` | Query-generation transcript errors become `Rejected`; successful queries feed the trace guard. |
| `prover.rs:465-471,1641-1645,1677-1693` | The trace guard reads weights derived from challenges and the query indices, checks coverage, and rejects an invalid derived index. `guard4` reads the stated challenge-derived weights, scalars and queries. The public check reads `R1PublicChallenges` through `AttemptCheck`. |
| `prover.rs:294-295,721-725` | Test-only hooks can force exhaustion or a public-check verdict. They are not production behavior. |

The inspection does not identify a rejection test that directly reads a leaf salt or a non-oracle function of one. It does **not** establish that every retry decision is a function only of received public transcript challenges: mask exhaustion is an earlier, private-oracle-dependent failure, and the pole scanner additionally reads the fixed compiled trace. Source inspection is not a formal noninterference proof. In particular, the proposed public-transcript-only acceptance interface does not yet account for all attempts of the pinned execution. A faithful correction needs to model the early failure and its private oracle reads, or prove an appropriately scoped transport and account for the excluded event; neither is done here.

`AccSaltFree` is withdrawn for the real retry rule. Earlier results whose corrected-run counterparts require re-proof do not yet cover that rule. The partial 23-entry scope in `RR-SALT-ROUND139-RECORD.md` is not an exhaustive G1 table. G1 remains incomplete; therefore G2 and G3 were not asserted, and the later requested results remain open. The next step is to complete G1, then formulate an execution preserving early failure, ordered oracle reads, scanner inputs, and exhaustion before proving the instance and swap-transport lemmas.

No compile or axioms audit was run for this compile-free inspection.

Landing check exits 0.

Status: target not yet established.
