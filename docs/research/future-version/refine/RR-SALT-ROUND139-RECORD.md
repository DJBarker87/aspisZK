# RR-SALT round 139

Compile-free inspection identified an execution-order dependency in the model correction; the lane-wide scope table is incomplete and no corrected run or new theorem is proved. Pairing, A1, Y2, X2, D0, A2, A3 and X4 remain open. Out of scope: the real program; any bit figure.

Obligation note: this inspection advances the model work for RR obligation 15 toward obligation 13. It is neither a source refinement nor a composed security theorem.

## Acceptance dependency: partial scope

The following is a first, deliberately incomplete table. Counts apply only to the named entries, not to the lane. “Restate” means a corrected definition or statement is needed; “re-prove” means its corresponding claim requires a proof for the corrected run. No transfer is asserted by this classification.

| Location | Declarations | Classification | Count |
|---|---|---|---:|
| `AspisRRSalt3Run.lean:63,101,114,138,219` | `AccFn`, `loopR`, `loopLog`, `sampleR`, `accIdx` | Restate for the new acceptance input | 5 |
| `AspisRRSalt3Run.lean:122,142,196,201` | `loopR_eval`, `sampleR_eval`, `sampleR_public`, `sampleR_congr` | Re-prove for the corrected run | 4 |
| `AspisRRSalt3Run.lean:152,168,180,188,330` | `loopLog_length_le`, `loopLog_length_ge`, `sampleR_length_le`, `sampleR_length_ge`, `sampler_count_R` | Restate and re-prove: the counts currently cover derivation reads and the tail, not transcript/tree reads | 5 |
| `AspisRRSalt11Code.lean:122,167,175,179,186` | `R3Data`, `finC`, `nAttempts`, `callCodeR3`, `genR3` | Restate for the corrected execution and acceptance input | 5 |
| `AspisRRSalt138Acc.lean:17,21,27,35` | `AccSaltFree`, `acc_salt_free`, `accIdx_salt_free`, `nAttempts_salt_free` | Withdrawn for the real-shaped retry gate; no corresponding salt-free premise is used | 4 |

This table has 23 named entries: 10 restated definitions, 4 claims to re-prove, 5 read-count claims to restate and re-prove, and 4 withdrawn entries. It is not the requested exhaustive count. Many downstream statements refer to `sampleR`, `nAttempts`, `genR3`, or their dependent definitions; each still needs individual classification, including whether an instance lemma suffices or a corrected-run proof is necessary. In particular, earlier results that need re-proof do not yet cover the real retry rule. The round 138 source inspection and model results remain as recorded, with `AccSaltFree` withdrawn as a premise for this route.

## Execution-order issue

`loopR` reads the derivation answers and decides whether to recurse. `sampleR` runs that loop before `callCodeR3` runs its chain of stages. `accIdx` independently reconstructs the decision from the history table, and `nAttempts` sets the number of stages before `callCodeR3` starts. The roots and the challenge oracle read are constructed in those stages (`midC`, `addrC`, `updC`). Thus adding an extra parameter to the current callback alone does not supply the attempt's actual roots and transcript answers at the decision point. A corrected execution must construct the public transcript before each decision, preserve the resulting oracle log and table, and avoid replaying or reordering those reads without a transport theorem. It must also address the existing last-attempt/exhaustion behaviour explicitly.

The intended acceptance interface should retain the derivation answers and add the public transcript answers: the old callback can ignore the added argument, while a real-shaped callback can ignore the derivation answers and use the public inputs. This is a design choice, not an implemented run or a proof of correspondence. Instance equality must cover the complete execution and log, not merely equality of callback values. The bounded tree helper of round 137 remains available, but its premises and the equality of each transcript frame still need to be connected to the corrected run.

No Lean compile or new axioms audit was run. The next step is to finish G1's declaration-by-declaration scope and counts, then define and verify the corrected execution in order; G2 through G4 have not been delivered.

Landing check exits 0.

Status: target not yet established.
