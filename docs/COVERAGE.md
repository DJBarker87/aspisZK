# What is proved, tested and measured

This page lists the results about Aspis in three groups, each item linked to its source: theorems proved in Lean 4, tests run against the pinned binaries and wallets, and measurements. In the first group, "translated" refers to the Lean definitions that Charon and Aeneas generate from the pinned Rust source. Every assumption that the theorems take is described in [Trust](../TRUST.md), and the [reviewer guide](../REVIEWERS.md#the-headline-theorems) gives the hypotheses of each headline.

## Proved in Lean

All of the theorems below compiled in one replay from empty object directories at source revision `62bef030ef7` ([replay record](../proofs/v2/MAINCAND.md#lean-replay)), except the proximity and interactive soundness theorems, which the replay reads from the compiled BCHLink library.

| Property | Lean | Statement |
| :--- | :--- | :--- |
| Proximity over the challenge field | [`v2_proximity`](../proofs/v2/bchlink/BCHLink/Proximity.lean#L8-L10) | BCH+25 Theorem 4.6 over the decic field `G`, proved from ArkLib, with the exceptional challenge sets bounded on the circle domain of 8,388,608 points and on the folds of 2,097,152 and 524,288 points ([exposition](../proofs/v2/BCHLINK.md)) |
| Soundness of one proof | [`v2_payment_interactive_proved`](../proofs/v2/bchlink/BCHLink/Soundness.lean#L32-L38), [`perProofStarkBound_le_pow`](../proofs/v2/compose/SoundPerProof.lean#L67-L74) | Acceptance without an extractable witness has probability at most `Q · 2^-133.6 + k · 2^-133.5`, plus the SHA-256 collision term in the composed theorems, with no grinding; each fresh query hits a bad fibre set with probability `C(25487, 21)/C(2^21, 21) < 2^-133.62` ([exposition](../proofs/v2/PROOF128.md)) |
| The Rust verifier computes the model | [`verify_iff_model_recorded_pure`](../proofs/v2/refine/iff/TopIff.lean#L120-L128) | The translated verifier accepts exactly when the model accepts, on consistent hash traces; on a recorded withdrawal both accept, and both reject the same proof with one byte of a commitment root changed ([fixtures](../proofs/v2/refine/iff/AcceptingFixture.lean#L73-L77)) |
| End-to-end soundness and custody | [`v2_theoremA5_pin5`](../proofs/v2/funds12/ComposedSoundness.lean#L138-L163), [`v2_theoremA5_pin5_call`](../proofs/v2/funds12/ComposedSoundness.lean#L170-L188) | On native SOL and legacy SPL pools from a real initialisation, the translated verifier and pool keep nullifier markers unique, conserve the vault and pay out only on an accepted proof, and every settled spend yields a valid extracted witness and the notes are conserved except with the soundness probability (plus the Poseidon2 term for notes) |
| Soundness with honest users present | [`v2_theoremB6_pin5`](../proofs/v2/funds12/ComposedSoundness.lean#L199-L218) | The conclusions above with redirect resistance and the privacy bound |
| Composed security for the real wallet | [`v2_composed_security_real_wallet`](../proofs/v2/clientproof10/RealWalletCoupling10.lean#L177-L193) | Soundness, no double spend, conservation, authorisation of payouts, redirect resistance and privacy, with the translated client functions of the browser wallet as the honest side |
| Privacy | [`real_wallet_privacy10`](../proofs/v2/clientproof10/RealWalletCoupling10.lean#L144-L162), [`comparison_zero`](../proofs/v2/arith/ArithBound.lean#L104-L131) | Statistical distance at most `620901/10^45 + 2^-211 < 2^-130.24` between the wallet's published proofs and a simulator given public payment data; the translated prover's arithmetic agrees with the model with discrepancy probability zero, and exact rank certificates over `GF(2^31 - 1)` give full masking rank for the trace (119), helper (209), mask (91) and `D` (319) matrices ([exposition](../proofs/v2/ZK128.md)) |
| Keys and change salts | [`privacy_tree_of_close`](../proofs/v2/keysproof/RealWalletTree.lean#L66-L90), [`tree_indist`](../proofs/v2/keysproof/KeyTreePrf.lean#L295) | Deriving all keys from one master seed through the HKDF key tree, and change salts from a tag key, keeps the privacy bound at 130.24 bits, because the added terms are about 157.8 bits ([record](../proofs/v2/KEYSPROOF.md)) |
| No duplicate notes | [`pin5Family`](../proofs/v2/fgred/Reduction.lean#L129-L132), [`d1Privacy`](../proofs/v2/fgred/Privacy.lean#L169-L172) | A repeated owner and salt, or a repeated nullifier, in a valid ledger yields a Poseidon2 collision; a bound on a recipient recovering the sender's change salt ([record](../proofs/v2/FGRED.md)) |
| Payment expiry | [`terminal_accepted_not_expired`](../proofs/v2/expiry6/PoolExpiry6.lean#L91-L101), [`process_instruction_asq2_not_expired`](../proofs/v2/expiry6/SettlementExpiry6.lean#L37) | An accepted settlement read a clock slot no later than the statement's expiry slot; an expired settlement returns `PaymentExpired` with the runtime unchanged |
| Completeness | [`composed_real_withdrawal_joint`](../proofs/v2/complete/WalletJoint.lean#L38-L49), [`fresh_driver_noPublication_bound`](../proofs/v2/complete/FreshComplete.lean#L195) | For one payment from a fresh wallet no proof is published with probability below `4.21 × 10^-9`, and for a recorded withdrawal no accepted proof is published with probability below the same bound ([record](../proofs/v2/COMPLETE.md)) |
| Standard-library facts | [`ArithStdLib.lean`](../proofs/v2/arith/ArithStdLib.lean) | The thirteen value-only Rust standard-library facts used by the prover proofs, proved from their definitions |

Across all 181 audited declarations, `#print axioms` lists 86 names: Lean's three standard axioms and 83 external declarations of the translations ([list](../proofs/v2/release1/results-main/axioms-union.tsv)).

## Tested

Payments in the integration tests used the four pinned programs and 65,372-byte proofs. The devnet runs used expiry windows of 600 and 800 slots. Both wallets now default to 900 slots. LiteSVM runs use signed transactions and one transaction per payment for verification and settlement.

| Suite | Result | Record |
| :--- | :--- | :--- |
| Eight-payment matrix (SOL and SPL, transfer and withdrawal, fee 0 and 37), each with an expired, an exact-boundary and an altered-expiry case | 8 of 8 settled; replays leave state unchanged | [V2-PIN-6.md](../proofs/v2/V2-PIN-6.md#signed-litesvm-results) |
| Negative suite | 198 of 198 (176 rejections, 22 acceptances) | [V2-PIN-6.md](../proofs/v2/V2-PIN-6.md#signed-litesvm-results) |
| Record fixtures, every proof and statement mutation | 693 of 693 rejected for the withdrawal and for the transfer | [GATES6.md](../proofs/v2/GATES6.md#record-fixtures) |
| Record negative suite | 95 of 95 (87 rejections with state unchanged, 8 acceptances) | [GATES6.md](../proofs/v2/GATES6.md#record-negatives-litesvm-signed) |
| Mutants of the pool and verifier | 77 of 80 killed; the 3 survivors leave the compiled verifier's result unchanged | [GATES6.md](../proofs/v2/GATES6.md#mutants-and-forged-proofs) |
| Forged proofs | 3 of 3 rejected by the unmodified verifier | [GATES6.md](../proofs/v2/GATES6.md#mutants-and-forged-proofs) |
| Browser wallet in Chromium (signature, random-seed and password key modes, migration, expiry) | all pass | [GATES6.md](../proofs/v2/GATES6.md#browser-and-cli-suites) |
| Command-line wallet matrix and key tests | pass | [GATES6.md](../proofs/v2/GATES6.md#browser-and-cli-suites) |
| Wallet and service unit tests | browser wallet library 52 passed, wallet service 31 passed, command-line wallet 10 passed, node tests 40 of 40 | [WALLET13.md](../proofs/v2/WALLET13.md#tests) |
| Payment splitting in both wallets: two- and three-part transfers and withdrawals on a SOL and an SPL pool, a plan interrupted by a failed part or a killed process and then resumed | all pass; every part verifies in at most 1,265,556 CU | [WALLET13.md](../proofs/v2/WALLET13.md#tests) |
| Devnet: eight-payment matrix, wallet runs and rejections | 8 of 8 settled; 8 replays, 2 wrong destinations, 2 altered proofs, 2 altered expiry slots, 2 expired payments and 14 calls to retired instructions rejected with state unchanged | [DEVNET6.md](../proofs/v2/DEVNET6.md) |

## Measured

| Quantity | Value | Record |
| :--- | :--- | :--- |
| Proof size | 65,372 bytes, staged with an 848-byte candidate afterstate as 66,220 bytes in 19 upload transactions | [V2-PIN-6.md](../proofs/v2/V2-PIN-6.md), [DEVNET6.md](../proofs/v2/DEVNET6.md#2-eight-payment-matrix-helper-driven-signed-one-transaction-each) |
| Compute units, LiteSVM | 1,246,079 to 1,268,670 across the eight payments; 1,280,107 in the worst case found by 1,500,000 trials in each of 11 cases | [V2-PIN-6.md](../proofs/v2/V2-PIN-6.md#compute-units-litesvm-signed-one-transaction) |
| Compute units, devnet | 1,240,813 to 1,257,403 for the eight-payment matrix; up to 1,260,937 for the command-line wallet and 1,259,375 for the browser wallet; deposits 738,334 to 752,857 | [DEVNET6.md](../proofs/v2/DEVNET6.md) |
| Settlement transaction size | 1,461 to 1,659 bytes | [V2-PIN-6.md](../proofs/v2/V2-PIN-6.md#compute-units-litesvm-signed-one-transaction) |
| Proving time | 3.05 to 3.47 s in headless Chromium with 8 threads; 5.8 to 5.9 s natively in the command-line wallet | [DEVNET6.md](../proofs/v2/DEVNET6.md) |
| Program sizes | Verifier 979,976 bytes, pool 313,088, registry 179,312, upload 19,512; 3.845 SOL locked as rent at 2,575 lamports per byte | [V2-PIN-6.md](../proofs/v2/V2-PIN-6.md#sizes-and-rent) |
| Lean replay | 2,788 modules, 2 hours 5 minutes 47 seconds wall time, largest module 6.9 GiB | [results](../proofs/v2/release1/results-main/steps.tsv) |

## What remains

The headline theorems take as hypotheses the links between the experiment and an execution described in [Trust](../TRUST.md#links-between-the-experiment-and-an-execution); the links are discharged for recorded payments and are not proved of the deployed runtime. The composed theorem for the real wallet has been instantiated only with a client that follows a fixed script, because an instance whose output depends on the prover's result needs the translated prover's results evaluated through its external declarations ([AUDITFIX.md](../proofs/v2/AUDITFIX.md#6-not-done)). The key-tree model is checked against the Rust source by inspection rather than by translation, assumes a label schedule fixed in advance, and takes the cost of composing a test with the construction and the uniformity of the identity-key generator as stated bounds ([KEYSPROOF.md](../proofs/v2/KEYSPROOF.md#8-open-items)). Completeness is proved for one payment, with a joint instance for one recorded withdrawal. On the testing side, no forged-proof gate yet mutates prover and verifier together to drop the expiry slot from the transcript. The programs on devnet keep an upgrade authority, and an independent security audit comes before use with real funds.
