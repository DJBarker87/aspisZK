# Accepted verifier replays for the linked PIN-4 fixtures

I proved in Lean 4.36.0-rc2 that the [PIN-4 model verifier](V2-PIN-4.md) accepts both archived Option D1 fixtures from [CHAIN-FIXTURES.md](CHAIN-FIXTURES.md) against one shared 2,535-query random-oracle trace. The [transfer replay](d1replay/TAccept.lean) accepts the proof with SHA-256 prefix `1a8abaacd0eb3b0e` on statement prefix `c50f8436ea193914`, and the [withdrawal replay](d1replay/WAccept.lean) accepts the proof with SHA-256 prefix `049373489fd484fb` on statement prefix `05187698280a371e`. The [bridge module](d1replay/LinkedReplay.lean) combines both proofs into `V2Model.D1Route.Linked.AcceptedPair` and instantiates `V2Model.D1Route.secureD1Adaptive` at `h = 1`, `n = 2`, `r = 2535` and `k = 2` on the settled pool snapshot.

## Replay structure

Both replays share a single reverse-ordered trace of 2,535 hash queries assembled in [Trace.lean](d1replay/Trace.lean) from 2,155 Merkle compression queries (split across [Merkle0.lean](d1replay/Merkle0.lean) through [Merkle3.lean](d1replay/Merkle3.lean)) and 380 transcript queries ([TransData.lean](d1replay/TransData.lean)), with 190 transcript queries for the transfer and 190 for the withdrawal. Separating the Merkle queries from the transcript queries by input shape keeps each lookup proof independent of the other half of the trace.

To avoid kernel reduction of large numerals and long field-product chains, the generator [generate.py](d1replay/generate.py) (with layers [gen_layer_a.py](d1replay/gen_layer_a.py), [gen_layer_b1.py](d1replay/gen_layer_b1.py), and [gen_layer_b2.py](d1replay/gen_layer_b2.py)) emits named symbolic lemmas for every layer of the verifier check. Circle-point coordinates use binary doubling in [Geometry.lean](d1replay/Geometry.lean) so each of the 21 opened queries per payment requires only short products over `F5 = M[X]/(X^5 - X - 6)`, where `p = 2^31 - 1`. Byte slicing and word decoding operate on balanced packed-byte trees in [Bytes.lean](d1replay/Bytes.lean), [DecodeCore.lean](d1replay/DecodeCore.lean), and [RecordCore.lean](d1replay/RecordCore.lean). The 10-round semantic sumcheck and terminal evaluation in [Terminal.lean](d1replay/Terminal.lean) and [TerminalEval.lean](d1replay/TerminalEval.lean) check witnessed intermediate `F5` states for Poseidon rounds, 24 packed payment lanes, and the two copy helpers. The final 6-round sumcheck uses closed-form `G10` weight evaluators in [LastWeight.lean](d1replay/LastWeight.lean), with the 64-block inactive table split into eight groups of eight blocks and the masking weight split across ten rows of 28 terms.

## What is proved

For each fixture, the proved acceptance theorem establishes statement validation (`Payment.validate`), empty-slot sentinel checks on change and enabled recipient outputs, exact equality between the encoded offer statement and the archived statement bytes, the recorded Fiat-Shamir schedule, the coin reads, proof framing and parsing, the scan-ordered 21-tuple of opened positions, Merkle node reconstruction for all three commitment trees, the two claim equalities, the 10-round semantic sumcheck, the distinctness of the three out-of-domain points, the two fold checks, the vanishing of the ordered residual polynomial, and the 6-round final sumcheck against the evaluated final polynomial and last weight.

In [LinkedReplay.lean](d1replay/LinkedReplay.lean), `V2Model.D1Replay.acceptedPair` pairs both replays on the common trace `tr` with distinct nullifiers, matching payment kinds, and withdrawal amount 250. The theorem `linkedChainFacts` records that `V2Model.D1Route.Linked.route` follows `1,000 -> transfer 600 + change 363 + fee 37 -> withdraw 250 + change 76 + fee 37` on asset 77 with anchor sequences 0 and 1, and that both final withdrawal and change amounts differ from the separate D1INST route. Given any `Linked.Scenario 2535` wallet, key vector, view recording `tr` and submitting `offers`, initial deposit history, and the remaining campaign hypotheses, `secureD1Linked` constructs the `Linked.Witness` using `acceptedPair`, proves that settling both offers yields `[.inr 0, .inr 1]` and a valid two-spend ledger on every matching successful tape, records the key-recovery bound `(22t + 3)/p^6` for `t >= 11`, and returns the full nine-part conclusion of `V2Model.D1Route.secureD1Adaptive` at `n = 2`.

## Remaining obligations

Target not yet established. Overall classical security above 128 bits without grinding within 1,300,000 CU for verification and settlement after proof staging remains open. The replays prove acceptance of the two archived fixtures in the Lean model verifier and supply the `AcceptedPair` component of `Linked.Witness`. The theorem `secureD1Linked` retains as explicit premises an all-key uniform wallet instance with the preflight, seed, and masking laws, a supported wallet outcome recording both successful prover results, an initial deposit history matching checkpoint zero, registry coverage, the work meter with `r <= Q`, the collision and commitment binding curves (`SaltFamilyCR_24`, `NullifierHashCR_24`, and `Opening.collide`), the projected ideal law, the SHA-256 birthday limit, and refinement between the model and the compiled PIN-4 verifier, prover, and pool executables. No new CU measurement was taken for this work.

## Verification record

I ran `bash docs/v2-128/pin_check4.sh .` from the repository root and all 35 checks passed. I ran `python3 -B docs/v2-128/d1replay/generate.py --check` and all 40 generated Lean files matched the generator output byte-for-byte. On the Linux build host using Lean 4.36.0-rc2, all 50 single-file compiles recorded in [checks.tsv](d1replay/checks.tsv) exited with status 0, zero `sorryAx`, zero errors, and zero swaps, each capped inside its own user scope at `MemoryHigh=6G`, `MemoryMax=8G`, and `MemorySwapMax=0`.

| Quantity (measured) | Value |
|---|---|
| Compiled targets passing | 50 / 50 |
| Axiom audits recorded | 159 / 159 (subsets of `propext`, `Classical.choice`, `Quot.sound`) |
| Sum of per-target wall times | 1,430.63 s |
| Peak single-file RSS | 6,729,160 KiB (`d1replay.TSemantic`) |
| Swaps across all targets | 0 |
| `d1replay.TSemantic` | 273.05 s, 6,729,160 KiB |
| `d1replay.TFinal` | 150.11 s, 5,674,228 KiB |
| `d1replay.TAccept` | 2.13 s, 4,804,012 KiB |
| `d1replay.WSemantic` | 234.59 s, 6,721,364 KiB |
| `d1replay.WFinal` | 171.97 s, 5,664,092 KiB |
| `d1replay.WAccept` | 2.37 s, 4,744,324 KiB |
| `d1replay.LinkedReplay` | 2.76 s, 4,823,988 KiB |

Five early cached modules (`TFramesA`, `TFramesB`, `WFramesA`, `WFramesB`, and `TMerkle`) carry `local_match = no` in [checks.tsv](d1replay/checks.tsv) because the committed copies only added `try` before an unused `simp only [List.append_assoc]` and three extra `open` lines in `TMerkle.lean` after those cached `.olean` files had been built. The other 45 compiled logs match the committed Lean files by SHA-256, and every file digest and axiom list is recorded in [checks.tsv](d1replay/checks.tsv), [axioms.tsv](d1replay/axioms.tsv), and [results.txt](d1replay/results.txt).

## Where this comes from

The Lean modules, generator scripts, and receipts live under `docs/v2-128/d1replay/` on branch `v2-128-d1replay`. The base work started from `docs/v2-128/d1replay/Geometry.lean` and the prior snapshot `6d02c62769b`. To reproduce the checks, run `python3 -B docs/v2-128/d1replay/generate.py --check`, compile each module in dependency order inside a capped `one.sh` scope on the prepared Lean 4.36.0-rc2 workspace with the `d1route`, `d1inst`, `d1sound`, `unlink`, `fgred`, `model4`, and `priv3` library paths on `LEAN_PATH`, and summarise the logs with `python3 -B docs/v2-128/d1replay/receipts.py <logdir> <rev>`.
