# V2-PIN-3 verifier refinement repair: accepting fixture non-vacuity, wire-trace alignment, and prose corrections

This note records the repair of the `V2-PIN-3` verifier refinement suite following [REFEREE-REFINE-PIN3.md](REFEREE-REFINE-PIN3.md) against frozen pin [V2-PIN-3](V2-PIN-3.md) (Faerie Gold; verifier ELF `682fb573`, Pool ELF `f1eb3289`, `AspisV2/Funs.lean` `fe9969cc`, `AspisV2Prover/Funs.lean` `54792cd6`, `AspisV2Pool/Funs.lean` `d9243c1d`). Before starting, we ran `bash docs/v2-128/pin_check3.sh .`, obtaining `34 passed, 0 failed` (**measured**). We remediated all four items identified in Section 7 of [REFEREE-REFINE-PIN3.md](REFEREE-REFINE-PIN3.md): porting both concrete non-vacuity and withdrawal fixtures to the frozen `V2-PIN-3` withdrawal `5406a314` and transfer `aae7ac78` with a genuine `True ↔ True` acceptance proof, genuine rejections on `ASPIS5FG` (`byte6 = 70`) proofs, and non-trivial inhabitation of `WithdrawalFailure`, `Rev.wireMiss`, and `VerifierWireFailure`; restoring `V2-PIN-2` attribution on `BCHLink.Refinement`'s `fwd8.OrderedScaled` rows while adding `V2-PIN-3` counterparts (`fwd8.OrderedScaledPin3`); aligning `Rev.OnlineV2.wireFailure`, `Rev.wireMiss`, `Rev.wire_bound_proved`, `Rev.v2_online_byteOracle_scanOrder_proved`, and `Iff.wireMiss_iff_exact` with `V2-PIN-3` wire traces (`Pin3Wire.mapTrace` and `Pin3Wire.swapMagic`); and correcting the stale arithmetic and manifest counts from [REFINE-PIN3.md](REFINE-PIN3.md).

Target not yet established for the overall Aspis V2 objective of more than `128` bits of classical attack-work security without grinding within `1,300,000` compute units for single-transaction verification and settlement after proof staging. Remaining obligations outside the verifier refinement suite repaired here are formal Pool funds-preservation refinement against `AspisV2Pool/Funs.lean` (`d9243c1d`), formal prover privacy refinement and `211`-active-row rank certificates against `AspisV2Prover/Funs.lean` (`54792cd6`), a native `V2-PIN-3` honest-prover simulator absorbing the `73`-byte header directly without `Pin3Wire.mapTrace`, correspondence across Rust-to-SBF LLVM compilation, and the Solana runtime syscall boundary.

Throughout this note we label quantities as **proved** (established by kernel-checked Lean `4.36.0-rc2` theorems or direct inspection of pinned source code), **measured** (observed from capped Lean compilations, `#print axioms` audits, or manifest checks on `BUILD_HOST` and locally), or **estimated** (none introduced here).

## 1. Ported `V2-PIN-3` fixtures, `True ↔ True` acceptance, rejections, and non-trivial `WithdrawalFailure` inhabitation

We replaced the superseded `V2-PIN-1`/`V2-PIN-2` `ASPIS5BG` binaries with the frozen `V2-PIN-3` artifacts (**proved** by SHA-256 comparison against [pin3/pin3-fixtures.tsv](pin3/pin3-fixtures.tsv) and [model4/withdrawal.bin](model4/withdrawal.bin)):

- [refine/fwd8/SPL-withdrawal-fee37.bin](refine/fwd8/SPL-withdrawal-fee37.bin) (`65,372` bytes, SHA-256 `5406a31451950239...`, byte-identical to [model4/withdrawal.bin](model4/withdrawal.bin), magic `ASPIS5FG`, `byte6 = 70`).
- [refine/rev/withdrawal.bin](refine/rev/withdrawal.bin) (`67,489` bytes, SHA-256 `eb8344eebb657b19...`), containing the `2,037`-byte `V2-PIN-3` withdrawal public statement and the `65,372`-byte proof `5406a31451950239...` at bytes `2,117..67,489`.
- [refine/rev/transfer.bin](refine/rev/transfer.bin) (`67,489` bytes, SHA-256 `e67aa360fc96bacf...`), containing the `2,037`-byte `V2-PIN-3` transfer public statement and the `65,372`-byte frozen transfer proof `aae7ac78017b7e54...` (`ASPIS5FG`, `byte6 = 70`) at bytes `2,117..67,489`.

We updated [refine/rev/FixtureScan.lean](refine/rev/FixtureScan.lean), [refine/fwd8/Fixture8.lean](refine/fwd8/Fixture8.lean), [refine/fwd8/RealOrder8.lean](refine/fwd8/RealOrder8.lean), [refine/fwd8/Withdrawal8.lean](refine/fwd8/Withdrawal8.lean), and [refine/iff/NonVacuity.lean](refine/iff/NonVacuity.lean) to match the `V2-PIN-3` withdrawal `5406a314` (`1,287` SHA-256 queries, `V2-PIN-3` public statement digests, `21` query indices, and `StopsMinimal` blocks), and added [refine/iff/TransferNonVacuity.lean](refine/iff/TransferNonVacuity.lean) for the frozen transfer `aae7ac78` (`1,275` SHA-256 queries). Both `Fixture8.lean` and `NonVacuity.lean` explicitly prove `(bytes fixtureProof.val).take 8 = Pin3Wire.pin3MagicBytes` and `(bytes fixtureProof.val)[6]? = some 70` inside Lean, and `TransferNonVacuity.lean` proves the same header facts for `aae7ac78` (**proved**).

To establish that the recorded-fixture biconditional is a genuine `True ↔ True` on an accepting `V2-PIN-3` proof rather than `False ↔ False`, and to inhabit `WithdrawalFailure` non-trivially, we built a seven-module symbolic witness chain over [model4/queries.bin](model4/queries.bin) (`112,530` bytes, SHA-256 `100ebb659c3a45e0...`, `1,287` recorded SHA-256 queries: `190` transcript, `63` leaves, `1,034` Merkle parents) using three deterministic Python certificate generators ([gen_pin3_trace.py](refine/iff/gen_pin3_trace.py), [gen_pin3_merkle.py](refine/iff/gen_pin3_merkle.py), [gen_pin3_algebra.py](refine/iff/gen_pin3_algebra.py)) following the symbolic-proof rules of `AGENTS.md`:

- [Pin3TraceData.lean](refine/iff/Pin3TraceData.lean) and [Pin3Trace.lean](refine/iff/Pin3Trace.lean) define the `1,287`-entry oracle trace `frozenTrace` and prove `fixture_cleanTrace : CleanTrace 1287 frozenTrace`, `parent_mem_unique`, and `leaf_digests_card_le_63` (`≤ 63` distinct leaf digests in `Pin3Wire.mapTrace frozenTrace`).
- [Pin3MerkleData.lean](refine/iff/Pin3MerkleData.lean) and [Pin3ParseNodes.lean](refine/iff/Pin3ParseNodes.lean) prove `txRecorded`, `fixture_parseProof_some`, `fixture_stopsMinimal`, `fixture_success`, `fixture_nodesOrd`, and `fixture_bodies_row` against the `14`-segment structured representation of `proofBytes37` in [Fixture8.lean](refine/fwd8/Fixture8.lean).
- [Pin3AlgebraData.lean](refine/iff/Pin3AlgebraData.lean), [Pin3AlgebraCore.lean](refine/iff/Pin3AlgebraCore.lean), and [Pin3Algebra.lean](refine/iff/Pin3Algebra.lean) prove all `43` finite-field arithmetic certificates over `M`, `F`, and `G`, establishing `fixture_acceptOrd` (full `AcceptOrd` for `Payment.Pin3.completeAir`), `fixture_readG_claims_0`, `fixture_readG_claims_1`, and `final_poly_ne_zero` (the decoded degree-`63` final polynomial is non-zero at every `z ∈ M`).
- [AcceptingFixture.lean](refine/iff/AcceptingFixture.lean) combines these results to prove:
  1. `fixture_wireAcceptance`, `fixture_modelAccepted_true`, `fixture_verify_true`, and `fixture_true_iff_true` (`verifier_pure`, zero `solana_hash` axioms): on `5406a314` (`byte6 = 70`) and `frozenTrace` (`1,287` queries), both sides of `fixture_verify_iff_model_recorded_pure` hold (`True ↔ True`; **proved**).
  2. `fixture_reject_empty_trace` (`verifier_pure`): the valid `ASPIS5FG` (`byte6 = 70`) proof `5406a314` is rejected (`False ↔ False`) on the empty trace `[]` (`CleanTrace 0 []`; **proved**).
  3. `fixture_reject_mutated_c1_root` (`verifier_pure`): flipping byte `16` (first byte of the C1 Merkle root, leaving the `16`-byte `ASPIS5FG` header and `byte6 = 70` intact) is rejected (`False ↔ False`) on the full `1,287`-query `frozenTrace` (**proved**).
  4. `frozenTrace_no_extract` (`standard`), `withdrawalFailure_on_frozenTrace`, `withdrawalFailure_inhabited` (`verifier_host`), `wireMiss_on_frozenTrace` (`standard`), and `verifierWireFailure_inhabited` (`verifier_pure`): because `final_poly_ne_zero` forces every point in `IOP.support` to have a checked folded leaf in `tM`, while `parent_mem_unique` and `leaf_digests_card_le_63` cap checked folded indices at `≤ 63`, `(IOP.support ...).card ≤ 63 × 4 = 252 < 256`, so no witness extracts from `frozenTrace` for any `claims` string, and therefore `∃ z, WithdrawalFailure fixturePay 1287 z`, `Rev.wireMiss fixturePay fixtureEnv 1287 frozenTrace`, and `∃ z, VerifierWireFailure fixturePay fixtureEnv 1287 z` all hold (**proved**).

Re-running the unmodified probe [refine/Referee/RefinePin3Probe.lean](refine/Referee/RefinePin3Probe.lean) (`rc=0`, `6.98` s, `4,672,356` KiB peak RSS, `0` swaps, **measured**) reports:

```
FIXTURE_STR  V2.Refine.Iff.Fixture.withdrawalProofHead  len=64952  magic=ASPIS5FG  byte6=70  first16=[65, 83, 80, 73, 83, 53, 70, 71, 2, 0, 0, 0, 0, 0, 0, 0]
FIXTURE_STR  V2.Refine.Fwd8.withdrawalHead              len=64952  magic=ASPIS5FG  byte6=70  first16=[65, 83, 80, 73, 83, 53, 70, 71, 2, 0, 0, 0, 0, 0, 0, 0]
```

Consequently, `verify_err_of_byte6_ne_70`, `not_modelAccepted_of_byte6_ne_70`, and `withdrawalFailure_false_of_byte6_ne_70` no longer apply to either fixture.

## 2. `BCHLink.Refinement` attribution and `V2-PIN-3` wire-trace alignment

We resolved both Check 1 defects identified in [REFEREE-REFINE-PIN3.md](REFEREE-REFINE-PIN3.md):

1. **Scan-ordered `BCHLink.Refinement` headlines (`HEADLINES.tsv` lines `77–79`).** We added [refine/fwd8/OrderedScaledPin3.lean](refine/fwd8/OrderedScaledPin3.lean), defining `orderedScaledOnlineWireFailure` on `Pin3Wire.mapTrace t`, `Pin3Wire.swapMagic x`, `Payment.Pin3.completeAir`, `Payment.Pin3.relation`, and `V2Model.Pin3AirRelation`, and instantiated its BCH-discharged bounds in [bchlink/BCHLink/Refinement.lean](bchlink/BCHLink/Refinement.lean) as `V2.Refine.Fwd8.Pin3.v2_ordered_scaled_online_byteOracle_pin3_proved` (with `_at_2_96_proved` and `_at_2_127_proved`, `standard` axioms, **proved**). In [replay/HEADLINES.tsv](replay/HEADLINES.tsv), we restored `V2-PIN-2` attribution (`REFEREE-BCHLINK.md`) on the three retained `V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle*_proved` rows and added the three new `V2.Refine.Fwd8.Pin3.*` rows under `REFINE-PIN3B.md`.
2. **Wire-trace alignment of `Rev.wireMiss`, `Rev.wire_bound`, `Rev.v2_online_byteOracle_scanOrder`, and `Iff.wireMiss_iff_exact`.** We updated [refine/rev/SoundTransport.lean](refine/rev/SoundTransport.lean), [refine/rev/WireBound.lean](refine/rev/WireBound.lean), and [refine/iff/TopIff.lean](refine/iff/TopIff.lean) so that `OnlineV2.wireFailure` and `Rev.wireMiss` evaluate `WireAcceptance` on `Pin3Wire.mapTrace t` and `Pin3Wire.swapMagic x`, transporting through `Pin3Wire.swapUser u` and `Pin3Wire.mapTrace_byteRun` without statistical loss. `TopIff.wireMiss_iff_exact` now holds as an exact definitional identity on `V2-PIN-3` wire traces matching `ModelAccepted` and `ModelExtracts`, and `TopIff.verifierWireFailure_implies_wireMiss_on_clean` and `TopIff.iff_adaptive_soundness_bound` bind directly through `Rev.wire_bound` (**proved**).

In the unmodified `Referee.RefinePin3Probe` output (**measured**), `V2.Refine.Iff.wireMiss_iff_exact`, `V2.Refine.Rev.v2_online_byteOracle_scanOrder_proved`, and `V2.Refine.Rev.wire_bound_proved` all carry the full `V2-PIN-3` wire-and-AIR cone (`pin2_hdr,pin3_hdr,mapTrace,swapMagic,pin2_rel,pin3_air,pin3_rel,pin3_model,pin3_extra`), with zero `pin2_air` (`Payment.completeAir`) on every `V2-PIN-3` headline.

## 3. Corrections to [REFINE-PIN3.md](REFINE-PIN3.md) figures and premises

We record the four factual corrections to [REFINE-PIN3.md](REFINE-PIN3.md) required by [REFEREE-REFINE-PIN3.md](REFEREE-REFINE-PIN3.md):

1. **Prefix SHA-256 call breakdown (`1,369`).** The proved per-stage decomposition in [campaign/MeterTranscript.lean](campaign/MeterTranscript.lean) and [campaign/MeterTrees.lean](campaign/MeterTrees.lean) is `224` (`preparation`: `82` `semantic` + `50` `ood` + `3` `initial` + `60` `affine` + `3 + 3 + 3` scalar draws + `17` `query` + `3` scalar draw) plus `21` (`finalChecks`: `3` scalar draw + `18` `folds`) plus `1,124` (`authentication`: `776` `firstTrees` + `348` `lastTree`, equalling `63` leaves + `1,061` parents), giving `224 + 21 + 1,124 = 1,369` (not `1 + 36 + 1,332 = 1,369`; **proved** and **measured**).
2. **Frozen transfer SHA-256 count (`1,275`).** The frozen `V2-PIN-3` transfer proof `aae7ac78017b7e54...` makes `1,275` SHA-256 calls (`190` transcript + `63` leaves + `1,022` parents; **measured**), whereas `1,254` was the count of the superseded `V2-PIN-1`/`V2-PIN-2` withdrawal `f4725dc3...`. The frozen `V2-PIN-3` withdrawal `5406a31451950239...` makes `1,287` SHA-256 calls (`190` transcript + `63` leaves + `1,034` parents; **measured**).
3. **`V2Model.Pin3TraceExtra` premise in campaign interleaving.** In [prefix/SharedSound.lean](prefix/SharedSound.lean#L68-L106), `V2.Campaign.realized_valid` and `V2.Campaign.sound_interleaved` take the additional hypothesis `(extra : ∀ i, V2Model.Pin3TraceExtra (family i).data.toStatement (w i).2.1.val)` (matching the `139`-link `V2-PIN-3` AIR relation `V2Model.Pin3AirRelation`), while `realView` still runs the frozen `V2-PIN-2` honest prover and the verifier runs on `Pin3Wire.mapTrace v.1`. Discharging that wire-header seam belongs to the separate `V2-PIN-3` prover/privacy port.
4. **Updated manifest and headline counts.** After this repair, [replay/SELECTION-V2.tsv](replay/SELECTION-V2.tsv) records `1,505` compiled modules, `11` library pins, `3` elaboration-time binary fixtures (`fwd8/SPL-withdrawal-fee37.bin`, `rev/withdrawal.bin`, `rev/transfer.bin`), and `310` headlines in [replay/HEADLINES.tsv](replay/HEADLINES.tsv) (`38` rows pointing to `REFINE-PIN3B.md`, `16` campaign/prefix rows pointing to `REFINE-PIN3.md`, and the `3` retained `V2-PIN-2` `fwd8.OrderedScaled` rows pointing to `REFEREE-BCHLINK.md`; **measured**).

## 4. Capped compilation receipts, `#print axioms` audit, and manifest verification

Every modified and added Lean module was compiled on `BUILD_HOST` in a fresh sibling workspace under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lean -j1 -M7000 -DElab.async=false` (`leanprover/lean4:v4.36.0-rc2`, commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`; Aeneas `0d21a9ec7bbbb110110cacc14464a47fd71c8705`, `Aeneas.olean` `1847435c...`). Every compiled target exited `0` with `0` swaps and `0` `sorryAx` (**measured**). A static scan across all added and modified `.lean` files found `0` occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, and `unsafe` (**proved**).

| Target module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Key `#print axioms` profile (`ALLOWLIST.tsv`) |
| --- | ---: | ---: | ---: | ---: | --- |
| `fwd8.OrderedScaledPin3` | `0` | `4.27` | `4,513,784` | `0` | `standard` (`[propext, Classical.choice, Quot.sound]`) |
| `rev.SoundTransport` | `0` | `11.20` | `4,684,948` | `0` | `standard` |
| `rev.WireBound` | `0` | `2.35` | `4,574,116` | `0` | `standard` |
| `rev.FixtureScan` | `0` | `2.15` | `4,667,416` | `0` | `standard` |
| `fwd8.Fixture8` | `0` | `11.88` | `4,694,272` | `0` | `standard` |
| `fwd8.RealOrder8` | `0` | `2.60` | `4,688,576` | `0` | `standard` |
| `fwd8.Withdrawal8` | `0` | `2.66` | `4,827,996` | `0` | `standard` (`withdrawal_order`), `verifier_host` (`forward_extracts_real`, `withdrawal_failure_bound`) |
| `iff.TopIff` | `0` | `2.57` | `4,738,640` | `0` | `standard` (`wireMiss_iff_exact`), `verifier_pure` (`verify_iff_model_*_pure`), `verifier_host` (`verify_iff_model_all_interfaces`) |
| `iff.NonVacuity` | `0` | `19.05` | `5,105,488` | `0` | `verifier_pure` (`fixture_verify_iff_model_recorded_pure`) |
| `iff.TransferNonVacuity` | `0` | `9.23` | `5,187,808` | `0` | `verifier_pure` (`transfer_verify_iff_model_recorded_pure`) |
| `iff.Pin3TraceData` | `0` | `34.67` | `4,802,540` | `0` | `standard` |
| `iff.Pin3Trace` | `0` | `30.18` | `4,807,804` | `0` | `standard` (`fixture_cleanTrace`, `parent_mem_unique`, `leaf_digests_card_le_63`) |
| `iff.Pin3MerkleData` | `0` | `20.42` | `5,668,104` | `0` | `standard` |
| `iff.Pin3ParseNodes` | `0` | `31.93` | `6,764,812` | `0` | `standard` (`txRecorded`, `fixture_parseProof_some`, `fixture_stopsMinimal`, `fixture_nodesOrd`) |
| `iff.Pin3AlgebraData` | `0` | `178.91` | `6,677,672` | `0` | `standard` |
| `iff.Pin3AlgebraCore` | `0` | `24.75` | `4,920,140` | `0` | `standard` (`fixture_distinct`, `fixture_first`, `fixture_second`, `fixture_check`, `final_poly_ne_zero`) |
| `iff.Pin3Algebra` | `0` | `26.70` | `4,902,768` | `0` | `standard` (`fixture_semantic`, `fixture_final`, `fixture_acceptOrd`) |
| `iff.AcceptingFixture` | `0` | `5.27` | `4,713,236` | `0` | `standard` (`fixture_wireAcceptance`, `fixture_modelAccepted_true`, `frozenTrace_no_extract`, `wireMiss_on_frozenTrace`), `verifier_pure` (`fixture_true_iff_true`, `fixture_reject_empty_trace`, `fixture_reject_mutated_c1_root`, `verifierWireFailure_inhabited`), `verifier_host` (`withdrawalFailure_inhabited`) |
| `iff.Referee.BchDischargeProbe` | `0` | `4.52` | `4,647,896` | `0` | `verifier_pure` |
| `BCHLink.Refinement` | `0` | `2.78` | `4,612,888` | `0` | `standard` (`Fwd8.Pin3.*`, `Rev.*`), `verifier_host` (`Fwd8.*_failure_bound_proved`) |
| `Referee.RefinePin3Probe` (unmodified) | `0` | `6.98` | `4,672,356` | `0` | `52/52` declarations match `ALLOWLIST.tsv` (`0` `sorryAx`) |

All local manifest and pin checks passed with exit `0` (**measured**):

- `python3 -B docs/v2-128/replay/build_manifest.py --check`: `OK: SELECTION-MODEL4.tsv matches the PIN-3 model sources`; `OK: SELECTION-V2.tsv matches (1505 compiled modules, 310 headlines)`.
- `bash docs/v2-128/replay/verify-v2.sh /tmp/unused --check-only`: exit `0` (identical output).
- `bash docs/v2-128/pin_check3.sh .`: `34 passed, 0 failed`.

**Where this comes from.** Developed on branch `v2-128-refine3b` (commits `0c2cd263d18` and `a158246e501`, plus the manifest and report commit) against frozen pin [V2-PIN-3](V2-PIN-3.md). All Lean compilations, `#print axioms` checks, and `Referee.RefinePin3Probe` runs executed in a dedicated sibling workspace on `BUILD_HOST` inside `6G`/`8G` `MemorySwapMax=0` cgroups.
