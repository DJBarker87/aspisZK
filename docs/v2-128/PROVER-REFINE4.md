## V2-PIN-3 port status (`AspisV2Prover/Funs.lean` `54792cd6`)

Target not yet established. Against the promoted V2-PIN-3 prover translation (`AspisV2Prover/Funs.lean` `54792cd6`, `Types.lean` `fa1fb4c0`, `FunsExternal.lean` `1a966f92`, `TypesExternal.lean` `42943cc4`), 26 modules under `docs/v2-128/prover-refine4/pin3/` compile on `BUILD_HOST` inside capped systemd scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j1 -M7000 -DElab.async=false`) with exit status `0`, zero warnings, zero errors, zero swaps, and zero `sorryAx` across 208 audited declarations (`docs/v2-128/prover-refine4/pin3/runs.tsv` and `axioms.tsv`, cumulative wall time 537.67 s, maximum peak RSS 6,732,692 KiB).

Two new modules compile strictly against pure V2-PIN-3 libraries (`AspisV2Prover` `54792cd6` and `pin3rankref-20261220/work/lib`, with no `zk436` or `geom-20261219` dependency):

- `CopyHelperPin3.lean` (3.13 s, 4,367,320 KiB, 12 declarations, standard axioms only) proves `COPY_LINKS_24_COUNT = 139`, `COPY_PATTERNS_24_COUNT = 16`, `N_GL = 32`, `N_SCRATCH = 83`, the exact values of `RECIPIENT_SALT_HEAD_TAG` (`1140850823`), `RECIPIENT_SALT_TAIL_TAG` (`1140850824`), producer rows `492` and `508`, exact equality of `ACTIVE_ROW_MASKS_24` with `V2.ZK.Concrete.active`, exact equality of all 139 `COPY_LINKS_24` entries (including links `133..138` and row-1019 sentinels) with `V2.ZK.Pin3.links` on every field, `V2.ZK.Pin3.occupied` placement and support equality via `V2.ZK.Pin3.layout`, exact unfolding of `recipient_salt_offsets_24` and `build_copy_helper_f5w24` (no `IntoIter`, no closure, no `ArrayIntoIterSpec`), and the row-1019 sentinel index `16 * VALUE_AUX_BLOCK + 11 = 1019` in `add_occupancy_lanes_24`.
- `TraceNoisePin3.lean` (3.72 s, 4,223,360 KiB, 2 declarations, standard axioms only) proves `is_free_base_cell_24.B63_FREE[11] = 4`, `Concrete.width 63 11 = 23`, `Fintype.card Concrete.Free = 8246`, and exact agreement of `is_free_base_cell_24` with `27 - Concrete.width (r / 16) (r % 16) ≤ c` across all `1,023 × 27` noise-loop cells.

Fourteen `prover-refine4` modules compile against V2-PIN-3 `AspisV2Prover` (`54792cd6`), supported by seven unchanged `prover-refine2` modules (`Sha256`, `ProverBase`, `OrdinarySample`, `MaskSampler`, `ProverTranscript`, `SeedDerivation`, `RetrySchedule`), ported `pin3/ProverMerkle.lean` (`copy_helper_double_pole_skips` updated to `idx < 139`, `pin3_pat_eval`, `off_head`/`off_tail`), unchanged `QuinticArith`, and `pin3/Pin3Compat.lean` (a `Priv.P14`-free helper slice from `prover-refine3`):

- Ported `pin3/Prover4Base.lean` (8.07 s, 4,386,668 KiB), `pin3/PublicBytesRefine.lean` (3.45 s, 4,299,308 KiB, with `PaymentPublic24Valid` updated for the three new V2-PIN-3 lane-9 nonzero checks on `recipient_commitment[9]` and `change_commitment[9]`), and `pin3/MaskMaterialRefine.lean` (2.23 s, 4,272,444 KiB, unused `AttemptRefine` import dropped).
- Unchanged modules compiling verbatim against V2-PIN-3: `MerkleTreeRefine` (10.24 s), `MultiproofRefine` (10.46 s), `CircleOrderAndSimd` (6.39 s), `BlockDomainRefine` (23.14 s), `FastDomainRefine` (8.63 s), `TranscriptAndOodRefine` (8.96 s), `SumcheckRefine` (110.17 s), `SumcheckDriverRefine` (95.46 s), `OpeningAndFoldRefine` (45.79 s), `CommitC1C2Refine` (72.99 s), and `CommitFoldedAndOpenRefine` (66.85 s). Note that `ProverMerkle` and the modules importing `Priv.P11.{Leaves,PublicReads}` or `Priv.P12.Wire` still link against `zk436-20261220/lib` (V2-PIN-2) until the upstream `Priv.P11..P15` libraries are ported to V2-PIN-3.

Six `prover-refine4` modules remain blocked on upstream V2-PIN-3 library ports and are not claimed for V2-PIN-3: `RankGuardsRefine`, `HidingElimRefine`, `HidingRankRefine` (PIN-3 `ranks_joint_g` checks `na = 211`, `813` inactive / `422` active rows vs `207`/`817`/`414`), `CommitHelpersRefine`, `WireAssemblyRefine` (`MAGIC` changed from `"ASPIS5BG"` to `"ASPIS5FG"`, `DOMAIN_TAG` from 23 to 26 bytes, `read_state_f5_with_slices` header buffer from 80 to 96 bytes), and `AttemptComposeRefine`. Specifically, `Priv.P14` (`realTrace`, `Match`, `Masks`, `RealArith`, `Instance`, `Attempted`, `Causal`, `Owner`), `Priv.P15` (`FreeDisjoint`, `NonVacuity`), `Priv.P11.{Cache,Draw,Leaves,Paths,PublicReads,Slots}`, and `Priv.P12.{Capacity,FinalRounds,Wire}` on `BUILD_HOST` still fix the V2-PIN-2 layout (`8,250` free cells, `207` active rows, `133` links, and `Wire.headerBytes = "ASPIS5BG"`), so whole-attempt composition to V2-PIN-3 `Wire.real` cannot be proved until those upstream modules are ported to `8,246` free cells, `211` active rows, `139` links, and `"ASPIS5FG"`.

# Prover Refinement Pass 4 (V2-PIN-2)

Target not yet established. This document records the completed single-attempt Lean `4.36.0-rc2` refinement of `f5w24_prover.prove_f5w24_attempt` against the pinned V2-PIN-2 prover translation `AspisV2Prover/Funs.lean` (`4dced9af`). All 20 modules under `docs/v2-128/prover-refine4/` compile individually on the build host in capped systemd scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j1 -M7000 -DElab.async=false`) with exit status `0`, zero warnings, zero errors, and zero `sorryAx` across 142 audited declarations.

The overall classical security claim above 128 bits without grinding is not established by this refinement alone. The open obligations are porting these 20 modules to the V2-PIN-3 prover translation `AspisV2Prover/Funs.lean` (`54792cd6`, covering the Faerie Gold salt derivation, links 133 to 138, and the row-1019 sentinels), composing the single-attempt result with the multi-payment lazy random-oracle derivation, discharging the external Rust standard library and cryptographic specifications listed verbatim below, and completing an independent referee audit.

## What was proved

The single-attempt theorem `V2.ProverRefine4.prove_f5w24_attempt_refines_wire` in `docs/v2-128/prover-refine4/AttemptComposeRefine.lean` chains the translated execution of `f5w24_prover.prove_f5w24_attempt` from initial public-statement encoding through 65,372-byte wire assembly. Whenever an attempt returns `Ok (proof, ranks)`, `AttemptWireOk` establishes that the emitted bytes equal the header, semantic payload (8,024 bytes), out-of-domain evaluations (1,800 bytes), inactive sum (40 bytes), sumcheck round messages `c0` and `c1` (240 bytes each), folded root (32 bytes), final message (2,560 bytes), 21 openings, three padded Merkle multiproof slots (347, 347, and 307 nodes of 32 bytes each), certificate sumcheck transcript (480 bytes), and 21 inverse-divisor geometry rows. Whenever an attempt aborts, the theorem establishes that it returns `Err verifier.Error.Rejected` or `Err verifier.Error.Transcript`.

The follow-up items from `REFEREE-PROVER-REFINE3.md` and `REFEREE-MULTIRHO.md` are resolved as follows.

1. **Abort-or-match form (F1).** `AttemptComposeRefine.lean` defines `RefinesUntilFailure` with the exact shape of `V2.MultiRho.RefinesUntilFailure` (`archive/v2-128-multirho:docs/v2-128/multirho/Aborts.lean:120`), namely `∀ z, checkedRun z = (actual z).map some ∨ checkedRun z = PMF.pure none`. The lemma `attempt_refinesUntilFailure` lifts any single-attempt execution satisfying the `Ok`/`Err Rejected`/`Err Transcript` disjunction through `attemptToOptionPMF` (defined via Aeneas's `Result.match`) into `RefinesUntilFailure`.
2. **Mask expander order (F2).** `MaskMaterialRefine.lean` inspects `MASK_EXPAND_DOMAIN`, `SeedExpander.new`, and `SeedExpander.next_word`. The domain string equals `"aspis:state-only:private-mask-expand:v1"`, `SeedExpander.new` initialises `counter := 0#u64` and `word := 8#usize`, and `SeedExpander.next_word` uses a running counter (`0, 1, 2, ...`, incrementing by `1` every eight `U32` words) hashing `(MASK_EXPAND_DOMAIN, seed, counter.to_le_bytes)`. The real prover does not use the identity or fixed-pair order, so downstream privacy composition must instantiate `privacyWith` with the running-counter permutation.
3. **Discharging `hpub`, `hmat`, and `hn2`.** `PublicBytesRefine.encode_public_bytes_ok` proves that any `pub` satisfying `PaymentPublic24Valid pub.payment` encodes successfully to a 2,037-byte vector (`prove_f5w24_attempt_refinesUntilFailure_of_pub_valid` exposes this directly). `MaskMaterialRefine.mask_material_success_sets_consumed` proves that any successful call to `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref` sets `pr.consumed = true` and implies `field_entropy ≠ zeroBlk`, discharging both `hmat` and `hn2` from `hmat_run`.
4. **Actual `commit_helpers` body and remaining sub-functions.** `CommitHelpersRefine.commit_helpers_refines_to_prove_opening` unfolds the actual `f5w24_prover.commit_helpers` body and steps through it to either `Err Rejected` (when `sample_ood_f_simul` returns `none`) or `f5w24_prover.prove_opening`. `CommitC1C2Refine.lean`, `CommitFoldedAndOpenRefine.lean`, `TranscriptAndOodRefine.lean`, `OpeningAndFoldRefine.lean`, `SumcheckRefine.lean`, `SumcheckDriverRefine.lean`, `RankGuardsRefine.lean`, `HidingElimRefine.lean`, `HidingRankRefine.lean`, and `WireAssemblyRefine.lean` prove refinements for `commit_c1_f5`, `commit_c2_f5`, `commit_folded_g`, `eval_at_ood`, `PointWeightsF5W24`, `prove_sumcheck_f5`, `prove_opening`, circle LDE, 8-stage FFT, folding, query sampling, rank and trace guards, geometry hints, certificate sumcheck, multiproof assembly, and wire assembly.

## Measured build results

All figures in the table below are measured from single-file compiles on `BUILD_HOST` under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lake env lean -j1 -M7000 -DElab.async=false`. Complete per-declaration `#print axioms` output (142 declarations, zero `sorryAx`) is recorded in `docs/v2-128/prover-refine4/axioms.tsv`. Cumulative single-file wall time is 768.49 s and maximum peak RSS is 7,151,080 KiB (6.82 GiB), with zero swaps across all 20 modules.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source SHA-256 (prefix) | Declarations |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| `Prover4Base` | 0 | 7.99 | 4,440,244 | 0 | `4aee9b31c422` | 20 |
| `MerkleTreeRefine` | 0 | 9.66 | 4,536,040 | 0 | `17d8057d5c14` | 10 |
| `MultiproofRefine` | 0 | 10.64 | 4,535,332 | 0 | `f5a57b9842ad` | 2 |
| `CircleOrderAndSimd` | 0 | 6.18 | 4,446,260 | 0 | `d41e66958192` | 11 |
| `BlockDomainRefine` | 0 | 25.25 | 5,347,180 | 0 | `ff2ae37f91b1` | 3 |
| `CommitC1C2Refine` | 0 | 77.76 | 6,772,608 | 0 | `eda9df7a8c51` | 6 |
| `FastDomainRefine` | 0 | 8.60 | 4,431,836 | 0 | `2b3d23cdc947` | 4 |
| `CommitFoldedAndOpenRefine` | 0 | 60.58 | 5,525,580 | 0 | `091831ee77bd` | 5 |
| `TranscriptAndOodRefine` | 0 | 8.79 | 4,477,652 | 0 | `817a29142425` | 6 |
| `SumcheckRefine` | 0 | 104.74 | 5,321,540 | 0 | `5bcae36185ae` | 15 |
| `SumcheckDriverRefine` | 0 | 110.34 | 5,624,844 | 0 | `e70e69cce641` | 3 |
| `CommitHelpersRefine` | 0 | 24.59 | 5,406,604 | 0 | `99056b816207` | 1 |
| `OpeningAndFoldRefine` | 0 | 44.51 | 5,298,280 | 0 | `3cdc6f5f8f2d` | 15 |
| `PublicBytesRefine` | 0 | 3.16 | 4,405,700 | 0 | `3b0725505515` | 6 |
| `MaskMaterialRefine` | 0 | 2.15 | 4,376,848 | 0 | `fd7b036653a3` | 8 |
| `RankGuardsRefine` | 0 | 60.70 | 6,333,768 | 0 | `fadb453f13d6` | 6 |
| `HidingElimRefine` | 0 | 41.64 | 6,581,644 | 0 | `76a8d04ebd2b` | 2 |
| `HidingRankRefine` | 0 | 83.46 | 7,151,080 | 0 | `cba6871766e8` | 2 |
| `WireAssemblyRefine` | 0 | 69.83 | 7,084,380 | 0 | `cdec111207b2` | 13 |
| `AttemptComposeRefine` | 0 | 7.92 | 5,432,060 | 0 | `18579ad8f4bb` | 4 |

No estimated quantities are used for build results. Every figure above is measured directly from `/usr/bin/time` logs in the isolated `BUILD_HOST` workspace. Note that the baseline RSS for importing the six top-level `.olean` libraries in `AttemptComposeRefine` was measured separately at 4,420,288 KiB in 1.65 s with zero swaps.

## Remaining premises verbatim

The theorem `V2.ProverRefine4.prove_f5w24_attempt_refines_wire` carries the following explicit premises (in addition to Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`, and the translated Aeneas external Rust declarations listed in `docs/v2-128/prover-refine4/axioms.tsv`):

- Oracle specification: `hO : SingleOracle inst hash O`.
- External Rust standard library specifications: `hlt : ArrayLtU64Spec`, `hrc : RangeContainsUsizeSpec`, `hbt : FreshBTreeSetInsertSpec`, `hz : ZeroizingSpec`, `hbox : BoxArray27InitSpec`, `hopt : OptionTrySpec`, `htr : TryReserveExactSpec`, `htrunc : VecTruncateSpec`, `hclr : VecClearSpec`, `hie : ResultIsErrSpec`, `hsort : SliceSortUnstableU32Spec`, `hdedup : VecDedupU32Spec`, `hrev : U32ReverseBitsExactSpec`, `hrev8 : U8ReverseBitsExactSpec`, `hdrop : CoreMemDropSpec`, `hiter : ArrayIntoIterSpec aspis_statement.pool_v1.f5w24_copy.CopyLink24 133#usize`.
- Statement and witness validity: `_hv : PaymentPublic24Valid pub.payment`, `hvar : match pub.payment with | .PrivateTransfer _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer | .Withdrawal _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal`, `happ : s.appendIndex = pub.transition.live_snapshot.next_pair_index.val`, `hterm : TerminalF5W24Spec pub termFn`, `hwf : Trace24WF trace`, `hsh1024 : SharedLoPointsInv 1024 shared1024`, `hsh256 : SharedLoPointsInv 256 shared256`.
- Derived public encoding and salts: `hpub_eq : PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (core.result.Result.Ok pub_bytes)` (discharged separately from `PaymentPublic24Valid pub.payment` by `encode_public_bytes_ok`), `hpub_len : pub_bytes.val.length = 2037`, the naming equalities `hstmt`, `hmn`, `hls`, `hfe`, `hctx`, `hbind`, `hsr`, `hc1s`, `hc2s`, `hfs`, and the non-zero checks `hn1 : mask_nonce ≠ zeroBlk`, `hn3 : leaf_seed ≠ zeroBlk`.
- Mask material and draws: `hmat_run` (calling `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref` and returning `Ok mat, pr`; `hmat` and `hn2` are derived from it via `mask_material_success_sets_consumed`), `hseq : rustRunningSeq O (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 126#u8 0#u32) 8250 0 = some (ms, cnt_end)`, `hd_ok`, `hh1_ok`, `hh2_ok` (requiring `(colRowDraw ... j).isSome` for all `j : Fin 1024`).
- Trace and sumcheck-zero bridge: `htr_ref` (mapping the noised trace to `V2.Sound.IOP.Payment.base (V2.ZK.Campaign.Seeded.Online.Wire.Joint.realTrace t x 0)`) and `hsum_zero` (sumcheck sum equals zero and `SumcheckDeg27 cols df termFn wf`).
- Circle parameterisation and verifier replay: `hparam` (rational parameterisation for any canonical out-of-domain triple `(z0, z1, z2)`) and `hrep` (for any 64,472-byte prefix `pref3`, there exist `rel_claim, query_claim : Decic` satisfying `VerifierReplaySpec`).

Notice also that `CommitHelpersRefine.lean` leaves the abort case `sample_ood_f_simul = Result.ok none` explicitly as the `Err Rejected` branch of the theorem, and `WireAssemblyRefine.lean` leaves `v_q < 21` and failed hiding or trace guards as explicit `Err Transcript` and `Err Rejected` branches.

## Memory and reduction incidents

Three jobs hit pathological reduction or memory pressure during development. None was rerun unchanged with a larger cap.

1. **`push_batch_f` / `push_batch_g` (`HidingRankRefine` draft, exit 134, 7,349,548 KiB RSS).** Fifty-four inline `rw [ite_eq_right (by omega)]` calls caused heap exhaustion. Replacing them with a pure natural-number lemma `batch_idx_eq` resolved the step.
2. **Monolithic `HidingRankRefine.lean` (3,961 lines, exit 134, 7,182,328 KiB RSS).** The combined Gaussian-elimination and batch-matrix module exceeded the cap. Splitting it into `HidingElimRefine.lean` (41.64 s, 6,581,644 KiB) and `HidingRankRefine.lean` (83.46 s, 7,151,080 KiB) brought both cleanly under 8 GiB with zero swaps.
3. **Initial `AttemptComposeRefine.lean` (cancelled after 4 min at ~10.7 GiB shared RSS; second run exited 134 at 7,286,008 KiB in 27.14 s).** Nested `let` bindings repeated across six hypotheses and an inline `let`-heavy conclusion caused exponential elaboration blowup. Extracting the wire postcondition into a top-level `def AttemptWireOk`, marking `c1LeafDigest`, `c2LeafDigest`, `foldedLeafDigest`, `c1Col32`, `c2Col10`, `foldedCol10`, `certSumcheckTrace`, `modelLeafSalt`, and `attemptContext` `[local irreducible]`, flattening the repeated `let` bindings into equality-constrained parameters, and switching `attemptToOptionPMF` to `Result.match` reduced the compile to 7.92 s and 5,432,060 KiB peak RSS with zero swaps.

## Where this comes from

Branch `v2-128-prover4` holds all 20 modules under `docs/v2-128/prover-refine4/` and the machine-generated audit log `docs/v2-128/prover-refine4/axioms.tsv`. Key final commits are `9c38e5e72a5` (`WireAssemblyRefine.lean`) and `f5edd77e631` (`AttemptComposeRefine.lean`). The pinned V2-PIN-2 prover translation is `AspisV2Prover/Funs.lean` (`4dced9af`). Nothing outside `docs/v2-128/` was edited.
