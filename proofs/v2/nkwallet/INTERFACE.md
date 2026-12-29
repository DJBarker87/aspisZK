# Interface for the V2-PIN-8 Split-Key Wallet Coupling (`nkwallet/`)

This document specifies the shared Lean types, staging conventions, namespaces, tape abstractions, and theorem contracts between the three parallel lanes (`mask`, `arith`, `join`) that discharge the two open fields `WalletCodeNK.matching` (`KeyTapeMatchingNK`) and `WalletCodeNK.drive_close_tape` in [WalletCodeNK.lean](../nkrefine/WalletCodeNK.lean) against the pinned [V2-PIN-8](../V2-PIN-8.md) translations (`AspisV2Pin8` `a99cc563`, `AspisV2ProverPin8` `4c82b27d`, `AspisV2ClientPin8` `d9787e0d`, and `AspisV2Pool` `25c09b9f`).

## 1. Pinned V2-PIN-8 Parameters and Upstream Modules

All three lanes target the V2-PIN-8 split-nullifier-key layout defined in [Base.lean](../nkmodel/Base.lean), [Copy.lean](../nkmodel/Copy.lean), [RankNK.lean](../nkmodel/RankNK.lean), [PrivacyNK.lean](../nkmodel/PrivacyNK.lean), and [ProverNK.lean](../nkrefine/ProverNK.lean):

- Circuit rows: `1,024` total, `215` active (`!inactiveBoolNK j`), `809` inactive (`inactiveBoolNK j`), `220` common free rows (`common`), `744` spare D columns (`!selected`), D balancing row `960` (`balanceRowNK`, coefficient index `15`), row `1023` inactive.
- Helper and joint columns: `1,618` inactive helper entries (`2 * 809`), `2,362` spare joint columns (`1,618 + 744`), `280` selected D columns, `430` active helper columns (`2 * 215`).
- Copy schedule: `139` copy links (`V2Model.NK.edgesNK`, `COPY_LINKS_24_COUNT = 139`, adding link `138`, tag `0x4400008a`, copying row `59[0..9]` to row `0[10..19]`).
- Draw and call counts: `drawsNK = 8,246` relation-free base draws (`29,591` total base draws), `V2.ZK3.Pin3.reads drawsNK = 151,520,000` internal calls.
- Transcript header: `pin8Header` (74 bytes, domain tag `"v2-f5h-a2t-gaff-b21-q21-nk1"`), linked to the 74-byte V2-PIN-7 header `header` (`"v2-f5h-a2t-gaff-b21-q21-fg5"`) by the exact involutive bijection `Pin8Wire.swapHeader8 : Bytes → Bytes` ([ExplicitVerifierNK.lean](../nkrefine/ExplicitVerifierNK.lean)).
- Privacy ceiling: `D_NK n r := V2.ZK3.Pin3.privacyBoundOfFree drawsNK n r 0 0` (`D_NK (2^20) (2^96) < 620901 / 10^45`) plus `seedCollisionLossNK := 1 / 2^211`, giving `< 2^(-3256 / 25) = 2^-130.24`.

## 2. Staging, Diff Summary, and Shared Prover Tape Abstraction

All three lanes stage the raw V2-PIN-8 Aeneas emissions identically using [stage_pin8.py](../nkrefine/stage_pin8.py) against [pin24-raw-lean.sha256](../pin24/pin24-raw-lean.sha256), producing sibling namespaces `AspisV2Pin8`, `AspisV2ProverPin8`, and `AspisV2ClientPin8`. Because `AspisV2ProverPin8.Types` re-exports `AspisV2Prover.Types` directly and `AspisV2ClientPin8.Types` re-exports `AspisV2Client.Types` while redefining only `PairInputNoteWitness24`, unchanged PIN-7 `.olean` libraries are reused strictly read-only via `LEAN_PATH`. Additionally, [stage_client_pin8_ext.py](join/stage_client_pin8_ext.py) re-exports the four concrete PIN-7 client external helpers (`core.array.iter.IntoIter := List T`, `into_iter`, `next`, `core.option.Option.and_then`) in `AspisV2ClientPin8/FunsExternal.lean`.

Ignoring doc-comment line numbers, `AspisV2ProverPin8/Funs.lean` differs from `AspisV2Prover/Funs.lean` in 12 definitions (`ACTIVE_ROW_MASKS_24`, `COPY_LINKS_24_COUNT`, `COPY_LINKS_24`, `Selectors24.active`, `TAG_BLOCKS`, `TAG_OFFSETS`, `TAG_VALS`, `add_schedule_lanes_24`, `DOMAIN_TAG`, `ranks_joint_g`, `S2_INACTIVE_GROUPS`, `S2_INACTIVE_MASKS`), plus two added Poseidon constants (`AUTH_DOMAIN`, `OWNER_TWEAK`) and one removed constant (`DOMAIN_OWNER_KEY`). `AspisV2ClientPin8` adds 6 client-specific changes (`build_common_24`, `derive_auth_key_24`, `pair_forest_global_root_24`, `split_owner`, `owner_matches`, `prepare_24`) plus `PairInputNoteWitness24.auth_secret`.

The three lanes share the following finite tape and randomness types:

1. **Eager byte oracle and payment seeds** ([Wallet7NK.lean](join/Wallet7NK.lean), [GameNK.lean](../nkmodel/GameNK.lean)):
   - `MultiRho3.Randomness U n := Deferred.Table U × (Fin n → RO.Digest)`, matching `SeedsNK n := Fin n → V2.Sound.RO.Digest`, with uniform law `V2.Coupling.NK.coins U n` and eager oracle `Adaptive.oracle U x z`.
   - `swapHeader8` lifts to measure-preserving equivalences on `Deferred.Table U` (when `U` is `swapHeader8`-closed), on `Exchange.Trace` (`Pin8Wire.mapTrace8`), and on `pin8H H := fun k => H (swapHeader8 k)`.
2. **Per-payment private-draw tape and campaign coin space**:
   - Single-payment private words: `AllWords := V2.ZK3.Campaign.Seeded.Online.Forest.Derivation.Extended.Schedule.AllWords`.
   - Campaign tape space: `CoinsForNK (n r : ℕ) := (Fin n → AllWords) × (Fin r → Digest)` (`V2.ZK3.Campaign.Seeded.Online.Wire.Joint.CoinsFor n r`).
   - Trial pool type: `PoolNK := V2.ZK5.Honest.Trial.Pool` (`V2.ZK3.Honest.Trial.Pool`), with `EnumerationNK := Fin orderF ≃ F`.
3. **NK rank condition and guard**:
   - `fourNK (blocksNK p)` ([PrivacyNK.lean](../nkmodel/PrivacyNK.lean)) and `ColumnsNK.passes p` (the 809-inactive-row column-span condition).
   - `checkNK e node i` and `check12NK e node i` ([GuardSZNK.lean](mask/GuardSZNK.lean)), replacing B3 `four` with `fourNK (blocksNK ...)` and B3 `inactive` with `inactiveBoolNK`.
   - `sectionDNK` and `ChangesNK` ([PrivacyNK.lean](../nkmodel/PrivacyNK.lean)): balanced masking shifts on `BalancedNK p`.
4. **NK witness and arithmetic abstraction** (bridging `arith`, `mask`, and `join`):
   - `baseNK` / `AirNK` (139 copy links, 215 active rows, split `sk`/`nk` blocks 0, 3, 25, 26).
   - `realArithNK`, `IsRealMaskedNK`, `ValidPaymentNK`, `RealWitnessesNK` ([B12P14RealArithNK.lean](mask/B12P14RealArithNK.lean), [B12P14InjectNK.lean](mask/B12P14InjectNK.lean)).
   - `MaskInterfaceNK` and `JoinInterfaceNK` ([ArithInterfaceNK.lean](arith/ArithInterfaceNK.lean)).

## 3. Lane Ownership and Boundaries

| Lane | Directory | Namespace prefix | Owned deliverables |
|---|---|---|---|
| `mask` | `docs/v2-128/nkwallet/mask/` | `V2.NKWallet.Mask` | Rank5/P12 Schwartz-Zippel for `fourNK` (`RankUpperNK`, `CertLinkNK`, `DegreeNK`, `GuardSZNK`); NK `B12P14*` stack (`B12P14RealArithNK` through `B12P14MeasureNK`, `B12PrivacyNK`); `swapHeader8` transport for `b21-q21-nk1`; per-key `KeyTapeMatchingFourNK` constructor. |
| `arith` | `docs/v2-128/nkwallet/arith/` | `V2.NKWallet.Arith` | Unchanged-leaf transport (`ProverLeafNK`); refinement of `AspisV2ProverPin8` arithmetic, 139-link copy helpers, 809-inactive-row masks, D balancing at row `960`, `ranks_joint_g` (`na = 215`), `trace_guard_w24`, sumcheck/commit/cert/opening/attempt/replay drivers under `b21-q21-nk1`, hash abstraction (`ArithGeneraliseNK`), and OpenHash decision coupling (`ArithDecisionNK.attempt_nk_open_refines_wire`). |
| `join` | `docs/v2-128/nkwallet/join/` | `V2.NKWallet.Join` / `NK` | Port of `pin5_below10` (16 modules), `join10` open-hash/split/coupling modules, `AspisV2ClientPin8` split-key trace construction (`made_valid_air_nk`, `bytesNK`), worker readiness (`preparedNK_of_alloc`), driver soundness (`acceptedNK`), client-to-prover equivalence (`serialEqNK`), cross-lane composition with `mask` and `arith`, and final assembly of `WalletCodeNK` without `matching` and `drive_close_tape`. |

## 4. Delivered Contracts

### Lane `mask` (`nkwallet/mask/`, 14 modules, merged)

1. **NK rank-guard Schwartz-Zippel bound**: `failureNK`, `failure12NK`, `fresh_acceptance_fourNK`, `TrialsFourNK`, and `publishFourNK` (`≤ publicationNK n r`).
2. **Per-key `KeyTapeMatchingFourNK` construction**: `keyTapeMatchingFourNK_of_frontier`, `keyTapeMatchingFourNK_direct`, `tapes_close_fourNK`, `campaignPrivacyNK`, `wallet_matching_privacy_nk`, `ownerPrivacyNK`, and `ownerPrivacyWithSeedNK` (`< 2^-130.24`).
3. **Header-bijection transport for `"v2-f5h-a2t-gaff-b21-q21-nk1"`**: `pin8Header_privacy_nk` via `swapHeader8` / `pin8H` / `mapTrace8` with zero additional statistical loss.

### Lane `arith` (`nkwallet/arith/`, 26 modules, merged)

1. **Unchanged prover leaf parity (`ProverLeafNK`)**: exact equality `AspisV2ProverPin8.<f> = AspisV2Prover.<f>` across all unchanged helpers reachable from `prove_f5w24_with_master_seed`, `prove_f5w24_attempt`, `build_certificate_and_hints_f5`, `PreparedF5W24.from_proof_with_slices`, `read_state_f5_with_slices`, `encode_public_bytes`, and `SharedLoPoints.new`.
2. **Balanced helpers, hiding noise, terminal, copy helper, and point weights**: `ArithBalancedNK` (`derive_balanced_d_loop_eq_960`, `derive_balanced_d_exact_nk`, `derive_balanced_h_padding_exact_nk`), `ArithNoiseNK` (`apply_hiding_noise_24_nk_refines`), `ArithModelBalanceNK` (`hiding_noise_matches_model_nk`), `SelectorsActiveProverNK`, `ProverBlocksNK`, `ProverCopyNK` (`terminal_f5w24_nk_refines`), `CopyHelperProverNK`, and `PointWeightsProverNK`.
3. **Rank guards and gates**: `HidingRankProverNK` (`ranks_joint_g_nk_refines`, `hiding_rank_f5_nk_refines`), `RankGuardsProverNK` (`trace_guard_w24_nk_refines`), `ArithGatesNK` (`trace_guard_iff_rank12_nk`, `hiding_rank_iff_joint_nk`).
4. **Attempt, commit, certificate, opening, replay, and OpenHash decision coupling**: `ArithPublicBytesNK`, `CheckpointsNK`, `ArithGateSplitNK`, `SumcheckDriverProverNK`, `CommitHelpersProverNK`, `CertProverNK`, `OpeningProverNK`, `AttemptProverNK`, `ReplayProverNK`, `ArithGeneraliseNK`, and `ArithDecisionNK` (`attempt_nk_open_refines_wire`, `openPinnedAt11_of_alloc_nk`, `shared_lo_points_inv_of_new_nk`, `trace24WF_and_rawRows_of_client_nk`, `terminal_f5w24_nk_spec_of_ok`).
5. **Conditional campaign composition**: `ArithInterfaceNK`, `OrderedBound15NK`, and `ClientTenBound15NK`.

### Lane `join` (`nkwallet/join/`, 143 compiled modules, complete)

1. **Bottom-up function parity**: `ProverParityNK` (38 defs), `ClientParityNK` (185 defs), `WorkerParityNK` (277 defs), `WorkerParityHashNK`.
2. **`pin5_below10` ports (16 modules)**: `ProverBaseNK` through `PrivacyNKBridge`.
3. **Open-hash driver and lower `join10` (28 modules)**: `DriverNK` through `LedgerLawNK` (`OpenHashPin8.AspisV2ProverPin8.*`).
4. **R16 split-key trace construction and AIR validity (18 modules)**: `BuilderNK` through `CopyClassesNK`, exporting `V2.ClientProof.Round.NK.made_valid_air_nk` and `V2.ClientProof.Construction.Request.NK.bytesNK`.
5. **Worker-pool session readiness, driver callbacks, and client-to-prover equivalence (16 modules)**: `SharedClientNK` through `MonoIso8NK`, exporting `Workspace.NK.preparedNK_of_alloc`, `Driver.NK.acceptedNK`, `Iso8NK.reservedSuffix8_of_alloc_nk`, and `Iso8NK.serialEqNK`.
6. **Upper `join10` adaptive coupling and real client hooks (21 modules)**: `Stop12NK` through `Decision15NK`, `ClientHooksNK`, `ClientExecutionNK`, `Campaign15NK`, `Bound15NK`, and `ClientRealHooksNK`, wired directly to `GuardSZNK.check12NK` / `B12P14AttemptedNK.check12NK3`.
7. **Split-key campaign privacy and seed-coupled comparison (16 modules)**: `Normal12NK`, `Helper3NK`, `OnlineNK`, `ReorderNK`, `ReplayJoinNK`, `RealArithInstanceNK`, `RenderInjectNK`, `CoupledInvNK`, `CoupledStepNK`, `CoupledNK`, `Seeds7NK`, `Compare7NK` (`balancedNK`, `walletTableNK`, `distanceNK_single`), and supporting bridges.
8. **Prover arithmetic opening, replay, and OpenHash decision bridge (22 modules)**: `FieldOrderNK`, `ArithCertTraceNK`, `ArithGateSplitBridgeNK`, `ArithPrefixNK`, `ArithLogNK`, `ArithExactMasksNK`, `ArithCommitMathNK`, `ArithCommitLogNK`, `ArithCommitOodNK`, `ArithTerminalNK`, `ArithCommitNK`, `ArithStage2NK`, `ArithOpeningLogNK`, `ArithOpeningRowsNK`, `ArithOpeningNK`, `ArithReplayQueriesNK`, `ArithReplaySemNK`, `ArithReplayNK`, and `ArithDecisionBridgeNK` (`decision15_arithmetic_exact_nk`, zero hash-oracle axioms).
9. **End-to-end client and game wallet privacy (`Client7NK`, `Wallet7NK`) and `nkrefine` closeout**: `Client7NK.client7_nk` and `Wallet7NK.marginal_nk` discharge `WalletCodeNK` without `matching` (`KeyTapeMatchingNK`) or `drive_close_tape`, restating `pool8_code`, `native_pool8_general_code`, `spl_pool8_general_code`, `single8_code`, `native_pool8_code`, and `spl_pool8_code` in [Single8Code.lean](../nkrefine/Single8Code.lean).

## 5. Build and Hygiene Conventions

- Every module compiles singly (`-j1 -M7000 -DElab.async=false`) inside a capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) into a lane-local fresh object directory, reading the pinned PIN-7 caches strictly read-only via `LEAN_PATH`.
- Every module records its build metrics (`target`, `exit`, `wall_s`, `peak_rss_kib`, `swap_kib`, `axioms`) in `docs/v2-128/nkwallet/<lane>/runs.tsv`.
- Zero `sorry`, zero `ofReduceBool`, zero `trustCompiler`, and zero axioms outside the 86-name baseline in [axioms-pin6.tsv](../auditfix/axioms-pin6.tsv).
