# Composed per-payment completeness on V2-PIN-8

An honest wallet that reaches any state on V2-PIN-8 after an arbitrary finite sequence of deposits, checkpoints, private transfers and withdrawals can spend any unspent note it owns, in either a native SOL or a legacy SPL pool, and produce a proof for that payment which passes the translated V2-PIN-8 Circle STARK verifier, the verifier adapter and the on-chain Pool program in a single Solana transaction. In [complete9/Complete9.lean](complete9/Complete9.lean), I prove three composed per-payment theorems in Lean 4 against the V2-PIN-8 verifier translation (`AspisV2Pin8`, raw hash `a99cc563`, staged hash `e2a85355`), the V2-PIN-8 prover translation (`AspisV2ProverPin8`, raw hash `4c82b27d`), the V2-PIN-8 client translation (`AspisV2ClientPin8`, raw hash `d9787e0d`), the Pool translation (`AspisV2Pool`, hash `25c09b9f`, master format version 5 with stored vault-authority bump at byte 50) and the split-key tree translation (`AspisTree16`, hash `69a40d87`). In all three headlines, the payment statement, the R16 witness-builder arguments, the 139-link AIR trace, the verifier statement and the canonical public slices are defined explicitly as functions of the wallet choice `ch : HonestPaymentChoice9`, and every bridge obligation connecting the reachable Pool state to the prover and verifier inputs is derived from `ch`, `Reachable9` and `HistoryNoCollision9`. Every theorem uses only standard Lean axioms and a subset of the 86-name Aeneas external baseline in [auditfix/axioms-pin6.tsv](auditfix/axioms-pin6.tsv), with bounded allocation success passed as explicit named premises (`HonestDeviceAllocations9`, `HonestDeviceAllocationsNK`, `HonestDeviceAllocations10NK` and `VerifierAllocations`) rather than declared as an axiom.

## Before and after

Before this revision, at commit `2c3cbf4dbaf`, the three headlines in [complete9/Complete9.lean](complete9/Complete9.lean) took the payment statement (`pay`), prover input pair (`u`), AIR trace (`valid`), verifier statement (`pub_v`), canonical public slices (`o`), wallet builder arguments (`args`) and builder preconditions (`honest`), together with the bridge hypotheses (`htrans`, `hpub_ex`, `hcols`, `inputs`, `hvalid_v`, `hstmt_v`), as free parameters separate from the wallet choice `ch`. Each headline therefore stated a conjunction of validity for `ch` alongside prover acceptance or settlement for an unconstrained payment. In addition, `TopReverseNK9.lean` opened the full `AspisV2.aspis_r1_cost_probe` namespace rather than restricting itself to unchanged shared type names, which required an explicit pin audit against V2-PIN-8.

In this revision, I add [complete9/EmptyRootsNK9.lean](complete9/EmptyRootsNK9.lean) and [complete9/ChoiceBridgeNK9.lean](complete9/ChoiceBridgeNK9.lean) to construct every payment, witness, trace and verifier object directly from `ch` and to prove every bridge obligation from `ch`, `Reachable9` and `HistoryNoCollision9`. Removing those free parameters also exposed two concrete mismatches between the symbolic state machine and the translated R16 client builder, which I fixed before re-verifying all dependent modules. First, `Types9.d1NK9` previously read Poseidon2 lanes `0..9` (`blockOut9`), whereas the Rust helper `extract_packed_salt_24` reads packed lanes `[10, 11, 12, 13, 0, 1, 2, 3, 4, 5]`; updating `d1NK9` made the symbolic salt squeeze match `V2.ClientProof.Construction.squeeze` identically. Second, `HonestPaymentChoice9` previously required a positive output value only on withdrawals (`hWdPos`), whereas `build_transfer_trace_24` and `ClientAmounts.Amounts` reject zero output values on private transfers as well; strengthening that field to `hOutPos : 0 < outVal.val` aligned the wallet choice with the translated Rust builder.

| Headline theorem | Before (`2c3cbf4dbaf`) | After (this revision) |
| --- | --- | --- |
| `reachable_step_completeness_pin8` | Took 12 free payment, trace, verifier and bridge parameters (`pay`, `hfp`, `valid`, `u`, `htrans`, `hpub_ex`, `hcols`, `pub_v`, `o`, `inputs`, `hvalid_v`, `hstmt_v`) unrelated to `ch` | Defines `pay := ch.toPublicPayment`, `valid := ch.toValidTraceNK hReach hNoColl`, `u := ch.toInputPairNK hReach hNoColl`, `pub_v := ch.toVerifierStatement`, `o := some ch.toVerifierSlices`; derives all bridge clauses; concludes `pub_v.payment = ch.toPaymentPublic24` and per-payment failure probability `< 42078 / 10^13 < 4208 / 10^12`; keeps only allocations, `HistoryNoCollision9` and the five standard Aeneas library rows (`drop`, `chunks`, `slices`, `widen`, `factor`) |
| `reachable_honest_payment_accepts_and_settles_pin8` | Took 10 free payment, trace and bridge parameters (`pay`, `hfp`, `valid`, `u`, `htrans`, `hpub_ex`, `hcols`, `inputs`, `hvalid_v`, `hstmt_v`) separate from `ch` | Instantiates all prover, trace and statement inputs from `ch`; proves `ctxV.stmt.payment = ch.toPaymentPublic24`, prover publication, inner verifier acceptance, adapter return data, Pool `"ASQ2"` settlement and post-state reachability for `ch`'s own payment; keeps only allocations, `HistoryNoCollision9`, `drop`..`factor`, SHA-256 agreement, single-run non-failure/non-seed-rejection/non-collision for `ch`'s trace and the Solana syscall and buffer-staging contexts (`ctxV`, `hStmtCtx`, `hSlicesCtx`, `hProofBuf`, `ctxP`, `ctxE`) |
| `reachable_wallet_realOut_step_bound_pin8` | Took 3 free parameters (`pay`, `args`, `honest`) unrelated to `ch` | Instantiates `pay := ch.toPublicPayment`, `args := ch.toArgsNK hReach` and `honest := ch.choice_inputs8NK hReach hNoColl`; bounds per-payment non-publication of `realOut` for `ch`'s own payment strictly below `42078 / 10^13 < 4208 / 10^12` |

## Composing the wallet choice with the prover and verifier

To prove that every cryptographic value computed in the Pool state machine agrees bit-for-bit with the R16 witness builder, [complete9/EmptyRootsNK9.lean](complete9/EmptyRootsNK9.lean) proves the exact correspondence between the state-machine Poseidon2 primitives in [complete9/Types9.lean](complete9/Types9.lean) and the translated builder primitives (`permute24`, `note`, `nf`, `squeeze`, `ownerInitNK`, `leaf`, `pairModel`, `pathEmpty`). In particular, `emptyNode9_eq_emptyAt` verifies all 20 levels of the precomputed empty subtree roots via two-round symbolic checkpoints without importing `AspisV2Pool`, and every lemma in `EmptyRootsNK9` depends only on the three standard Lean axioms `[Classical.choice, Quot.sound, propext]`.

Building on those equalities, [complete9/ChoiceBridgeNK9.lean](complete9/ChoiceBridgeNK9.lean) defines the concrete composition maps on any `ch : HonestPaymentChoice9` from a reachable state `S` (`hReach : Reachable9`) under `HistoryNoCollision9`. The function `ch.toPublicPayment` constructs the `Payment.Public` record and proves `Payment.validPublic`, handling both the ordinary carry case (`carryBit9 < 20`) and the boundary carry at `appendIndex = 2^20 - 1` (`carryBit9 = 20`). The function `ch.toArgsNK hReach` constructs the R16 `WitnessBuilder.ArgsNK` record and proves `Builder.ValidInputNK` and `correctTree_toPublicPayment` by induction over the 20-level `IncrementalMerkleTree24.append_one_loop`, establishing `Inputs8NK` in `choice_inputs8NK`. Applying `V2.ClientProof.NK.builtNK` to `ch.toArgsNK hReach` yields `ch.toInputPairNK hReach hNoColl` and `ch.toValidTraceNK hReach hNoColl`, and `choice_built_clauses_nk` proves `TransitionOK`, the 2,037-byte `encode_public_bytes` equality and all 27 AIR column equalities. On the verifier side, `ch.toVerifierStatement` and `ch.toVerifierSlices` construct the `PairForestTerminalStatement24` and `CanonicalPublicSlices` directly from `ch.toPublicPayment`, proving `toVerifierStatement_payment_eq` (`ch.toVerifierStatement.payment = ch.toPaymentPublic24`) and all three caller clauses (`InputBytesMatch`, `StatementValid`, `StatementMatch`) in `choice_commonCaller_nk`.

The state-machine invariants in [complete9/Invariants9.lean](complete9/Invariants9.lean), the spend-relation and `PaymentPublic24.validate` proofs in [complete9/ChoiceToAir9.lean](complete9/ChoiceToAir9.lean), the reverse verifier-completeness chain in [complete9/RevSemanticNK9.lean](complete9/RevSemanticNK9.lean) through [complete9/HonestProverVerifyNK9.lean](complete9/HonestProverVerifyNK9.lean) and the adapter and Pool settlement proofs in [complete9/VerifierAcceptNK9.lean](complete9/VerifierAcceptNK9.lean) and [complete9/PoolSettleNK9.lean](complete9/PoolSettleNK9.lean) then compose directly on `ch`'s own objects with no unlinked parameters.

## Per-payment quantitative completeness bound

In [complete9/StepBoundNK9.lean](complete9/StepBoundNK9.lean) and [complete9/RetryComplete9.lean](complete9/RetryComplete9.lean), I prove the per-payment completeness bound directly on the translated V2-PIN-8 prover, verifier and client for `ch.toPublicPayment`. Every numerical figure in this section is a proved inequality in Lean 4 over the single-payment finite oracle table `singleStepTable ch.toPublicPayment (ch.toValidTraceNK hReach hNoColl)` and a uniform 32-byte master seed. From `GuardSZ.failure12NK` and `guard_8_retry_bounds_9`, the ideal 8-attempt non-publication probability for one payment is at most `(897443 / 10^7)^8 + 8 / 2^70`. Applying `Compare7NK.comparisonNK` together with `ArithDecisionBridgeNK.decision15_arithmetic_exact_nk`, which discharges the arithmetic mismatch term to zero, bounds the translated V2-PIN-8 driver's single-payment non-publication probability by `(897443 / 10^7)^8 + 8 / 2^70 + 620901 / 10^45 + 1 / 2^211`. Instantiating `Client7NK.client7_nk` directly on `ch.toPublicPayment`, `ch.toArgsNK hReach` and `ch.choice_inputs8NK hReach hNoColl` yields the same ceiling on the real translated wallet execution `realOut` in `reachable_wallet_realOut_step_bound_pin8`. Bounding seed rejection by `620901 / 10^45` from `Compare7NK.balancedNK` and `Adaptive.unmarked`, and bounding disclosed-path collisions by `1 / 2^179` from `ReorderNK.reorderDistanceNK` and `fillNK_birthday`, then summing those three bounds through `honest_prover_driver_verified_oracle_nk`, gives a per-payment prover-to-verifier failure probability strictly below `42078 / 10^13` (about `4.2078 x 10^-9`, also strictly below `4208 / 10^12`) in `reachable_step_completeness_pin8`.

## V2-PIN-8 verifier pin audit

V2-PIN-8 updates the verifier transcript domain tag to `v2-f5h-a2t-gaff-b21-q21-nk1` alongside the `COPY_LINKS_24_COUNT = 139` copy-link table and profile/release bindings recorded in [V2-PIN-8.md](V2-PIN-8.md) and `SELECTION-PIN8.tsv`. In the staged `complete9` environment, the verifier crate hash matches `SELECTION-PIN8.tsv` exactly: `AspisV2Pin8/Funs.lean` has staged SHA-256 `e2a853554f019664416c6d4331858ab00ec98ddb2d8da8d6f0437be239592882` (derived from raw V2-PIN-8 verifier translation `a99cc563`, distinct from PIN-7 `34321ed9`), `AspisV2ProverPin8/Funs.lean` has staged SHA-256 `a02d0efcd3b8931be023374e7620c3524240d1cd5f39574dabf6a5f2b94633c8` (raw `4c82b27d`), `AspisV2ClientPin8/Funs.lean` has staged SHA-256 `ba0dad1c141cbea64acfd88c2966e854db6778e30aca10cde94ef5bba2ba319f` (raw `d9787e0d`), `AspisTree16/Funs.lean` has SHA-256 `69a40d876f03fbc38af008f15b90d722d70293e6dd534f3c30d8b45771e24ce0`, and `AspisV2Pool/Funs.lean` has SHA-256 `25c09b9f14654ad6422a063f819a745f17bdbb1bcbfe38569c3e22592219f8f4`.

I tightened [complete9/TopReverseNK9.lean](complete9/TopReverseNK9.lean) so that it opens only unchanged shared type names (`SolanaDigest`, `Decic`, `CanonicalPublicSlices`, `PairForestTerminalStatement24`) from `AspisV2`, and I audited the compiled Lean 4 environment of both headline theorems by diffing PIN-7 `AspisV2/Funs.lean` (`34321ed9`) against staged V2-PIN-8 `AspisV2Pin8/Funs.lean` (`e2a85355`) and traversing every transitive constant in each theorem's type and proof term.

| Audit quantity | Measured value |
| --- | --- |
| Directly changed definitions (`AspisV2` PIN-7 `34321ed9` vs `AspisV2Pin8` `e2a85355`) | 107 |
| Transitively affected definitions (call-graph closure over `AspisV2Pin8/Funs.lean`) | 140 |
| `AspisV2Pin8.*` transitive constants in `reachable_step_completeness_pin8` | 7,086 |
| `AspisV2Pin8.*` transitive constants in `reachable_honest_payment_accepts_and_settles_pin8` | 7,510 |
| Changed or transitively affected PIN-7 `AspisV2.*` constants in `reachable_step_completeness_pin8` | 0 direct, 0 transitive |
| Changed or transitively affected PIN-7 `AspisV2.*` constants in `reachable_honest_payment_accepts_and_settles_pin8` | 0 direct, 0 transitive |

Every changed verifier function, including `DOMAIN_TAG`, `verify_unobserved_with_slices`, `from_proof_with_slices`, `read_state_f5_with_slices`, `final_sumcheck_checks_f5`, `terminal_f5w24`, `COPY_LINKS_24_COUNT`, `PROFILE_BINDING`, `RELEASE_BINDING` and `process_w24`, resolves exclusively to `AspisV2Pin8` (`a99cc563` / `e2a85355`). The remaining `AspisV2.*` references in the environment (270 in `reachable_step_completeness_pin8` and 473 in `reachable_honest_payment_accepts_and_settles_pin8`) are byte-identical shared type declarations (`Types.lean`) and unchanged base-layer helpers reused without modification across both pins.

## Named syscall context fields

Because safety-only read rows cannot imply `.ok (.Ok ())` without runtime syscall totality, the on-chain settlement theorem keeps every Solana syscall, account-liveness and buffer-staging obligation explicit as named fields of `AdapterCallContext9` ([complete9/VerifierAcceptNK9.lean](complete9/VerifierAcceptNK9.lean)), `PoolSettlementContext9` and `PoolEntrypointContext9` ([complete9/PoolSettleNK9.lean](complete9/PoolSettleNK9.lean)), plus the three buffer-staging equalities (`hStmtCtx`, `hSlicesCtx`, `hProofBuf`) that identify the statement, public slices and proof bytes staged in the on-chain proof-buffer account with `ch.toVerifierStatement`, `ch.toVerifierSlices` and the prover output vector.

| Context structure | Field group | Named syscall or runtime obligation |
| --- | --- | --- |
| `AdapterCallContext9` | `hAccLen`, `hAcc0`..`hAcc6`, `hDataLen`, `hDecode` | Seven forwarded accounts and 429-byte `PairForestTerminalRequest24` decode matching `ch` |
| `AdapterCallContext9` | `hProfileEq`, `hReleaseEq`, `hPoolProgId`, `hPoolEq`, `hPoolKey` | Pinned V2-PIN-8 profile and release bindings, `pool_program_id` lookup and `Pubkey::new_from_array` |
| `AdapterCallContext9` | `hBuf`, `hVerCkpt`, `hMasterRo`, `hCkptRo`, `hLaneRo`, `hDistinct` | Account ownership, readonly and pairwise distinctness checks on the seven adapter accounts |
| `AdapterCallContext9` | `hClock`, `hClockSlot`, `hAuthMasterReg`, `hCheckCkpt` | `Clock::get` returning `currentSlot`, master v5 and verifier-registry authentication, and checkpoint authentication |
| `AdapterCallContext9` | `hBorrowBuf`, `hBorrowLane`, `hDerefBuf`, `hDerefLane`, `hBuildStmt` | `AccountInfo::try_borrow_data` and `Ref::deref` on proof buffer and output lane, and `build_stmt_boxed_w24` |
| `AdapterCallContext9` | `hPaySlice`, `hPayArr`, `hLiveTree`, `hTreeStateConst`, `hAfterstate`, `hProofBytesConst`, `hProofSlice`, `hEncodeResp` | Canonical slice extraction of payment, live-tree, afterstate and proof bytes, and 888-byte `encode_result_w24` |
| `PoolSettlementContext9` | `hIxLen`, `hClockSlot`, `hReqSlice`, `hHintSlice`, `hHint0`..`hHint3`, `hDecodeReq`, `hPayEq`..`hCkptSeqEq` | 433-byte `"ASQ2"` payload (429-byte request plus 4 bump hints) matching `ctxV.req` and `ch.toPoolPaymentPublic24` |
| `PoolSettlementContext9` | `hDecodeInputs`, `hMasterBump`, `hLaneIdx`, `hFeeHints`, `hIsNative`, `hAssetMode`, `hPlanLayout`, `hAcc0`..`hAcc11` | Master v5 (stored byte-50 bump) and output-lane decode, fee and bump validation, SOL or SPL mode check and spend-account layout |
| `PoolSettlementContext9` | `hPayerSys`, `hDeliveryGetter`, `hDeliveryCheck`, `hCustodyPlan`, `hNfGetter`, `hNfEncode`, `hMarkerPrep` | Payer and system-program check, delivery carrier check, custody transfer plan, nullifier encoding and nullifier-marker PDA creation (`prepare_marker_account_24`) |
| `PoolSettlementContext9` | `hRegSlice`, `hVerifierAcct`, `hAm0`..`hAm6`, `hReqToVec`, `hCl0`..`hCl7`, `hCpiReturn`, `hRetProgEq` | Verifier and proof-account validation, CPI `AccountMeta` construction, `AccountInfo::clone` and `invoke_for_return_data_v1` returning `ctxV.responseVec` |
| `PoolSettlementContext9` | `hDecodeRes`, `hEncodePay`, `hDomain`, `hAdapterBinding`, `hBindEq`, `hNextPairIdx`, `hOptEq`, `hMasterBytes`, `hEncodeLane` | Return-data decode, `binding_24` digest agreement, `next_pair_index` check and 928-byte updated lane-state encoding |
| `PoolSettlementContext9` | `hSettleCustody`, `hWriteState`, `hSetRetData` | SOL or legacy SPL custody CPI (`settle_custody_w24`), lane and nullifier state writes (`write_terminal_state_w24`) and `set_return_data` |
| `PoolEntrypointContext9` | `hClearRet`, `hStackHeight`, `hTxLevelConst` | Clearing prior return data and `runtime_stack_height_v1` equal to `TRANSACTION_LEVEL_STACK_HEIGHT` |
| `PoolEntrypointContext9` | `hMagicSlice`, `hMagicNeInit`, `hMagicNeDep`, `hMagicNeCkpt`, `hMagicEqTerm`, `hClockGet`, `hRentGet` | Four-byte `"ASQ2"` magic dispatch and `Clock::get` / `Rent::get` sysvar reads |

## What remains open

Instantiating the Solana syscall-liveness and on-chain buffer-staging context fields (`AdapterCallContext9`, `hStmtCtx`, `hSlicesCtx`, `hProofBuf`, `PoolSettlementContext9` and `PoolEntrypointContext9`) against a concrete executable Solana runtime model remains open.

## Provenance, measurements and axioms

All proofs were developed on branch `v2-128-complete9` from commit `2c3cbf4dbaf` and compiled on `BUILD_HOST` in isolated single-module `systemd-run --user --scope` containers (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `lean -j1 -M7000 -DElab.async=false`) into a fresh object directory with strict pin separation on `LEAN_PATH`. Full per-module timings, peak RSS, swap counts and SHA-256 digests for all 33 `complete9` modules and all 199 supporting V2-PIN-8, `AspisTree16`, `AspisV2Pool`, `nkmodel`, `nkrefine` and `nkwallet` modules are recorded in [complete9/runs.tsv](complete9/runs.tsv), all 80 `#print axioms` results are recorded in [complete9/axioms.tsv](complete9/axioms.tsv), and [complete9/check.py](complete9/check.py) checks both against [complete9/manifest.sha256](complete9/manifest.sha256) and [auditfix/axioms-pin6.tsv](auditfix/axioms-pin6.tsv).

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) |
| --- | --- | --- | --- | --- | --- |
| `complete9/Types9` | 0 | 3.54 | 4,286,980 | 0 | `280359e369a7` |
| `complete9/Invariants9` | 0 | 10.38 | 4,414,832 | 0 | `f78cbd52394f` |
| `complete9/ChoiceToAir9` | 0 | 3.22 | 4,260,048 | 0 | `41a295b75f04` |
| `complete9/RetryComplete9` | 0 | 2.94 | 3,776,652 | 0 | `033cefd0bd09` |
| `complete9/VerifierAcceptNK9` | 0 | 2.72 | 4,244,752 | 0 | `80bd8c727b52` |
| `complete9/PoolSettleNK9` | 0 | 4.82 | 4,339,724 | 0 | `1812a51123df` |
| `complete9/EmptyRootsNK9` | 0 | 49.88 | 5,304,600 | 0 | `ea0e01bd38ac` |
| `complete9/ChoiceBridgeNK9` | 0 | 6.39 | 5,851,908 | 0 | `b85b1a9a76ad` |
| `complete9/RevSemanticNK9` | 0 | 20.34 | 6,039,816 | 0 | `56419559cceb` |
| `complete9/RevPrepNK9` | 0 | 6.62 | 5,168,140 | 0 | `c58b98a9386e` |
| `complete9/RevFinalNK9` | 0 | 6.14 | 5,107,892 | 0 | `48701372e4d7` |
| `complete9/TopReverseNK9` | 0 | 2.42 | 5,021,564 | 0 | `bb5f30487ab7` |
| `complete9/OracleRevNK9` | 0 | 4.40 | 5,160,032 | 0 | `81a9b423c789` |
| `complete9/HonestTraceNK9` | 0 | 27.58 | 5,908,488 | 0 | `f8a4d75378d2` |
| `complete9/HonestRecordedNK9` | 0 | 16.95 | 5,654,300 | 0 | `2ec870eb91b9` |
| `complete9/HonestParse1NK9` | 0 | 28.80 | 5,840,700 | 0 | `8822ba4caac5` |
| `complete9/HonestParse2NK9` | 0 | 4.32 | 5,541,664 | 0 | `cef1b29b104b` |
| `complete9/HonestStopsNK9` | 0 | 7.91 | 5,523,980 | 0 | `1671af031bf1` |
| `complete9/HonestLeavesNK9` | 0 | 2.12 | 5,464,704 | 0 | `6fc754851302` |
| `complete9/HonestRootsNK9` | 0 | 3.13 | 5,487,060 | 0 | `30db8ab079af` |
| `complete9/HonestMerkleGenNK9` | 0 | 5.55 | 5,511,332 | 0 | `600e6342f59f` |
| `complete9/HonestMerkleNK9` | 0 | 2.86 | 5,502,180 | 0 | `c6a248405fba` |
| `complete9/HonestCoinsNK9` | 0 | 7.52 | 5,665,272 | 0 | `511582d198f9` |
| `complete9/HonestBodiesNK9` | 0 | 2.49 | 5,478,244 | 0 | `c56b6d25e748` |
| `complete9/HonestAcceptANK9` | 0 | 17.99 | 5,786,976 | 0 | `7e810ff880f9` |
| `complete9/PhaseSemNK9` | 0 | 32.26 | 6,170,308 | 0 | `b30f63b7df6e` |
| `complete9/PhaseClaims0NK9` | 0 | 37.81 | 6,171,884 | 0 | `11847bae8e39` |
| `complete9/PhaseClaims1NK9` | 0 | 9.99 | 6,114,556 | 0 | `b64602e161cb` |
| `complete9/PhaseFinalNK9` | 0 | 46.75 | 6,023,256 | 0 | `ec21e0e970a4` |
| `complete9/HonestAcceptNK9` | 0 | 2.22 | 5,480,280 | 0 | `fd13ae779f86` |
| `complete9/HonestProverVerifyNK9` | 0 | 2.60 | 5,709,728 | 0 | `8c8b4162f889` |
| `complete9/StepBoundNK9` | 0 | 10.06 | 6,630,792 | 0 | `2410d1a2d03b` |
| `complete9/Complete9` | 0 | 2.26 | 5,824,732 | 0 | `33eea6e74496` |

Measured totals across the 33 `complete9` modules are 394.98 s wall time, maximum peak RSS 6,630,792 KiB (6.32 GiB), 0 swaps and 0 `sorry`. The 199 supporting V2-PIN-8 crate, model, refinement and wallet rows in [complete9/runs.tsv](complete9/runs.tsv) total 2,122.33 s wall time with maximum peak RSS 6,946,784 KiB (6.62 GiB) and 0 swaps, and the environment audit script ran in 2.57 s with peak RSS 5,822,232 KiB (5.55 GiB) and exit 0, after which the scratch build workspace on `BUILD_HOST` was removed. Across all 80 audited theorems, `python3 docs/v2-128/complete9/check.py` verified 86/86 distinct axioms within the baseline in [auditfix/axioms-pin6.tsv](auditfix/axioms-pin6.tsv) (`0` outside baseline, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).

| Headline theorem | Axiom count | Axiom summary (all within 86-name baseline) |
| --- | --- | --- |
| `V2.Complete9.reachable_honest_payment_accepts_and_settles_pin8` | 83 | Standard Lean axioms plus translated `AspisV2Pin8`, `AspisV2ProverPin8` and `AspisV2Pool` externs (`BTreeSet`, `Vec`, `Box`, Solana SDK) |
| `V2.Complete9.reachable_step_completeness_pin8` | 19 | Standard Lean axioms plus prover `Vec`/`BTreeSet`/`Box`/`Array`/`Pair`/`Slice` externs (no `solana_hash` or `host_hashv` axioms) |
| `V2.Complete9.reachable_wallet_realOut_step_bound_pin8` | 22 | Same 19 prover externs plus `AspisV2Client.f5w24_prover.wallet_driver.Selected`, `aspis_prover.host_hashv` and `speed_kernels.sha256_fast.sha256` |
| `V2.Complete9.v2_pin8_sol_and_spl_realisable9` | 3 | `[Classical.choice, Quot.sound, propext]` |
