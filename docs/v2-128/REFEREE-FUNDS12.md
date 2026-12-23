# Independent referee report on Aspis V2 `FUNDS11FIX` and `FUNDS12` (`V2-PIN-5`)

Verdict: **REJECT** for closing the findings of [REFEREE-FUNDS11.md](REFEREE-FUNDS11.md) and merging `FUNDS12` with `FUNDS11FIX` on [V2-PIN-5](V2-PIN-5.md). Both packages verify cleanly in isolation with zero `sorry`, zero `native_decide`, and zero custom mathematical axioms (**measured**), and `FUNDS12`'s executed-CPI determinism (`CpiContext.lean`) and adaptive variable-payment wire reduction (`VariableRedirect.lean`) genuinely discharge `TwoSliceAgreement` and the fixed-payment `Extract10` restriction against the pre-repair `funds11` interface. Three blocking defects prevent acceptance at the merged revision `1a1bd3e123e`. First, both repaired non-vacuity theorems in [funds11/NonVacuity.lean](funds11/NonVacuity.lean) (`nonvacuity_theoremA5_V2_nondegenerate_native` and `nonvacuity_theoremB6_V2_step3_pin5`) are provably vacuous because their `hP2` and `hP2B3` premises universally quantify `Poseidon2OptionB3Bound` over all `events` and `offers` for the deterministic map `modelPoseidon24Ops`, from which pigeonhole yields `False` (**proved** directly in Lean with zero `sorry`). Second, `FUNDS12` does not compile against the merged `FUNDS11FIX` because [funds12/CpiContext.lean](funds12/CpiContext.lean) and [funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean) still invoke the pre-repair `OrderedNoteContext` and `chronoFailure` signatures (**measured**). Third, both non-vacuity theorems in [funds12/Step3Discharge.lean](funds12/Step3Discharge.lean) remain degenerate empty-execution witnesses with zero deposits, zero payouts, and zero double-spend rejection (**proved** by inspection).

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging.

Throughout this report quantities are labelled **proved** (established in Lean 4.36.0-rc2 or by direct source inspection), **measured** (observed from script execution, compilation, or Lean resource accounting on `BUILD_HOST`), or **estimated**.

## 1. Pin gate, lexical scan, and clean compilation

Before inspecting source files I ran `bash docs/v2-128/pin_check5.sh .` on branch `v2-128-referee-funds12` (`1a1bd3e123e`, merging `FUNDS11FIX` `c0064a34f01` and `FUNDS12` `121415bb142`). All 38 checks passed (**measured**), confirming base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, verifier ELF `72256713` (1,761,064 bytes), Pool ELF `48502802` (505,272 bytes), `AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, and `AspisV2Pool/Funs.lean` `5b6689ea`. Every SHA-256 value recorded in [funds11/runs.tsv](funds11/runs.tsv) and [funds12/runs.tsv](funds12/runs.tsv) matched the committed `.lean` files byte-for-byte, and a nested-comment-stripped lexical scan across all ten `.lean` files in `docs/v2-128/funds11/` and `docs/v2-128/funds12/` returned zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside `#print axioms` commands (**measured**).

On `BUILD_HOST` I created one fresh scratch workspace, verified exact `V2-PIN-5` `Funs.lean` hashes on every read-only upstream cache placed on `LEAN_PATH` (`323ccaad`, `6dd16b61`, `5b6689ea`), and compiled all targets sequentially with `lake env lean -j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` (**measured**). Because `compose5/Frozen.olean` and `compose5/Withdrawal.olean` were not pre-built in the read-only cache, I compiled the twelve `compose/*` prerequisites, the four core `funds11fix` modules, the contradiction probe `ProbeHP2`, the compatibility check of `funds12/CpiContext.lean` against `funds11fix`, and the four core `funds12` modules against pre-repair `funds11` (`03dd6490f97`) in a separate `lib-old/` object directory. The witness-only files `funds11/NonVacuity.lean` and `funds12/Step3Discharge.lean` were audited by full source inspection, hash match against `runs.tsv`, and axiom scan of the committed `axioms.txt` logs.

| Target | Object dir | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Axiom reports |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `compose/Batch` .. `compose/Inventory` (12 modules) | `lib/` | 0 | — | — | 0 | — |
| `funds11/RuntimeLinks` | `lib/` | 0 | 7.89 | 2,822,764 | 0 | 18 |
| `funds11/OrderedHistory` | `lib/` | 0 | 20.53 | 5,086,832 | 0 | 20 |
| `funds11/ComposedSoundness` | `lib/` | 0 | 2.44 | 4,876,436 | 0 | 7 |
| `funds11/Isolation` | `lib/` | 0 | 5.15 | 4,858,800 | 0 | 16 |
| `ProbeHP2` (`hP2` / `hP2B3` refutation) | `lib/` | 0 | 3.10 | 4,862,228 | 0 | 3 |
| `funds12/CpiContext` vs `funds11fix` | `lib/` | **1** | — | — | 0 | — |
| `funds12/CpiContext` vs `03dd6490f97` | `lib-old/` | 0 | 12.77 | 4,887,736 | 0 | 15 |
| `funds12/VariableRedirect` vs `03dd6490f97` | `lib-old/` | 0 | 6.16 | 4,943,984 | 0 | 10 |
| `funds12/ComposedSoundness` vs `03dd6490f97` | `lib-old/` | 0 | 1.73 | 4,843,112 | 0 | 4 |
| `funds12/Isolation` vs `03dd6490f97` | `lib-old/` | 0 | 5.76 | 4,842,356 | 0 | 21 |

The recompilation output matched the committed `axioms.txt` files line-for-line for all four compiled `funds11fix` modules (2,898 of 2,898 lines) and all four compiled `funds12` modules (2,668 of 2,668 lines) (**measured**). Every scratch directory on `BUILD_HOST` was deleted once compilation completed.

## 2. Status of each finding from `REFEREE-FUNDS11.md`

| Finding from `REFEREE-FUNDS11.md` | Status in `FUNDS11FIX` (`c0064a34f01`) | Assessment |
| --- | --- | --- |
| `nonvacuity_theoremB6_V2_step3_pin5` vacuous via universally quantified `hExec` | Old `hExec` removed and concrete post-state `t` fixed; `F`, `CF`, `A`, `crypto`, `rt`, and `ctx` constructed. **New vacuity introduced via `hP2B3`.** | **NOT REPAIRED** (still provably vacuous) |
| `nonvacuity_theoremA5_V2_concrete_native` degenerate (`es = []`, zero lamports, no double-spend witness) | Replaced by `nonvacuity_theoremA5_V2_nondegenerate_native` with `+1,000,000,000` deposit, `250,000,000` nonzero payout, `37,000,000` fee, `Spent p s3 (ident q)`, and replay rejection. **New vacuity introduced via `hP2`.** | **NOT REPAIRED** (still provably vacuous) |
| `PhysicalHistoryW24.poolRoot` assumed `spec.invariant s → spec.invariant t` | Replaced by `processAtPhysicalW24`; `processAtPhysicalW24_preserves_invariant` proves preservation for native SOL directly from `processAtW24` and for legacy SPL from `SPL-R1`..`SPL-R5` and `UnseededWritableFrameRow24`. | **PARTIALLY REPAIRED** (native closed; SPL link predicates remain existential/unlinked) |
| `OrderedLedgerBridge` assumed all five ledger-to-physical fields | Replaced by `AuthenticatedHistoryW24` and `orderedLedgerBridge_of_authenticated`, deriving `spendValid`, `nullifierInjective`, and `outgoingEq` (given `PoolSpendScaleMatch`). | **PARTIALLY REPAIRED** (`deposit` leaf, `checkpoint` root, and `spend` anchor provenance remain assumed in inductive constructors) |
| Four doc/script mismatches | Fixed in `FUNDS11.md`, `RuntimeLinks.lean`, and `funds11/check.sh`. | **REPAIRED** (two stale theorem names remain in `FUNDS11.md`; `funds12/check.sh` still broken) |

### 2.1 Vacuity of both repaired `FUNDS11FIX` non-vacuity theorems (**proved**)

In [funds11/NonVacuity.lean](funds11/NonVacuity.lean) lines 1109 to 1113 and 1514 to 1518, `nonvacuity_theoremA5_V2_nondegenerate_native` and `nonvacuity_theoremB6_V2_step3_pin5` eliminate the old universally quantified `hExec` contradiction, construct genuine nonempty experiments with a deposit, a nonzero payout (`250,000,000` lamports native SOL; `250,000` raw SPL plus `37,000` fee on Step 3), `Spent` occupancy, and universal replay rejection via `duplicate_nullifier_rejected_by_process_instruction` and `duplicate_nullifier_rejected_by_processAtW24`. (Both replay clauses are universally quantified over matching `(aReplay, ixReplay)` rather than exhibiting one concrete rejected input tuple.)

However, both theorems introduce a universally quantified Poseidon2 hypothesis over every `events` and `offers` function:

```lean
(hP2 : ∀ (E : Experiment Unit Unit Unit 1 1 Qpriv 1)
  (events : Sample Unit 1 Qpriv → List LedgerEvent24)
  (offers : Sample Unit 1 Qpriv → Nat → Option (Fin 1)),
  Poseidon2OptionB3Bound E.law modelPoseidon24Ops events
    (fun s => derivedExtW E s (offers s)) (2 ^ 96 - 4096) 4096)
```

and identically `hP2B3` over `F : Experiment R I V 1 1 Qpriv 2`, `events`, and `offers` with `allowance = 8192`. Because `modelPoseidon24Ops` is a fixed deterministic function independent of `E.law` and `Digest24 = Fin 10 → ZMod P24` is finite, pigeonhole applied to `g : Digest24 × Fin 2 → Digest24` gives two distinct `NotePreimage24` values `p1 ≠ p2` with `p1.commit modelPoseidon24Ops = p2.commit modelPoseidon24Ops`. Instantiating `offers := fun _ _ => none` (so `derivedExtW _ _ (fun _ => none) = fun _ => none`) and the constant two-deposit list `evs := [.deposit 0 p1.owner p1.value p1.assetId p1.salt, .deposit 0 p2.owner p2.value p2.assetId p2.salt]` yields `charge24 = 6 ≤ 4096 ≤ 8192` and `found24 = true` on every sample, hence `mass = 1` while `epsP2Coll24Real (2 ^ 96) < 1 / 2 ^ 112 < 1`.

I proved this contradiction directly in Lean (`ProbeHP2`: `poseidon2_forall_events_unsat`, `probe_hP2_A5_unsat`, and `probe_hP2B3_B6_unsat`; exit `0`, 3.10 s, 4,862,228 KiB peak RSS, 0 swaps, zero `sorryAx`). `poseidon2_forall_events_unsat` depends only on `[propext, Classical.choice, Quot.sound]`; the two wrappers add only the four Aeneas type declarations pulled in by `Experiment`. Both repaired `FUNDS11FIX` non-vacuity theorems are therefore provably vacuous as stated.

### 2.2 `PhysicalHistoryW24.poolRoot` and SPL link predicates

For native SOL vaults, `native_processAtW24_preserves_owner` ([funds11/RuntimeLinks.lean](funds11/RuntimeLinks.lean) lines 363 to 432) genuinely derives `(t vaultKey).copied_owner = p` directly from `processAtW24`, `write_initialize_accounts_24_unfold_and_preserve`, `write_deposit_accounts_24_unfold_and_preserve`, `write_terminal_state_w24_s1_s2_and_vaults`, and `TransferLamportsEffect24`, removing the assumed invariant step from `PhysicalRuntime.ofNativeRuntime`.

For legacy SPL vaults, `processAtPhysicalW24_preserves_invariant` (lines 715 to 802) genuinely uses all six rows `SPL-R1` through `SPL-R5` and `UnseededWritableFrameRow24` (confirmed transitively in `funds11/Isolation.lean`). Four residual link gaps remain inside the `Spl*Link24` definitions (lines 491 to 645):

1. `SplInitLink24` existentially quantifies `mid0, ix0, infos0, idx0` without tying `ix0`, `infos0`, or `idx0` to the `invoke_copy_v1` call inside `processor.process_instruction`.
2. `SplTerminalW24Link24` existentially quantifies `prep0` and `verInfos` without binding `verInfos` to the actual `invoke_for_return_data_v1` CPI call, and line 642 asserts `prep sv.vaultKey = pre sv.vaultKey` directly as a conjunct.
3. `SplDepositLink24` asserts `SplR2_TokenCpiOwnerWrite24` and `SplR3_TokenProgramPoolCpi24` over existentially quantified intermediate states `prep` and `settled` rather than tying them to the exact CPI sites inside `prepare_deposit_writable_page_24` and `settle_deposit_transfer_24`.
4. `SplR3_TokenProgramPoolCpi24.preservesShape` directly asserts `SplVaultShape24 ... sPre → SplVaultShape24 ... sPost`, which matches the adopted `SPL-R3` contract for legacy `Tokenkeg` while remaining an assumed boundary.

### 2.3 `AuthenticatedHistoryW24` and derived `OrderedLedgerBridge`

`FUNDS11FIX` genuinely discharges three of the five `OrderedLedgerBridge` fields from Pool and verifier proofs ([funds11/OrderedHistory.lean](funds11/OrderedHistory.lean) lines 1919 to 1953): `spendValid` is proved from `E.extracted`, `D1AirRelation`, and `V2Model.Bridge.readRows_valid` (`spendRelation_of_extracted`); `nullifierInjective` is proved from cross-crate decode agreement (`pool_verifier_request_payment_agree`) and `serial_eq_of_authorised_nullifier_eq`; and `outgoingEq` is proved from `plan_custody_transfers_w24_payout_eq` given `PoolSpendScaleMatch`.

However, the remaining physical-to-ledger links are still assumed inside the inductive constructors of `AuthenticatedHistoryW24` (lines 1437 to 1521):

- `.deposit` takes an arbitrary `(laneId, owner, val, assetId, salt)` with `amt = val.val * spec.unitScale` and appends its pair leaf to `lanes laneId`, without proving that the executed `AS2D` transaction wrote that leaf to that lane account.
- `.checkpoint` snapshots the abstract `lanes` function into `cks ++ [lanes]`, without proving that the executed `AS2C` transaction wrote `forestGlobalRoot ... lanes` into the checkpoint account.
- `.spend` assumes `q.master = masterKey`, `PoolSpendScaleMatch spec q`, `∃ ck ∈ cks, anchorRoot = forestGlobalRoot ... ck`, and appends `terminalPairLeaf24` to an arbitrary `laneId`, without proving from `ASQ2` Pool execution that the validated anchor root came from a previously committed `AS2C` checkpoint account or that the Pool wrote `terminalPairLeaf24` to `laneId`.

### 2.4 Documentation and script mismatches

All four mismatches listed in [REFEREE-FUNDS11.md](REFEREE-FUNDS11.md) Section 7 are repaired in `FUNDS11FIX`: `FUNDS11.md` Section 2.2 now quotes `ProposedAsq2VerifierCpiParam24` / `ProposedAsq2VerifierCpiRow24` verbatim with no `888`-byte conjunct; `UnseededWritableFrameRow24` is dated `4/10/12 Nov 2026` (`SOUND-LEDGER.md:2706`, verified against `origin/main`); `FUNDS11.md` Section 7 accurately states the replacement of the two root stdlib boxed-slice names by their `AspisV2Pool.` counterparts plus `core.str.converts.from_utf8`; and `funds11/check.sh` lines 57 to 59 pass the exact three-argument `stage_funds10.py` and one-argument `interfaces.py` invocations and add `COMPOSE4_LIB` and `COMPOSE5_LIB` fallback blocks. Minor residue: `FUNDS11.md` lines 123, 194, and 212 still mention the superseded names `nonvacuity_theoremA5_V2_concrete_native` and `inhabited_spl_processAtW24_and_physicalHistory`.

## 3. Audit of `FUNDS12` (`121415bb142`)

### 3.1 Merge incompatibility with `FUNDS11FIX` (**measured**)

`FUNDS12` was authored against pre-repair `funds11` (`03dd6490f97`) and was not rebased onto `FUNDS11FIX` (`c0064a34f01`). Compiling [funds12/CpiContext.lean](funds12/CpiContext.lean) against the merged `funds11fix` fails immediately (**measured**, exit `1`):

```text
src/funds12/CpiContext.lean:566:37: error: Application type mismatch: The argument
  ops
has type
  HashOps24
but is expected to have type
  PK
in the application
  OrderedNoteContext E spec ops
```

The same stale parameter list `(E spec ops events extW external allowance)` appears in [funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean) lines 70, 96, 165, and 187. In addition, [funds12/check.sh](funds12/check.sh) lines 40 to 41 still contain the broken two-argument fallback invocations of `compose/stage_funds10.py` and `compose/interfaces.py` flagged in `REFEREE-FUNDS11.md`, and `funds12/check.sh` has no fallback branch for `COMPOSE5_LIB` (imported by `Step3Discharge.lean`).

### 3.2 Executed-CPI determinism and `TwoSliceAgreement` (`funds12/CpiContext.lean`)

Compiled against `03dd6490f97`, [funds12/CpiContext.lean](funds12/CpiContext.lean) is sound and genuinely removes `TwoSliceAgreement` and `OtherCalls`. From `AspisV2/Funs.lean` (`323ccaad`), `auth_master_domain_eq_payment` proves that every accepting call to `auth_master_and_registry_w24` binds `masterHash` to `PaymentPublic24.deployment_domain req.payment`; `verifiedAt_unique` and `invokedOn_unique` prove that fixing `(accounts, q.data)` uniquely determines all 12 fields of `Call`, including both unhashed slices `live_tree_bytes` (848 bytes) and `proof` (65,372 bytes). `acceptedW24_iff_exists_on` exposes the concrete executed CPI pair `(verifier.key, accounts)` already inside `V2.Funds10.AcceptedW24` without introducing `ProposedAsq2VerifierCpiRow24`.

`PhysicalRuntimeOn.ofPhysicalRuntime` proves that replacing `PhysicalRuntime` with `PhysicalRuntimeOn` strictly weakens the replay premise. `VisibleRuntimeOn` narrows `replayOn` further by requiring `c.logged (E.out s).1` (every SHA-256 query made by the executed verifier CPI must appear in the visible trace, not merely in the full trace `E.trace s`), which `VisibleRuntimeOn.toPhysicalRuntimeOn` transports back to `E.trace s` using `C.asks` and `byteRun_consistent`. In [funds12/Step3Discharge.lean](funds12/Step3Discharge.lean), `jointWithdrawal_no_twoSlice` proves `AcceptedW24On`, both replay predicates, `authorisedOn`, and `F.authorised a (withdrawal k) 0` on the Step 3 capture without `TwoSliceAgreement`, `OtherCalls`, or `Agreement`.

### 3.3 Adaptive variable-payment redirect reduction (`funds12/VariableRedirect.lean`)

Compiled against `03dd6490f97`, [funds12/VariableRedirect.lean](funds12/VariableRedirect.lean) genuinely replaces the fixed-payment `Extract10` restriction (`SerialReduction`, `Reduction`, `GamesFor`) with `wireAlgorithm E.build`, which accepts adaptive `E.build` choosing payment kind, amount, fee, recipient, anchor root, change commitment, envelope, and proof as functions of `publish E.schedule x` and the visible SHA-256 transcript. `recorded_tr_ask_to_tr_pure_final` transports verifier acceptance from `res.tr_ask` to `res.tr_pure_final` outside `TxDigestHit` and `Live.missing`, `sim_viewOfferRedirect_hits` extracts a D1 opening via `Pin3.B3.recoverBatch` and splits into `V2.Redirect2.guessed` versus `V2.Redirect2.clash`, and `variable_redirectOn_core` transports through `C : E.Coupling` and `V2.MultiRho3.runningPrivacy`.

One modelling caveat requires explicit documentation: `wireOffer` ([funds12/VariableRedirect.lean](funds12/VariableRedirect.lean) lines 892 to 899) uses `Classical.choose` to pick accepting `(claims, order, stops)` satisfying `Pin3.B3.accepts T z ...`, whereas `wireBatchSteps` charges only `(Pin3.runBatch z offers).cost.total`. The `wireAccounted` premise therefore assumes the `wireOffer` witness-resolution step is accounted inside `U` (or replaced by a constructive parser) within `meter`.

### 3.4 Degeneracy of `FUNDS12` non-vacuity theorems (`funds12/Step3Discharge.lean`)

Both non-vacuity theorems in [funds12/Step3Discharge.lean](funds12/Step3Discharge.lean) are degenerate:

- `nonvacuity_v2_theoremA5_pin5_funds12` (lines 376 to 425) uses `execution := fun _ => ⟨s0, s0, []⟩` with `0` lamports, `events := fun _ => []`, `extW := fun _ _ => none`, `external = allowance = 0`, no deposit, no payout, and no double-spend rejection.
- `nonvacuity_v2_theoremB6_pin5_adaptive_variable` (lines 436 to 504) demonstrates via `adaptivePay_nonconstant` that `E.build` varies `transfer`, `amount`, `fee`, and `recipient` non-constantly, but its `hExecEmpty` premise fixes `E.run s = ⟨s0, s0, []⟩` with `0` lamports, empty events, `events := fun _ => []`, `extW := fun _ _ => none`, vacuous `acceptedOn` and `replayVisible`, and no double-spend rejection. Unlike `FUNDS11FIX`, `hExecEmpty` is not contradictory, because it fixes one single state `s0`. It also assumes `E`, `C`, `meter`, `U`, `paid`, `pre`, `cr`, `preL`, and `crL` rather than constructing them.

## 4. Axiom audit (`#print axioms`)

Every headline theorem across both packages was audited in Lean 4.36.0-rc2 (**measured**):

- `V2.Funds11.v2_theoremA5_pin5`, `V2.Funds11.v2_theoremB6_pin5`, `V2.Funds11.v2_theoremB6_pin5_of_opening`, `V2.Funds12.v2_theoremA5_pin5`, `V2.Funds12.v2_theoremA5_pin5_of_physical`, `V2.Funds12.v2_theoremB6_pin5`, `V2.Funds12.v2_theoremB6_pin5_level`, `V2.Funds12.variable_redirectOn_core`, `V2.Funds12.variable_redirectOn_le`, and `V2.Funds12.variable_redirectOn_level_le` share the exact same 84-axiom footprint: Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) plus 81 Aeneas-generated Solana SDK / Rust stdlib external declarations from the pinned `V2-PIN-5` translations (`AspisV2` `323ccaad` and `AspisV2Pool` `5b6689ea`).
- Relative to `V2.Funds11.physical_custody_w24` (83 axioms: 3 standard plus 80 externals), all headline theorems replace `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` and `alloc.vec.Vec.into_boxed_slice` with their `AspisV2Pool.`-scoped counterparts and add `core.str.converts.from_utf8`.
- Zero occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `native_decide`, custom mathematical axioms, or `ProposedAsq2VerifierCpiRow24` appear anywhere in the axiom footprints or isolation audits.
- `Funds12RefProbe.poseidon2_forall_events_unsat` depends solely on `[propext, Classical.choice, Quot.sound]`.

Notice that the 81 Aeneas externals are not Lean's three standard axioms; they remain part of the pinned Aeneas extraction boundary (`V2-PIN-5`).

## 5. Required fixes before acceptance

Moving from **REJECT** to acceptance requires:

1. **Restricting `hP2` and `hP2B3` in `funds11/NonVacuity.lean`** to the single constructed `(E, events, offers)` / `(F, events, offers)` (or proving `wins24 = false` directly for the specific honest non-colliding trace), eliminating the provable `False` derivation from universal quantification over `events` and `offers`.
2. **Rebasing `FUNDS12` onto `FUNDS11FIX`** so `funds12/CpiContext.lean` and `funds12/ComposedSoundness.lean` use the repaired `OrderedNoteContext E spec masterKey events offers external allowance` and `chronoFailure` signatures and `FUNDS12` compiles cleanly against the merged `funds11/`.
3. **Fixing `funds12/check.sh`** to pass three arguments to `compose/stage_funds10.py`, one argument to `compose/interfaces.py`, and adding `COMPOSE5_LIB` fallback staging, and updating the two remaining stale theorem names in `FUNDS11.md` lines 123, 194, and 212.
4. **Replacing the empty witnesses in `funds12/Step3Discharge.lean`** with non-degenerate witnesses containing a deposit, a nonzero payout, and a rejected duplicate-nullifier replay (ideally exhibiting one concrete rejected `(aReplay, ixReplay)` tuple in addition to the universal rejection theorem).
5. **Tightening the remaining structural links (or documenting them as open obligations rather than closed):** binding `verInfos` / `ix0, infos0, idx0` in `SplTerminalW24Link24` and `SplInitLink24` to the actual `process_instruction` CPI calls; dropping the redundant `prep sv.vaultKey = pre sv.vaultKey` conjunct in `SplTerminalW24Link24`; tying `AuthenticatedHistoryW24`'s `.deposit`, `.checkpoint`, and `.spend` constructors to the actual Pool account writes and committed `AS2C` checkpoints; and documenting the `Classical.choose` cost inside `wireOffer` (`wireAccounted`).

Outside `FUNDS11FIX` and `FUNDS12`, the overall `V2-PIN-5` objective still requires discharging `E.Coupling` from `AspisV2Prover/Funs.lean` (`6dd16b61`), discharging `JointExternalAgreement24`, establishing binary equivalence between the compiled SBF ELFs (`72256713`, `48502802`) and their Aeneas translations (`323ccaad`, `5b6689ea`), proving a worst-case analytical CU bound alongside the measured LiteSVM figures, and deciding whether to adopt a lower-level `invoke_for_return_data_v1` attribution row at the syscall boundary.

## Where this comes from

Audited on branch `v2-128-referee-funds12` at commit `1a1bd3e123e` (merging `FUNDS11FIX` `c0064a34f01` and `FUNDS12` `121415bb142`, with `FUNDS12` rechecked against pre-repair `funds11` `03dd6490f97`). Fresh compilation, byte-identical `axioms.txt` checks, the `funds12`-versus-`funds11fix` failure check, and the zero-`sorry` `ProbeHP2` contradiction proof executed on `BUILD_HOST` as `BUILD_USER` against verified read-only `V2-PIN-5` caches inside `6G`/`8G` zero-swap scopes.
