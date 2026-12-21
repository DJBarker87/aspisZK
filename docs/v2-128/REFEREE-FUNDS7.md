# Independent referee report: Aspis V2-PIN-3 `FUNDS7.md`

Verdict: **REVISE** for `FUNDS7.md` as a closure of `REFEREE-FUNDS6.md` Scope Condition 1 and for clean-room replay on merge commit `acb2d80ccee`; **ADOPT** (owner decision) for the guarded, `AS2D`-scoped runtime row `UnsignedCopyTwoCallReadbackProposed24`.

Pass 7 genuinely closes two of the three pass-6 items and repairs the specific `hCkHistory` and `hCkLinks` over-quantification defects in `NarrowSdkPayoutExecution24`. Both verbatim pass-6 negative probes (`probe_narrow_sdk_hCkHistory_unsat_two_checkpoints` and `probe_narrow_sdk_hCkLinks_unsat_two_encodings`) now fail with exit `1`, legacy `V2.Funds5P.prepFree_conditional_funds_Q96` is absent from every PIN-3 headline list and fails lookup with `Unknown identifier`, all `25` main-environment declarations in [HEADLINES-PIN3.tsv](funds5p/HEADLINES-PIN3.tsv) pass our opaque-proof kernel wire audit (`125/125` unrecompiled wire consumers, `0` failures, **measured**), and all `71` targets from branch `v2-128-funds7` (`2cca3fba5e6` / `5b81966f31b`) recompile cleanly from zero pre-populated targets in capped `6G/8G` zero-swap scopes with `71/71` source SHA-256 matches and `365/365` exact `#print axioms` matches (`0` `sorryAx`, `0` swaps, **measured**).

Two concrete defects prevent an unqualified acceptance of `FUNDS7.md`:

1. **Unconditional empty-state vacuity in `NarrowSdkPayoutExecution24` (`funds5p/PayoutWitness.lean`).** Checking whether a two-checkpoint runtime can satisfy the whole `NarrowSdkPayoutExecution24` structure showed that no runtime satisfying V1-adopted `sdk : AdoptedV1SdkRows24` can inhabit `NarrowSdkPayoutExecution24` at all. The field `hMatchD` (`PayoutWitness.lean:474`) pins the `AS2D` entry state to `payout250_s0 program_id system vaultKey` (`PayoutWitness.lean:421-426`), which assigns empty `0`-byte data (`alloc.vec.Vec.new U8`) to every pubkey (and `system` ownership with `0` lamports to every key other than `vaultKey`), whereas `hLoadD` (`PayoutWitness.lean:489`) requires `load_deposit_inputs_24` to succeed on `aD`, borrowing `aD[0]` and calling `decode_pool_v1_pair_forest_master_v1`, whose first guard rejects any slice of length other than `384`. Our independent Lean probe `Funds7RefProbeMain.probe_narrow_sdk_unsat_empty_s0` proves `AdoptedV1SdkRows24 → IsEmpty (NarrowSdkPayoutExecution24 ...)` with zero extra hypotheses and zero `sorryAx` (**proved**). Consequently `pin3_populated_prepFreeImageRun_250_37` remains vacuously true on every runtime (single-checkpoint or two-checkpoint), and `narrow_sdk_payout_coexists_with_second_checkpoint` missed the obstruction because it assumed `exec : NarrowSdkPayoutExecution24` without constructing an instance or pairing it with `sdk`.
2. **Clean-room replay merge drift at `acb2d80ccee` (`docs/v2-128/campaign/Forward.lean`).** Commit `8f8ded32731` (merged onto `128-bit` before `v2-128-funds7`) updated `docs/v2-128/campaign/Forward.lean` (SHA-256 `df7dd787539f...` versus `funds5p/runs.tsv`'s `e3c3f5f62e80...`) to import `model.Bridge.Batch` and reference `Pin3Wire.swapMagic`. Because `funds5p/prepare.py` stages `campaign/Forward.lean` from the worktree and `runs.tsv` lists `Forward` ahead of `model.Bridge.Batch`, running `FUNDS7.md`'s verbatim clean-room replay command at `acb2d80ccee` fails at `Forward` both in `runs.tsv` order (missing `model.Bridge.Batch.olean`, exit `1`) and after `model.Bridge.Batch` is built (`Unknown identifier Pin3Wire.swapMagic`, exit `1`, **measured**). Restoring `2cca3fba5e6`'s `Forward.lean` yields a clean `71/71` build matching `funds5p/runs.tsv` and `funds5p/axioms.txt` identically.

**Target not yet established.** The V2 objective requires more than 128 bits of classical attack-work security without grinding within `1,300,000` compute units (CU) for verification and settlement in one Solana transaction after proof staging. Establishing that contract on frozen V2-PIN-3 still requires fixing the empty-state vacuity in `NarrowSdkPayoutExecution24` and the `Forward.lean` merge drift, porting the 409-module verifier refinement (`refine/` and `iff/TopIff`) from `d43f8547` to `fe9969cc` on the PIN-3 wire format, proving intermediate physical-state correspondence for primitive writes and transfers, proving the checkpoint decode round trip and rollback history provenance, proving V1 and other-pool frame decomposition and SPL CPI-to-row dispatch binding, discharging the Poseidon2-24 collision premise and SHA-256 birthday scale, and establishing compiled SBF ELF and runtime correspondence.

Throughout this report, quantities are labelled as **measured** (observed directly from compiler, script, or Lean runs on `BUILD_HOST` or locally), **estimated** (derived from rational arithmetic or cost formulas), or **proved** (established by the Lean 4.36.0-rc2 kernel or direct source inspection).

## 1. Pre-audit pin verification, manifests, and lexical scan

Before inspecting any module, I ran `bash docs/v2-128/pin_check3.sh .` on branch `v2-128-funds7ref` at merge commit `acb2d80ccee`, which exited `0` with `34 passed, 0 failed` (**measured**), confirming base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, Pool ELF `f1eb3289`, verifier ELF `682fb573`, `AspisV2/Funs.lean` `fe9969cc`, `AspisV2Prover/Funs.lean` `54792cd6`, and `AspisV2Pool/Funs.lean` `d9243c1d`. Running `python3 -B docs/v2-128/replay/build_manifest.py --check` exited `0` with `OK: SELECTION-MODEL4.tsv matches the PIN-3 model sources` and `OK: SELECTION-V2.tsv matches (1495 compiled modules, 300 headlines)` (**measured**; one module above `FUNDS7.md`'s `1,494` because intervening commits merged onto `128-bit` before `acb2d80ccee`).

A nested-comment-stripped lexical scan across all 26 Lean files in `docs/v2-128/funds5/` (`22` files) and `docs/v2-128/funds5p/` (`4` files) returned `0` occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside `#print axioms` commands (**measured**). Every group sum, peak RSS entry, and axiom count reported in `FUNDS7.md` agrees with `funds5p/runs.tsv` (`71` targets, `616.83` s) and `funds5p/axioms.txt` (`365 = 358 + 7` zero-axiom reports, `0` `sorryAx`, **measured**), and `funds5p/payout.json` retains SHA-256 `b4262ca5d7b8a278f6dbb5f8f136b4b428364a6b7874235d527b19f0fee09029`.

## 2. Check 1: `NarrowSdkPayoutExecution24` per-call audit, negative probes, and whole-structure vacuity

Pass 7 eliminated every over-quantified checkpoint, deposit, and terminal link from `NarrowSdkPayoutExecution24` (`funds5p/PayoutWitness.lean:461-629`) and fixed the `NarrowSdkPayoutInputs24` docstring typo at line `31`. In [PrepVault.lean](funds5p/PrepVault.lean), the three per-call root builders `prepFree_deposit_root_exact` (lines `1338-1396`), `prepFree_checkpoint_root_exact` (lines `1527-1586`), and `prepFree_terminal_root_exact` (lines `1828-1905`) unfold frozen `d9243c1d` to extract the unique deterministic handles, slices, and encoded buffers of each executed instruction, and `terminalVerifierCpiReturn24_unique` (lines `1631-1669`) proves uniqueness of the verifier-CPI return slice. In [PayoutWitness.lean](funds5p/PayoutWitness.lean), `CkCallWriteLinks24` (lines `432-436`) pins the checkpoint and master writes strictly to `(sCkCreated, sCkMid, s2, cC, mC, bytesC, imgC)`, and `CkCallHistory24` (lines `441-443`) pins `bytesAt s2 c.key = Array.to_slice bytesC` strictly to `aQ[1]` and `bytesC`.

Re-running both verbatim pass-6 over-quantification probes from [REFEREE-FUNDS6.md](REFEREE-FUNDS6.md) against the repaired `PayoutWitness.lean` on `BUILD_HOST` produced the required exit `1` on both (**measured**):

- `ProbeCkHistoryExact` (`probe_narrow_sdk_hCkHistory_unsat_two_checkpoints`): exit `1`, `3.96` s, `4,727,776` KiB, `0` swaps; rejected with `Application type mismatch` because `exec.hCkHistory` now expects `AccountInfo` rather than an arbitrary `Array U8 200#usize`.
- `ProbeCkLinksExact` (`probe_narrow_sdk_hCkLinks_unsat_two_encodings`): exit `1`, `2.10` s, `4,733,740` KiB, `0` swaps; rejected because `exec.hCkLinks` is a fixed per-call conjunction rather than a universally quantified function over arbitrary encodings.

Auditing all `124` fields of `NarrowSdkPayoutExecution24` (`PayoutWitness.lean:465-629`) confirms that none carries any target conclusion:

| Field group (lines) | Count | Role | Carries conclusion? | Assessment |
|---|---:|---|---|---|
| `hRentSysvar` (465) | 1 | Opaque `Rent::get` sysvar outcome | No | Single-call sysvar equation. |
| `s1`, `s2`, `s3` (466–468); `sPagePrep`, `sDepSettled` (508–509); `sCkCreated`, `sCkMid` (550–551); `sMarkerPrep`, `sTermSettled` (565–566) | 9 | Physical state carriers | No | Intermediate and post-instruction `PhysicalAccountState24` states. |
| `aD`, `ixD` (470–471); `aC`, `ixC` (517–518); `aQ`, `ixQ` (559–560) | 6 | Instruction inputs | No | Abstract account slices and instruction payloads for `tx0`–`tx2`. |
| `hProcD`, `hMagicD`, `hMasterD` (472–475); `hProcC`, `hMagicC`, `hMatchC`, `hMasterC` (519–522); `hProcQ`, `hMagicQ`, `hMatchQ`, `hMasterQ` (561–564) | 11 | Dispatch, layout, and `s1`/`s2` entry match | No | Accepting outcomes of `d9243c1d` `process_instruction` and `a[0].key = masterKey`. |
| `hMatchD` (474) | 1 | Entry-state match for `tx0` (`AS2D`) | No (**DEFECTIVE: causes vacuity**) | Hard-codes `payout250_s0 program_id system vaultKey`, giving every key `0`-byte data and making `hLoadD` impossible under `sdk.borrowCarried`. |
| `inputsD`..`planD` (476–488), `mC`..`imgC` (523–529), `mQ`..`iQ` (569–593) | 45 | Per-call deterministic carriers | No | Values existentially produced by `prepFree_*_root_exact`. |
| `hLoadD`..`hAdjD` (489–501), `hmC`..`hMasterImgC` (530–549), `hReqLenQ`..`hVerRetQ` (594–618) | 42 | Per-call deterministic call equations | No | Uniquely determined sub-call equations of `tx0`–`tx2`. |
| `hPagePrepCpi`, `hDepSysCpi` (510–511), `hCkCpi` (552), `hMarkerPrepCpi` (567) | 4 | V1-adopted `AtomPoolOwnerWriteRow24` instances | No | Owner-adopted runtime row across preparation and System CPIs. |
| `hDepositParams` (502–507) | 1 | Scenario-pinning equalities | No | Fixes deposit input (`lane 0`, `payout250_owner`, `1000`, `asset 1`, `leaf 0`). |
| `hDepLinks` (512–515) | 1 | Per-call `AS2D` vault/copy/write links | No | Pinned to fixed `sliceD`, `planD`, `aD`, `modeD`, `pageD`, `inputsD`. |
| `hCkLinks` (553–557) | 1 | Per-call `AS2C` forest/decode/write links | No | Fixes `next_checkpoint_sequence = 0`, `TracksLanes`, decode round trip, and `CkCallWriteLinks24`. |
| `hCkHistory` (568) | 1 | Per-call `ASQ2` checkpoint history link | No | `CkCallHistory24 s2 aQ bytesC` pinned to `aQ[1]` and `bytesC`. |
| `hTermLinks` (619–628) | 1 | Per-call `ASQ2` scenario/codec/write links | No | Fixes `payout250_pub`, `nfToBytesCanonical24`, `MarkerShape`, `DebitSteps`, and `TerminalWrites`. |

None of the `124` fields carries `FundsConservedAndSolvent24`, the `713,890,880`-lamport vault floor, `SpendRelation24`, `ImageTrace`, `PrepFreeRootWitness24`, or replay rejection. Checking whether a two-checkpoint runtime satisfies the **whole** structure nevertheless exposed a separate vacuity defect in `hMatchD`: `payout250_s0` (`PayoutWitness.lean:421-426`) was copied from the empty-trace non-vacuity witness `pin3_prepFreeImageRun_nonvacuous_Q_ge_1` and assigns `copied_data := alloc.vec.Vec.new U8` (`0` bytes) to every pubkey, including `aD[0]`. In frozen `d9243c1d`, `load_deposit_inputs_24` borrows `aD[0]` and calls `decode_pool_v1_pair_forest_master_v1`, which immediately rejects any slice whose length differs from `384`. Our probe `Funds7RefProbeMain.probe_narrow_sdk_unsat_empty_s0` (`1.90` s, `4,750,660` KiB, `0` swaps, zero `sorryAx`, **proved**) establishes `AdoptedV1SdkRows24 → IsEmpty (NarrowSdkPayoutExecution24 ...)` with zero additional assumptions.

Repairing this vacuity requires replacing hard-coded `payout250_s0` in `NarrowSdkPayoutExecution24` with an initial physical state parameter `s0 : PhysicalAccountState24` constrained only at `vaultKey` (`s0 vaultKey = { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := alloc.vec.Vec.new U8 }`), which still yields `AllNativeVaultsSafe24` and `(run.sInit nv.vaultKey).copied_lamports.val = 890880` while permitting initialised `384`-byte master, `928`-byte lane, root-page, and funded depositor accounts (or constructing an explicit initialised Pool `s0` with valid encoded master and lane images). All other per-call predicates (`CkCallWriteLinks24`, `CkCallHistory24`, `DepositWrites`, `NativeCopy`, `DebitSteps`, and `TerminalWrites`) are individually compatible with multi-checkpoint runtimes.

## 3. Check 2: Clause-by-clause comparison of `UnsignedCopyTwoCallReadbackParam24` with V1 and owner recommendation

In [PrepVault.lean](funds5p/PrepVault.lean) (lines `2091-2169`), `UnsignedCopyTwoCallReadbackParam24` and `UnsignedCopyTwoCallReadbackProposed24` remain strictly **PROPOSED ONLY** and unused by any headline theorem. Below is the clause-by-clause comparison against V1's owner-adopted `UnsignedCopyTwoVaultReadback` (`origin/main:proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:215-263`, adopted 9 Dec 2026 after Round 5 Finding 4 in `E2ENativeDepositNonVacuity.lean:683-784`):

| Clause / aspect | V1 adopted `UnsignedCopyTwoVaultReadback` (`origin/main`) | V2 proposed `UnsignedCopyTwoCallReadbackProposed24` (`PrepVault.lean:2091-2169`) | Agave 4.2.1 and soundness assessment |
|---|---|---|---|
| **Instruction scope** | Native `AS8D` only (`plan1 = .Native nplan1`, `i = 0`, `j = 1`, `nplan1.vault = vaultKey`), embedding the full `AS8D` preamble (`env.rent`, `load_deposit_inputs_v1`, `select_deposit_page_mode_v1`, `plan_deposit_transfer_v1`, `prepare_deposit_writable_page_v1`, `adjust_deposit_transfer_plan_v1`). | `AS2D` `pair_forest_w24.settle_deposit_transfer_24` via `As2dSettleDepositCallSite24`: native 3-account branch (`i = 0`, `j = 1`, `exact_native_deposit_transfer_account_infos_v1`) and SPL 5-account branch (`i = 0`, `j = 2`, `exact_transfer_account_infos_v1`). | Covers both `AS2D` deposit branches (`pair_forest_w24.rs:3024-3064`) while staying strictly scoped to `settle_deposit_transfer_24` call occurrences. |
| **Duplicate-key and slice-order guard** | Pins `infos` to `vault.exact_native_deposit_transfer_account_infos_v1 native_accounts` (eliminating V1 Round 4's permuted-slice conflict with `PoolCpiOwnerWriteRow`). | Pins `infos` to `exact_native_deposit_transfer_account_infos_v1` (native) or `exact_transfer_account_infos_v1` (SPL) inside `As2dSettleDepositCallSite24`, **and** embeds `SliceDistinctKeys24 infos` directly in `UnsignedCopyTwoCallReadbackParam24`. | Matches `solana-program-runtime-4.2.1/src/cpi.rs:1020-1021` (`account_info_keys.iter().position`), ensuring index `j` is the unique first match updated on CPI exit. Discharged unconditionally on frozen `d9243c1d` by `exact_native_deposit_transfer_distinct_keys` (`:2296`) and `exact_transfer_account_infos_distinct_keys` (`:2351`). |
| **Writability guard** | Implicit via `plan_deposit_transfer_v1` constructing a writable System transfer for `vaultKey`. | Explicitly embedded as `InstructionAccountWritable24 ix ai` (`ai.is_writable = true ∧ ∃ ameta ∈ ix.accounts.val, ameta.pubkey = ai.key ∧ ameta.is_writable = true`). | Matches `cpi.rs:851-865, 1078-1083, 1234-1320`, where Agave sets `update_caller_account_info = instruction_account.is_writable()` and synchronises `lamports`, `owner`, `len`, and `data` back to caller `AccountInfo`. |
| **Non-executable note** | Implicit because `vaultKey` is a non-executable Pool vault PDA. | Implicit via `As2dSettleDepositCallSite24` (both native Pool vaults and SPL token vaults are non-executable; Agave rejects writable executable accounts on System/SPL transfers). | In `cpi.rs:1013`, `callee_account.is_executable()` skips caller synchronisation. Within `As2dSettleDepositCallSite24` this branch cannot fire on the vault; if the row is ever widened beyond `AS2D`, adding `ai.executable = false` makes `UnsignedCopyTwoCallReadbackParam24` self-contained outside `AS2D` as well. |
| **Post-state carrier** | Transition function `u nplan1.instruction (Array.to_slice infos) (fold u s v w root.pre (pre.map Entry.pool)) vaultKey = vault_after` tied to `RuntimeFaithfulPool33`'s logged `fold`. | Occurrence-indexed `sPost : State` (`c2 = sPost ai.key`), matching V1/funds2's already-adopted `SignedCopyCpiReadbackRow24` (`RuntimeRows24.lean:228-232`). | Sound whenever `sPost` is that invocation's post-CPI physical state. Does not assume vault lamport deltas, rent exemption, or conservation. |
| **Non-vacuity and refutability** | Non-vacuous on 6-account `AS8D` witness (`E2ENativeDepositNonVacuity.lean:1074`). | Four satisfiability witnesses with both guards constructively inhabited (`_sat_single`, `_sat_two_deposits`, `_sat_transition_two_deposits` over `890,880 → 1,000,890,880 → 2,000,890,880`, `_sat_same_ix_distinct_infos`) plus `_refutable` (`PrepVault.lean:2448-2628`). | Our probe `probe_unsigned_readback_guards_exclude_agave_edge_cases` (`Funds7RefProbeMain.lean`, **proved**) further verifies that duplicate-key slices and read-only accounts genuinely trigger both guards, so Agave's two non-synchronisation edge cases do not violate the predicate. |

### Exact row text for owner adoption (`docs/v2-128/funds5p/PrepVault.lean:2091-2169`)

```lean
def SliceDistinctKeys24 (infos : Slice AI) : Prop :=
  ∀ (p q : Usize) (a b : AI),
    Slice.index_usize infos p = .ok a →
    Slice.index_usize infos q = .ok b →
    p ≠ q → a.key ≠ b.key

def InstructionAccountWritable24 (ix : solana_instruction.Instruction) (ai : AI) : Prop :=
  ai.is_writable = true ∧
  ∃ ameta ∈ ix.accounts.val, ameta.pubkey = ai.key ∧ ameta.is_writable = true

def As2dSettleDepositCallSite24 (program_id : PK) (accounts : Slice AI) (token_start : Usize)
    (transfer_plan : pair_forest_w24.DepositTransferPlan24)
    (ix : solana_instruction.Instruction) (infos : Slice AI) (i j : Usize) : Prop :=
  match transfer_plan with
  | .Native plan =>
    ix = plan.instruction ∧ i = 0#usize ∧ j = 1#usize ∧
    ∃ slice v back,
      nativeRange accounts token_start = .ok slice ∧
      vault.exact_native_deposit_transfer_account_infos_v1 slice = .ok (.Ok v, back) ∧
      infos = Array.to_slice v ∧
      pair_forest_w24.settle_deposit_transfer_24 rt program_id () accounts token_start (.Native plan) =
        .ok (.Ok (), ())
  | .Spl plan =>
    ix = plan.instruction ∧ i = 0#usize ∧ j = 2#usize ∧
    ∃ slice v back,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) accounts
        { start := token_start, «end» := Usize.wrapping_add token_start 5#usize } = .ok slice ∧
      vault.exact_transfer_account_infos_v1 slice = .ok (.Ok v, back) ∧
      infos = Array.to_slice v ∧
      pair_forest_w24.settle_deposit_transfer_24 rt program_id () accounts token_start (.Spl plan) =
        .ok (.Ok (), ())

def UnsignedCopyTwoCallReadbackParam24
    (invFn : solana_instruction.Instruction → Slice AI → Usize → Usize →
      Result (core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
        solana_program_error.ProgramError × Unit))
    (ix : solana_instruction.Instruction) (infos : Slice AI) (i j : Usize)
    (sPost : State) : Prop :=
  ∀ (ai : AI) (c1 c2 : account_write.AccountCopyV1),
    Slice.index_usize infos j = .ok ai →
    SliceDistinctKeys24 infos →
    InstructionAccountWritable24 ix ai →
    invFn ix infos i j = .ok (.Ok (c1, c2), ()) →
    c2 = sPost ai.key

def UnsignedCopyTwoCallReadbackProposed24
    (program_id : PK) (accounts : Slice AI) (token_start : Usize)
    (transfer_plan : pair_forest_w24.DepositTransferPlan24)
    (ix : solana_instruction.Instruction) (infos : Slice AI) (i j : Usize)
    (sPost : State) : Prop :=
  As2dSettleDepositCallSite24 program_id accounts token_start transfer_plan ix infos i j →
  UnsignedCopyTwoCallReadbackParam24 (rt.invoke_copy_two_v1 ()) ix infos i j sPost
```

**Final owner recommendation: ADOPT** `UnsignedCopyTwoCallReadbackProposed24` (scoped to `AS2D` `pair_forest_w24.settle_deposit_transfer_24` call occurrences, where `sPost` denotes that invocation's post-CPI physical state).

## 4. Check 3: Exclusion of legacy `prepFree_conditional_funds_Q96` from PIN-3 headline lists

Status: **GENUINELY FIXED.**

A repository-wide search across `docs/v2-128/` confirms that `prepFree_conditional_funds_Q96` and `funds5.Bound` have been removed from `funds5p/PrepVault.lean` and `funds5p/runs.tsv` (`71` targets), do not appear as active declarations in [HEADLINES-PIN3.tsv](funds5p/HEADLINES-PIN3.tsv) (`32` PIN-3 entries; line `8` notes only that `pin3_conditional_funds_Q96` supersedes it), and are absent from [replay/HEADLINES.tsv](replay/HEADLINES.tsv), [replay/SELECTION-V2.tsv](replay/SELECTION-V2.tsv), and [replay/SELECTION-MODEL4.tsv](replay/SELECTION-MODEL4.tsv). In [Pin3Bridge.lean](funds5p/Pin3Bridge.lean) (line `481`), local `pin3TerminalCount24` eliminates the imported alias. On `BUILD_HOST`, `ProbeLegacyExcluded` (`#check V2.Funds5P.prepFree_conditional_funds_Q96`) exited `1` with `Unknown identifier` (`1.69` s, `4,687,224` KiB, `0` swaps, **measured**), and our independent opaque-proof kernel wire audit `Funds7RefWireAudit` (`allowOpaque := true`, `10.61` s, `4,826,140` KiB, `0` swaps, **measured**) checked all `25` main-environment declarations listed in `HEADLINES-PIN3.tsv`, walking `53,539` declarations and verifying `125/125` unrecompiled wire consumers with `0` failures.

## 5. Check 4: Clean-room 71-target capped recompile, `#print axioms`, and referee probes

In a fresh sibling workspace on `BUILD_HOST` with pinned Lean `4.36.0-rc2` (`b35cb10cf2ce`), pinned `Aeneas.olean` (`1847435c5582`), and the frozen V2-PIN-3 raw Pool (`d9243c1d`) and verifier (`fe9969cc`) emissions, I ran the 3-argument `funds5p/prepare.py` verbatim and populated `lib/` strictly with `375` non-target upstream symlinks from the read-only `BRIDGE_DEPS` cache (`0` of the `71` targets pre-populated).

At merge commit `acb2d80ccee`, `campaign/Forward.lean` (SHA-256 `df7dd787539f...`, updated by `8f8ded32731`) failed both in `runs.tsv` order (missing `model.Bridge.Batch.olean`, exit `1`, `0.08` s) and after `model.Bridge.Batch` was compiled (`Unknown identifier Pin3Wire.swapMagic`, exit `1`, **measured**). Restoring `2cca3fba5e6`'s `campaign/Forward.lean` (SHA-256 `e3c3f5f62e80...`) and compiling all `71` targets sequentially inside individual `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups with `lean -j1 -M7000 -DElab.async=false` (removing `lib/AspisV2` before `--pin3-cpi` so zero stale `d43f8547` files existed on `LEAN_PATH`) passed `71/71` with exit `0`, zero warnings, zero errors, and zero swaps (**measured**):

| Target group | Count | Exit | Summed wall (s) | Peak RSS (KiB) | Swaps | `#print axioms` parity |
|---|---:|---:|---:|---:|---:|---|
| PIN-3 wire-format modules (`P5.Grammar`–`model.Bridge.Batch`, `2cca3fba5e6` `Forward.lean`) | 19 | `0` | `152.12` | `4,989,460` (`Transfer3`) | `0` | `119/119` (`114` + `5` zero-axiom) |
| Ported frozen-PIN-3 Pool (`d9243c1d`) and `funds2`–`funds5` modules (excl. `funds5.Bound`) | 44 | `0` | `262.47` | `5,411,260` (`funds3.Poseidon24Match`) | `0` | `201/201` (`200` + `1` zero-axiom) |
| Frozen PIN-3 `AspisV2` verifier modules (`fe9969cc`, `pin3-cpi`) | 4 | `0` | `65.94` | `4,269,936` (`AspisV2.Funs`) | `0` | `0/0` |
| Repaired `funds5p` modules (`PrepVault`, `Pin3Bridge`, `PayoutWitness`, `Pin3VerifierCpi`) | 4 | `0` | `50.22` | `4,987,852` (`funds5p.PrepVault`) | `0` | `45/45` (`44` + `1` zero-axiom) |
| **Total (71 clean-room targets)** | **71** | **`0`** | **`530.75`** | **`5,411,260`** | **`0`** | **`365/365` exact match, `0` `sorryAx`** |

Individual `funds5p` clean-room timings matched `runs.tsv` source hashes byte-for-byte: `funds5p.PrepVault` (`31.54` s, `4,987,852` KiB, `b41f2d8e`), `funds5p.Pin3Bridge` (`3.39` s, `4,799,552` KiB, `7cb57168`), `funds5p.PayoutWitness` (`12.50` s, `4,881,860` KiB, `11cd658b`), and `funds5p.Pin3VerifierCpi` (`2.79` s, `2,837,008` KiB, `465cd9af`). All `71/71` source SHA-256 hashes matched `funds5p/runs.tsv`, and all `365/365` parsed `#print axioms` blocks matched `funds5p/axioms.txt` identically (`exact_list_equal = True`, `0` `sorryAx`, `0` stale `d43f8547` `AspisV2.*` axioms in `PrepVault`, `Pin3Bridge`, and `PayoutWitness`, **measured**).

Independent referee probe receipts on `BUILD_HOST` (same `6G/8G` zero-swap cgroups, **measured**):

| Referee probe | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Observed outcome and `#print axioms` |
|---|---:|---:|---:|---:|---|
| `ProbeCkHistoryExact.lean` | `1` (expected) | `3.96` | `4,727,776` | `0` | Verbatim pass-6 `hCkHistory` vacuity probe rejected (`Application type mismatch` on `exec.hCkHistory ck1`/`ck2`). |
| `ProbeCkLinksExact.lean` | `1` (expected) | `2.10` | `4,733,740` | `0` | Verbatim pass-6 `hCkLinks` vacuity probe rejected (per-call conjunction no longer universally quantified). |
| `ProbeLegacyExcluded.lean` | `1` (expected) | `1.69` | `4,687,224` | `0` | `Unknown identifier V2.Funds5P.prepFree_conditional_funds_Q96`. |
| `Funds7RefProbeMain.lean` | `0` | `1.90` | `4,750,660` | `0` | Proves `probe_narrow_sdk_unsat_empty_s0` (`AdoptedV1SdkRows24 → IsEmpty (NarrowSdkPayoutExecution24 ...)`, Pool SDK axioms only, `0` `sorryAx`) and `probe_unsigned_readback_guards_exclude_agave_edge_cases` (standard + `Pubkey`/`Rc`/`RefCell` axioms only, `0` `sorryAx`). |
| `Funds7RefWireAudit.lean` | `0` | `10.61` | `4,826,140` | `0` | `ALL_25_MAIN_PIN3_HEADLINES`: `CLOSURE = 53,539`, `UNRECOMPILED_WIRE_CONSUMERS = 125`, `CHECKED = 125`, `FAILURES = 0`. |
| `Funds7RefProbeCpi.lean` (`pin3-cpi`) | `0` | `1.62` | `2,734,984` | `0` | `PROFILE_BINDING` and `StaleDepositLeafIndex = 1095966778` verified (`[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`). |

## 6. Required fixes for pass 8 and owner action

1. **Fix `payout250_s0` vacuity in `NarrowSdkPayoutExecution24` (`funds5p/PayoutWitness.lean`):** parameterise the initial state `s0` in `NarrowSdkPayoutExecution24` (requiring only `s0 vaultKey = { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := alloc.vec.Vec.new U8 }`, or constructing a genuine initialised Pool state with valid `384`-byte master and `928`-byte lane accounts) so `hMatchD` and `hLoadD` are consistent under `AdoptedV1SdkRows24`, and verify that `probe_narrow_sdk_unsat_empty_s0` fails.
2. **Resolve `campaign/Forward.lean` merge drift in `funds5p/prepare.py` and `funds5p/runs.tsv`:** align `prepare.py` (and `BRIDGE_DEPS` / module order in `runs.tsv`) with the post-`8f8ded32731` `campaign/Forward.lean` on `128-bit` (or drop `Forward` if `funds5p` does not need it once `funds4.Cost3Soundness24` drops its unused `import Forward`) so clean-room replay succeeds verbatim at `HEAD`.
3. **Owner decision on the proposed readback row:** **ADOPT** `UnsignedCopyTwoCallReadbackProposed24` using the exact text in Section 3, scoped to `AS2D` `settle_deposit_transfer_24` occurrences.

### Where this comes from

Audited on branch `v2-128-funds7ref` at merge commit `acb2d80ccee` (and `v2-128-funds7` commits `5b81966f31b` and `2cca3fba5e6`), inspecting [FUNDS7.md](FUNDS7.md), [REFEREE-FUNDS6.md](REFEREE-FUNDS6.md), `docs/v2-128/funds5/*.lean`, `docs/v2-128/funds5p/{prepare.py,check.sh,PrepVault.lean,Pin3Bridge.lean,PayoutWitness.lean,Pin3VerifierCpi.lean,HEADLINES-PIN3.tsv,runs.tsv,axioms.txt,payout.json}`, `docs/v2-128/campaign/Forward.lean`, `docs/v2-128/replay/build_manifest.py`, V1's adopted `UnsignedCopyTwoVaultReadback` (`origin/main:proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:215-263` and `E2ENativeDepositNonVacuity.lean:683-784`), Agave `solana-program-runtime-4.2.1/src/cpi.rs`, frozen V2-PIN-3 ([V2-PIN-3.md](V2-PIN-3.md), `pin_check3.sh`), and the pinned Lean `4.36.0-rc2` (`b35cb10cf2ce`) and Aeneas (`1847435c5582`) build on `BUILD_HOST`.
