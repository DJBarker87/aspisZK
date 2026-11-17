# STATE round 6 — general runtime row, terminal equality, and failed-transaction preservation

Status: target not yet established.

To zk-73, 17 November 2026. **The requested committed-success marker-preservation theorem is not delivered.** The general runtime statement and atomicity statement are defined; the terminal instance is proved equivalent to the unchanged RuntimeFaithful31, including transport through the actual emitted processor ASQ8 branch. Failed transactions preserve every account under RuntimeAtomic6. The common fresh-PDA planner excludes pre-existing Pool-owned nonzero accounts. The successful-root fold invariant remains open; no preservation conclusion is hidden in a new premise.

Branch `aspis/state-20261117` first fast-forwarded from `b40684c6525` to `future-version` `257e263edca`. All prior STATE prompts and common rules were read. Only four new Lean modules were compiled. RuntimeFaithful31, the raw Pool emission, Rust, existing contracts, and all wallet/account keys were untouched.

## The two runtime statements in full

**Classification for the lead to report to the owner:** `RuntimeFaithfulPool6` and `RuntimeAtomic6` are the general endpoint and failed-transaction forms of the already-adopted runtime class in OWNER-DECISIONS-20261117 item 7, as instructed in STATE round 6. They are explicit Prop-valued hypotheses, not Lean axioms. They add no marker-specific clause. The historical “unadopted” comment in the unchanged RuntimeFaithful31 source is not a new status decision.

Here are their complete source definitions, including the logical factoring used by the first. Every parameter is universally available to applications; there is no handler restriction in RuntimeFaithfulPool6.

```lean
def FaithfulLogs6 {R : Type} (successLogs : List (Entry R) → Prop)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (root : Execution21) : Prop :=
  root.RootSuccess → ∀ log, successLogs log →
    Endpoint unsigned signed verifier writePost log root

/-- Every committed successful emitted processor root: all keys and all
AccountCopy fields equal the same ordered fold used by RuntimeFaithful31.
The log is computed by round 5, never supplied as a preservation premise.
As with RuntimeFaithful31, source/root occurrence identity is an application
obligation; the row is universally parameterized by the selected occurrence. -/
def _root_.AspisContracts.RuntimeFaithfulPool6
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (root : Execution21) : Prop :=
  FaithfulLogs6 (fun log => Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
    unsigned signed verifier writePost root

/-- Failed transaction atomicity over the Transaction21 BEFORE endpoint.
This is literal whole-account equality, including lamports. It does not
silently replace before with Transaction21.entry (the post-fee endpoint).
It is recorded as the same adopted runtime class, as directed in round 6. -/
def _root_.AspisContracts.RuntimeAtomic6 (transaction : Transaction21) : Prop :=
  transaction.committed = false → transaction.after = transaction.before

```

`Endpoint`, `fold`, `effect` and `poolEffect` are imported unchanged from [contracts/RuntimeFaithful31.lean](../lean/refine/contracts/RuntimeFaithful31.lean). For completeness their entire shared interpretation is:

```lean
def poolEffect {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (before : PhysicalAccountState) :
    CallRecord R → PhysicalAccountState
  | .invoke _ _ ix infos _ => unsigned ix infos before
  | .invoke_signed _ _ ix infos seeds _ => signed ix infos seeds before
  | .invoke_copy_v1 _ _ ix infos _ _ => unsigned ix infos before
  | .invoke_copy_two_v1 _ _ ix infos _ _ _ => unsigned ix infos before
  | .invoke_signed_copy_v1 _ _ ix infos seeds _ _ => signed ix infos seeds before
  | .invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ => signed ix infos seeds before
  | .invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => signed ix infos seeds before

/-- WRITE does not invoke. Form 6 uses its own existing invocation post-state.
The source successful-run scope propagates errors; no failed-wrapper rollback
claim is made by this definition. -/
def effect {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (before : PhysicalAccountState) :
    Entry R → PhysicalAccountState
  | .pool c => poolEffect unsigned signed before c
  | .verifier (.invoke_for_return_data _ _ ix infos _) => verifier ix infos before
  | .WRITE account start stop bytes _ => writePost account start stop bytes before

/-- Equality is over ALL keys and all AccountCopy fields, including accounts
not passed to an instruction. No write-only or selected-marker projection. -/
def fold {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (entry : PhysicalAccountState)
    (log : List (Entry R)) : PhysicalAccountState :=
  log.foldl (effect unsigned signed verifier writePost) entry

/-- The bare endpoint assertion, separated for structural tests. -/
def Endpoint {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (log : List (Entry R)) (root : Execution21) : Prop :=
  root.post = fold unsigned signed verifier writePost root.pre log

```

Equality ranges over all public keys and the full AccountCopyV1 (`copied_owner`, `copied_lamports`, `copied_data`). It includes keys absent from instruction accounts. Unsigned, signed, verifier and WRITE post functions are the SAME interpretations used with the existing primitive contracts, not replacements chosen to fit an endpoint. The formula does not discharge those contracts.

`RuntimeAtomic6` uses `Transaction21.before` literally. It does not silently substitute the post-preprocessing `entry` endpoint or exempt lamports. Transaction21 deliberately leaves fee/nonce preprocessing and rollback open, so this is an explicit runtime hypothesis, not a theorem about that carrier or a claim about a measured validator. No fee/nonce clause or successful-transaction atomicity clause has been added.

As in RuntimeFaithful31, the source parameters and root denote the selected actual occurrence when the row is applied. `RootSuccess` gives its committed-success domain; processTrace5's successful result projects to the actual emitted processor. The general schema applies to AS8I, AS8C, AS8D and ASQ8 through that processor. It is not asserted for a foreign root selected merely to fit a log.

## The terminal instance and the processor connection

The complete formula-level equivalence as printed by `#check` is:

```text
@AspisRefine.State.Runtime6.terminal_instance_eq31 : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (runtime : R)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
  (root : AspisRefine.Payment.Execution21),
  AspisRefine.State.Runtime6.FaithfulLogs6
      (fun log =>
        ∃ after,
          AspisRefine.Pool.Combined30.run inst program accounts data slot rent runtime [] =
            Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), log))
      unsigned signed verifier writePost root ↔
    AspisContracts.RuntimeFaithful31 inst program accounts data slot rent runtime unsigned signed verifier writePost
      root
```

Its full proof is:

```lean
  constructor
  · intro row committed after log success
    exact row committed log ⟨after,success⟩
  · intro row committed log success
    obtain ⟨after,success⟩ := success
    exact row committed after log success
```

This first equivalence holds for the original arbitrary `R`, runtime instance, slot, rent, runtime state and supplied primitive interpretations. It neither edits RuntimeFaithful31 nor replaces it by a stronger assertion.

The source connection is **also compiled**, rather than assuming processor and terminal logs coincide. `terminal_route_logs` unfolds the unchanged round-5 processor and dispatcher adapters. Under their concrete ASQ8 primitive observations (empty return-data setup, transaction-level check, length and magic checks, clock/rent and successful-result test), it proves, for every log:

```lean
processTrace5 program accounts data [] = .ok (.Ok (),log) ↔
run processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  program accounts data clock.slot rent () [] = .ok ((.Ok (),()),log)
```

`terminal_processor_instance_eq31` then proves the actual per-root RuntimeFaithfulPool6 is equivalent to RuntimeFaithful31 for this selected emitted terminal occurrence. All its primitive observation premises, its complete `#check`, and both proofs are preserved in [AspisStateTerminalRoute6.lean](../lean/refine/AspisStateTerminalRoute6.lean) and [STATE-ROUND6-CHECKS.md](STATE-ROUND6-CHECKS.md). It has no assumed log equality or marker-preservation premise. It is an ASQ8-branch theorem, not a claim that all processor inputs are terminal calls.

## Completed preservation and source exclusion

These are the failed-transaction conclusions exactly as printed by `#check`:

```text
AspisRefine.State.Runtime6.failed_transaction_unchanged : ∀ (transaction : AspisRefine.Payment.Transaction21)
  (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction) (failed : transaction.committed = Bool.false)
  (key : solana_pubkey.Pubkey), transaction.after key = transaction.before key
AspisRefine.State.Runtime6.failed_transaction_fields : ∀ (transaction : AspisRefine.Payment.Transaction21)
  (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction) (failed : transaction.committed = Bool.false)
  (key : solana_pubkey.Pubkey),
  (transaction.after key).copied_owner = (transaction.before key).copied_owner ∧
    (↑(transaction.after key).copied_data.deref).length = (↑(transaction.before key).copied_data.deref).length ∧
      (transaction.after key).copied_data = (transaction.before key).copied_data
```

They apply to every account, hence every marker, regardless of whether that key appears in the failed transaction. The only assertion premises are the named RuntimeAtomic6 and `committed = false`.

`process_endpoint` constructs the successful processor's actual log using the reused round-5 `process_success_logged` and applies RuntimeFaithfulPool6 to identify the exact final fold. It does not conclude the fold preserves any marker.

The newly compiled `fresh_plan_excludes_occupied` proves the common `processor.plan_fresh_program_pda` cannot accept a Pool-owned nonzero account. Its complete `#check` is:

```text
AspisRefine.State.Runtime6.fresh_plan_excludes_occupied : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (state : AspisX2.PhysicalAccountState)
  (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (state key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (account : AspisX2.solana_account_info.AccountInfo)
  (ownerRead : account.owner = (state account.key).copied_owner) (expected : solana_pubkey.Pubkey)
  (bytes : Aeneas.Std.Usize) (preparation : AspisX2.processor.FreshPdaPreparationV1)
  (accepted :
    AspisX2.processor.plan_fresh_program_pda account program expected bytes =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok preparation)),
  ¬AspisRefine.State.Occupied program state account.key
```

This is a common fresh-planner fact applicable to the nonterminal creation paths, not a completed all-handler composition theorem. `Occupied` retains the unchanged STATE-round-1 meaning (Pool-owned, page_bytes_are_zero = .ok false). It is used only for fresh-account rejection; it also includes ordinary nonzero master/lane accounts and is not used as a definition of “marker”. The terminal marker admission fact remains the unchanged `classifier_excludes_occupied` / `terminal_admission` with round-1 receipts.

## Remaining premises and their status

- **RuntimeFaithfulPool6 / RuntimeAtomic6:** new formal instances of the already-adopted runtime class, per the round-6 direction; full definitions above. Report these instances to the owner through the lead.
- **RuntimeFaithful31:** reused, unchanged adopted terminal instance. No extra clause was attached to it.
- **SdkTypeModels.poolPubkeyEq / S2TrustedSdkBorrow.poolTryBorrowDataBytes:** reused existing contracts, only in the local fresh-planner lemma. Their complete declarations remain in contracts/SdkTypeModels_poolPubkeyEq.lean and contracts/S2TrustedSdkBorrow_poolTryBorrowDataBytes.lean; the latter equates successful borrowed/dereferenced bytes with the interpreted current bytes.
- **ownerRead:** the same explicit entry-owner observation as STATE round 1: `account.owner = (state account.key).copied_owner`. It is conditional input to the fresh-planner lemma, not an adopted new runtime row. It has not been reconstructed for every actual root. P1-ACC round 32 independently records this entry-owner identification gap.
- **Source success, RootSuccess, failed flag, planner acceptance and ASQ8 primitive returns:** local source/occurrence observations, whose exact equations are all printed in CHECKS. No marker equality, writable-disjointness, caller-bounds or source-log invariant is assumed in the delivered endpoint/failure results.

No whole successful marker theorem is claimed with a shortened or hidden premise list. Existing primitive contracts would still be required with the same post interpretations when proving the successful fold invariant.

## Satisfiability and violators

`pool_satisfier` builds a structural root whose endpoint is the fold of a supplied actual successful computed processor log. `pool_endpoint_violator` rejects a distinct endpoint at the same log. `structural_joint_satisfier` obtains that log from actual processor source success and exhibits that successful root together with a separate identity-rollback failed test transaction satisfying RuntimeAtomic6. `atomic_endpoint_violator` rejects a failed rollback endpoint distinct from before. `atomic_iff` states exactly which rollback equality the row imposes on the existing carrier.

These test the two formulas jointly and separately. They do **not** show joint satisfiability of every existing primitive contract and actual validator execution, do not manufacture a successful fixture, and are not source marker-mutation witnesses. Full printed types and axioms are in CHECKS. No handler computed-log witness rewriting or reassigning an existing valid marker was found or compiled; absence of such a witness is not a proof of preservation.

## Validation and no-rerun receipts

All final new files have clean X20 exit-0 receipts, using fv_slot, the 60-second budget, MemoryMax 8 GiB and no swap. Every compile attempt (including failures) records LEAN_PATH as the **literal expanded absolute path string** in its `LEAN_PATH`, `lean_path` and exact command fields; no file-name surrogate is used.

| Module | Final attempt | Wall | Peak RSS KiB |
| --- | --- | --- | --- |
| AspisStateFreshExclusion6 | STATE1-r6-fresh-01 | 0:07.21 | 2753004 |
| AspisStateTerminalRoute6 | STATE1-r6-route-05 | 0:03.77 | 4698772 |
| AspisStateRuntime6 | STATE1-r6-runtime-01 | 0:06.26 | 4656160 |
| AspisStateRuntimeTests6 | STATE1-r6-tests-01 | 0:03.16 | 4667476 |

[STATE-ROUND6-COMPILES.json](STATE-ROUND6-COMPILES.json) retains all eight attempts with commands, source hashes, receipt output and resource records. Four failed route attempts are preserved: a reserved identifier, two initial typing errors plus the remaining StateT simplification, then successive simplification corrections. Their error-recovery output is not credited. Final route-05 has only unused-simp-argument warnings. Runtime-01, fresh-01 and tests-01 passed first compilation. A source-transfer reset before runtime-01 admission was not a Lean execution; it is separately described in COMPILES.

[STATE-ROUND6-REUSE.json](STATE-ROUND6-REUSE.json) freshly hashes 1,129 unchanged repository Lean import sources against their named round-5 or round-1 receipts and archived reuse chains. In particular RuntimeFaithful31 cites P1-ACC round 31 via the round-5 chain; the four all-handler log modules cite round-5 receipts; MarkerAdmission cites STATE1-admission-08. None was recompiled. This is focused compilation against the existing X20 cache, not a full object replay or new emission audit.

[STATE-ROUND6-AXIOMS.json](STATE-ROUND6-AXIOMS.json) preserves all final inventories. No sorryAx or new axiom occurs. The inventories retain the existing emitted externals; their names match round 5 after removing only optional printed AspisX2. qualification. This is not external discharge. The record validator first rejected planted wrong-hash, sorry-axiom and nonliteral-LEAN_PATH records, then accepted every final source/receipt pair. Source validation, receipt collection and the compile script are committed alongside this report.

No Rust, SBF, Aeneas, package replay, unchanged regression, wallet operation, key cleanup or account operation ran. Host writes stayed under W/state-1 except fv_slot's normal receipt output.

## What remains

1. Prove source-specific exclusion of existing marker accounts from every logged existing-account WRITE in AS8I/AS8C/AS8D/ASQ8, and the necessary checked-write bounds at each fold predecessor. The common fresh-planner exclusion is only part of this.
2. Compose the seven Pool runtime methods, the verifier effect and direct WRITEs over the actual computed logs using their existing primitive interpretations and contracts. In particular, distinguish account types for existing master/lane/page/token accesses, and account for aliasing and fresh creation. A generic “all entries preserve the marker” hypothesis would assume the requested conclusion and has not been introduced.
3. Instantiate the already-explicit entry metadata/byte observations at actual source/physical occurrences. The fresh-planner proof's ownerRead does not discharge that connection.
4. Apply RuntimeFaithfulPool6 to this derived fold invariant to obtain the requested committed-success marker owner/length/data theorem. This is the missing deliverable; its #check does not exist in this pass. No concrete source mutation finding is claimed in lieu of it.

Explicitly out of scope: **MARKER-SIZE (P1-ACC round 32), sequence induction, NULLIFIER composition**. One-note/one-nullifier extraction and binding, vault conservation/CUSTODY-TRACE20, and deposit correctness remain with their designated lanes; none is claimed here.
