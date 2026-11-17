# STATE round 7 — verifier fold case and entry-owner reconstruction limit

Status: target not yet established.

To zk-73, 17 November 2026. **The requested all-handler successful-root marker-preservation invariant is not delivered.** The verifier entry case is now connected to the actual round-5 computed suffix and proved to preserve the entire physical state. The requested ownerRead reconstruction from the previous successful root is tested explicitly: RuntimeFaithfulPool6 plus literal endpoint threading transports an owner observation, but does not supply it. No whole-log preservation premise, writable-disjointness premise, new runtime clause, or source marker-rewrite finding has been introduced.

**Status correction in every round-7 record:** RuntimeFaithfulPool6 is the formal statement of the **adopted** successful-root row. RuntimeAtomic6 is a named **unadopted** hypothesis, with the owner, and unused in both new modules. The conflicting classification in the historical round-6 report/source is superseded by the lead's round-7 direction and the landing commit `2f34b5c9e57`; those unchanged historical bytes have not been recompiled or rewritten.

The lane stayed on `aspis/state-20261117`. Its first mutation was merging future-version, fast-forwarding `adb4261f50e` to `2f34b5c9e57`. Prompts state-1 through state-6, the common brief, repository operating rules, and the existing X20/STATE/P1-ACC source and receipts were read. No Rust, emitted source, existing contract, wallet, key or account was changed.

## Compiled verifier-entry case, as printed by #check

This is a **stage theorem**, not the requested whole successful-root theorem. It applies to arbitrary preceding log entries and the actual physical fold predecessor. It needs no marker definition or size fact and establishes equality at every key, including accounts absent from the verifier's infos.

```text
@AspisRefine.State.Fold7.verifyTrace_fold7 : ∀ {R : Type}
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (invoke : AspisX2.InvocationSemantics)
  (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
  (frame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (slot : Aeneas.Std.U64)
  (answer : AspisX2.pair_forest.TerminalVerifiedV1) (hostOut : Unit)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (computed :
    AspisRefine.Pool.Combined30.verifyTrace program accounts inputs layout slot () initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok answer, hostOut), out))
  (entry : AspisX2.PhysicalAccountState),
  AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost entry out =
    AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost entry initial
```

`verifier_log_readonly7` combines the actual emitted verifier builder computations and logging runtime. Its instruction is not supplied as a purported read-only instruction: it is constructed by the emitted `invoke_pair_forest_terminal_with_runtime_v1`. All its metas come from `new_readonly`, as interpreted by the reused `poolAccountMeta` contract. Inverting the logged runtime produces the exact singleton verifier entry and the successful primitive observation with that same instruction and infos. Source inversion carries this result through verifierStage, dispatchTrace, hostVerify and verifyTrace. `verifyTrace_log7` retains the actual singleton suffix, primitive success and derived absence of writable keys.

`verifyTrace_fold7` interprets that occurrence using the supplied existing form-6 semantics, applies the existing invocation frame on the fold of `initial`, and rewrites `foldl_append`. It does not reset the occurrence predecessor to the root entry. No generic “every entry preserves markers” hypothesis is used.

## Previous-root owner reconstruction, as printed by #check

```text
AspisRefine.State.Fold7.previous_endpoint_owner_iff7 : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
  (previous current : AspisRefine.Payment.Execution21)
  (row : AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost previous)
  (committed : previous.RootSuccess)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (computed :
    AspisRefine.State.Log5.processTrace5 program accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log))
  (thread : current.pre = previous.post) (account : AspisX2.solana_account_info.AccountInfo),
  account.owner = (current.pre account.key).copied_owner ↔
    account.owner =
      (AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost previous.pre log account.key).copied_owner
AspisRefine.State.Fold7.previous_endpoint_owner_not_identified7 : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (post : AspisX2.WriteDataPostState) (writeRow : AspisContracts.AccountWriteBoundary.poolWriteData post)
  (invoke : AspisX2.InvocationSemantics) (entry : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (entry key).copied_data.deref)
  (owner : solana_pubkey.Pubkey) (nextAccounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (index : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo)
  (passed : nextAccounts.index_usize index = Aeneas.Std.Result.ok account) (different : owner ≠ account.owner)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (shape : log.all AspisRefine.State.MarkerSize32.noPool = Bool.true)
  (computed :
    AspisRefine.State.Log5.processTrace5 program accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log))
  (ix : AspisX2.solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey),
  ∃ writePost previous current,
    AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame invoke AspisRefine.Pool.Faithful31.identityUnsigned ∧
        AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed
            AspisRefine.Pool.Faithful31.identityUnsigned writePost previous ∧
          previous.RootSuccess ∧
            current.pre = previous.post ∧
              (AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key =>
                  (previous.pre key).copied_data.deref) ∧
                nextAccounts.index_usize index = Aeneas.Std.Result.ok account ∧
                  (∀ (key : solana_pubkey.Pubkey), (previous.pre key).copied_data = (entry key).copied_data) ∧
                    ¬account.owner = (current.pre account.key).copied_owner
```

The equivalence's right side is the remaining observation:

```lean
account.owner =
  (fold unsigned signed verifier writePost previous.pre log account.key).copied_owner
```

The adopted runtime row rewrites `previous.post` to that fold. The threading equation rewrites `current.pre` to `previous.post`. Neither states that the current AccountInfo's owner was read from that endpoint. Byte-borrow reconstruction observes bytes only. Copy-one visibility observes the returned copy at its selected CPI boundary; it is not a universal observation of the next root's AccountInfo.owner. The existing round-6 `fresh_plan_excludes_occupied` still takes precisely that ownerRead equation as a local premise.

`previous_endpoint_owner_not_identified7` reuses P1-ACC round 32's interface test on a supplied actual successful processor log with no Pool calls. It retains RootSuccess, RuntimeFaithfulPool6, literal root threading, the entry byte-borrow row, the checked-WRITE row, and the verifier frame while allowing the next passed account's metadata owner to disagree with its physical entry owner. The source log is retained; byte data on previous entry is unchanged. The unsigned/signed interpretations are unchanged. The owner-preserving WRITE interpretation retains the existing checked-WRITE contract, and the identity verifier interpretation satisfies its frame. This extends the round-32 test to the general processor endpoint row and an explicitly threaded next root.

**Limits of this interface test:** it is conditional on the supplied successful no-Pool-call log and unequal owner values. It does not construct such a successful source fixture, establish simultaneous validity of all actual validator observations, or prove the requested marker theorem false. The threaded current root is structural, with no claimed successful emitted processor execution. This is not the “handler can mutate an existing marker” source witness on which the brief instructs the lane to stop. No such witness was found or compiled.

A question was sent asking for the name/path of any already-adopted physical entry-owner row. No answer was incorporated in this record. No approval was inferred and no new entry-owner contract was adopted.

## Every premise and its status

The full elaborated statements are above and in STATE-ROUND7-CHECKS.md. All source equations and local observations are explicit arguments, not adopted trust rows.

| Premise | Full content / status |
| --- | --- |
| `metas` / `metaContract` | **Reused adopted SDK contract**, `AspisContracts.SdkInstructionBuilders.poolAccountMeta`; full definition below. Used to derive read-only metas. |
| `boundary` | **Reused adopted form-6 contract**, `AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke`; full definition below. The same `invoke` is used by `frame`. |
| `frame` | **Reused adopted runtime frame**, `AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier`; full definition below. The same `verifier` interpretation occurs in the fold. |
| verifier `computed` | **Local source observation**: the literal verifyTrace successful result printed above, for the actual supplied parameters and `initial`. It supplies no preservation conclusion. |
| owner equivalence `row` | **Adopted** `AspisContracts.RuntimeFaithfulPool6`, unchanged definition in AspisStateRuntime6.lean, applied to the previous selected occurrence and the same four primitive interpretations. |
| `committed` | **Local occurrence observation**, `previous.RootSuccess`. |
| owner `computed` | **Local source observation**, `Log5.processTrace5 program accounts data [] = .ok (.Ok (),log)`, with the actual computed log. |
| `thread` | **Reused state-threading equation**, `current.pre = previous.post`, supplied explicitly. Not derived from the per-root endpoint row. |
| `writeRow` | **Reused adopted checked-WRITE boundary**, `AspisContracts.AccountWriteBoundary.poolWriteData post`; full definition below. Used only by the interface test. |
| `borrow` | **Reused adopted byte-read boundary**, `AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (entry key).copied_data.deref)`; full definition below. Used only by the interface test. |
| `passed` | **Local account-index observation**, `Slice.index_usize nextAccounts index = .ok account`. |
| `different` | **Interface-test condition**, `owner ≠ account.owner`. It is not an adopted row or a preservation theorem premise. |
| `shape` | **Interface-test condition**, `log.all noPool = true`. `noPool` is the unchanged round-32 Boolean: pool entry = false, verifier or WRITE = true. It does not assume marker preservation. It restricts only the interface test, not the verifier stage theorem. |
| data/type arguments | Arbitrary typed source inputs, primitive interpretations, physical states, root syntax, logs, instruction and signer lists; no hidden assertions about markers or writable sets. |
| `ownerRead` | **Unresolved local observation**, not assumed in either new theorem and not adopted as a new row. The positive fresh-planner exclusion from round 6 remains conditional on it. |
| RuntimeAtomic6 | **Named unadopted hypothesis, with the owner.** It is unused in round 7. No rollback result is promoted to an unconditional result. |

The reused primitive contracts in full (unchanged source, not new axioms):

`contracts/SdkInstructionBuilders_poolAccountMeta.lean`:

```lean
def _root_.AspisContracts.SdkInstructionBuilders.poolAccountMeta : Prop :=
  (∀ key signer, solana_instruction.account_meta.AccountMeta.new key signer =
    .ok {pubkey := key, is_signer := signer, is_writable := true}) ∧
  (∀ key signer, solana_instruction.account_meta.AccountMeta.new_readonly key signer =
    .ok {pubkey := key, is_signer := signer, is_writable := false})
```

`contracts/RuntimeCpi_RuntimeReturnData_invokeForReturnData.lean`:

```lean
def _root_.AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
    (invoke : InvocationSemantics) : Prop :=
  ∀ instruction infos,
    account_write.invoke_for_return_data_v1 instruction infos = invoke instruction infos none
```

`contracts/RuntimeCpi_poolInvokeFrame.lean`:

```lean
def _root_.AspisContracts.RuntimeCpi.poolInvokeFrame
    (invoke : InvocationSemantics) (post : InvocationPostState) : Prop :=
  ∀ instruction infos initial returned before,
    invoke instruction infos initial = .ok (.Ok returned) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos before key = before key
```

`contracts/S2TrustedSdkBorrow_poolTryBorrowDataBytes.lean`:

```lean
def _root_.AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
    (data : solana_pubkey.Pubkey → Slice U8) : Prop :=
  ∀ a guard release bytes,
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard,release) →
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
    bytes = data a.key
```

`contracts/AccountWriteBoundary_poolWriteData.lean`:

```lean
def _root_.AspisContracts.AccountWriteBoundary.poolWriteData
    (post : WriteDataPostState) : Prop :=
  ∀ account start stop bytes before,
    start.val ≤ stop.val → stop.val - start.val = bytes.val.length →
    stop.val ≤ (before account.key).copied_data.deref.val.length →
    account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ()) →
    let after := post account start stop bytes before
    (after account.key).copied_owner = (before account.key).copied_owner ∧
    (after account.key).copied_lamports = (before account.key).copied_lamports ∧
    (after account.key).copied_data.deref.val =
      (before account.key).copied_data.deref.val.take start.val ++ bytes.val ++
        (before account.key).copied_data.deref.val.drop stop.val ∧
    ∀ key, key ≠ account.key → after key = before key
```

RuntimeFaithfulPool6 is cited unchanged from `../lean/refine/AspisStateRuntime6.lean`; the complete formula and four shared interpretations remain in STATE-ROUND6-STATEMENTS.md. `previous_endpoint_owner_iff7` uses it literally. RuntimeAtomic6 remains a named **unadopted** hypothesis and is not used.

## Validation, reuse and exact receipts

Only the two new Lean files were compiled, each once, through fv_slot on X20, budget 60 seconds, default 8 GiB, no swap, Lean 4.36.0-rc2. Both passed first compilation. Verifier output has unused simp/tactic warnings; no errors. The complete `#check` and `#print axioms` outputs are preserved in STATE-ROUND7-CHECKS.md and STATE-ROUND7-COMPILES.json.

| Source | SHA256 | Attempt | Exit | Wall | Peak RSS KiB |
| --- | --- | --- | --- | --- | --- |
| AspisStateOwnerEndpoint7.lean | `165fb1474b1f013fa7b94bbf53bf1c1cde57161a5a347ebd525070eb37689e70` | STATE1-r7-owner-01 | 0 | 0:04.11 | 4680848 |
| AspisStateVerifierFold7.lean | `7240f132f4147109bc2641165a75c2d7d6f95c2f86b4820006b13398e836ad1a` | STATE1-r7-verifier-01 | 0 | 0:25.74 | 4761508 |

Every compile record contains the literal expanded LEAN_PATH in both LEAN_PATH fields and in the recorded command. STATE-ROUND7-compile.sh, collect.py and record.py are included. The record validator rejects planted wrong hashes, sorryAx inventories and nonliteral LEAN_PATH before accepting the real records. Two local metadata-reader corrections handled the historical reuse file's mixed entry schemas; neither invoked Lean.

STATE-ROUND7-REUSE.json freshly hashes 1,131 unchanged repository import sources and matches them to STATE round 6 or P1-ACC round 32 receipt chains. The existing AspisMarkerEntryOwner32.olean.new cache file was copied byte-for-byte into the lane's out directory under its import filename, with source SHA256 checked against P1-ACC-r32-owner-3; it was not recompiled. Its object hash and both paths are recorded. Existing raw emission/library objects stay on the established X20 chains. This was focused compilation against cached dependencies, not a full coherent replay.

STATE-ROUND7-AXIOMS.json records eight final theorem inventories. No sorryAx or new axiom occurs; all 75 distinct inventory names already occur in STATE-ROUND6-AXIOMS.json or P1-ACC-ROUND32-EXTERNALS.json after optional AspisX2 namespace qualification. This retains the existing emitted externals; it does not discharge them.

No package replay, unchanged Lean rerun, emission, Rust/SBF build, wallet action or key cleanup ran. Host mutations stayed in W/state-1, apart from fv_slot's normal receipt output.

## What remains for the one requested deliverable

1. Supply or derive the actual entry-owner observation needed by the common fresh-planner exclusion, including the payer exclusion where System builders mark both payer and target writable. The previous-root endpoint equality transports that observation but cannot supply the missing metadata read equation. Do not treat the interface test as an actual Solana counterexample.
2. Complete source-derived exclusion of every existing marker from every System creation target, token writable account and direct WRITE target across AS8I, AS8C, AS8D and ASQ8. Address authentication and distinct indices must be combined with the physical account type/byte observations; no assumed disjointness is acceptable. The round-6 fresh-planner lemma and the reused terminal index/disjointness lemmas are local pieces, not this all-handler invariant.
3. Establish each direct WRITE's checked bounds at its actual fold predecessor, including created-account copies and intervening CPIs. The existing WRITE boundary constrains only checked occurrences; a source length guard cannot silently be applied to an unrelated physical length.
4. Compose those derived cases with the now-compiled verifier case over each actual round-5 handler log, then apply adopted RuntimeFaithfulPool6 to the committed successful root. The requested theorem's #check does not yet exist.

Explicitly out of scope: **MARKER-SIZE for the new marker (P1-ACC round 33), sequence induction, NULLIFIER composition**. One-note/one-nullifier extraction and binding, vault conservation/CUSTODY-TRACE20, and deposit correctness stay with their designated lanes.
