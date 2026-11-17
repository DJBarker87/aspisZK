# STATE round 1 — incomplete admission refinement

Status: target not yet established.

The requested deliverable is **not complete**. There is no compiled theorem here that two committed terminal instructions in a persistent sequence have distinct nullifiers. No source preservation obligation has been turned into a trust row, and no runtime row is adopted by this record.

## Compiled result and exact scope

`AspisStateMarkerAdmission.lean` proves a local result on the emitted Pool, covering both private-transfer and withdrawal terminal calls: a successful terminal preparation classified its actual marker account before creation, and that account cannot have been Pool-owned with a nonzero image at entry. The theorem retains the successful input loader, preparation and marker-index equations, so its witness cannot be an unrelated fresh account.

`Occupied` is explicitly the stronger nonzero-image predicate printed below. It is **not** a decoder theorem and does not assert that arbitrary nonzero bytes record a nullifier. Pool-owned zeroed accounts are admissible in the source, so “Pool-owned” alone cannot define a consumed marker.

The result stops at `pair_forest.process_pair_forest_terminal_v1`. It does not prove dispatch from `processor.process_instruction`, physical marker creation/poststate, preservation of existing markers, transaction commit/rollback, reachability, or uniqueness over a sequence. It must not be cited as the requested double-spend theorem.

Final compile: `STATE1-admission-08`, exit 0, wall 3.26 seconds, peak RSS 2,759,200 KiB, swaps 0, default 8 GiB cap and no swap. Source SHA256: `67847dbb7175f3a8e19fa4e0dc33a036679bb8fd4ba6f557ae9736ddd554508c`. Exact command, cgroup peak, limits, all receipts and the failed development attempts are in `STATE-ROUND1-COMPILES.json`. The final compile has no errors or warnings. All four axioms lists are in `STATE-ROUND1-AXIOMS.json`; no `sorryAx` and no new global axiom occurs. These lists still include emitted SDK/runtime externals: an axioms audit is not their discharge.

## Full printed definitions and theorem statements

```text
def AspisRefine.State.Occupied : (program : solana_pubkey.Pubkey) →
  (state : AspisX2.PhysicalAccountState) → (key : solana_pubkey.Pubkey) → Prop :=
fun program state key =>
  (state key).copied_owner = program ∧
    AspisX2.history.page_bytes_are_zero (state key).copied_data.deref = Aeneas.Std.Result.ok Bool.false
AspisRefine.State.classifier_excludes_occupied : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (state : AspisX2.PhysicalAccountState)
  (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (state key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (account : AspisX2.solana_account_info.AccountInfo)
  (ownerRead : account.owner = (state account.key).copied_owner)
  (preparation : AspisX2.nullifier.NullifierMarkerPreparationV1)
  (accepted :
    AspisX2.nullifier.classify_nullifier_marker_account_v1 program account =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok preparation)),
  ¬AspisRefine.State.Occupied program state account.key
AspisRefine.State.plan_has_classifier : ∀ (program : solana_pubkey.Pubkey)
  (account : AspisX2.solana_account_info.AccountInfo)
  (payload : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (planned : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (h :
    AspisX2.nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program account payload =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok planned)),
  ∃ preparation,
    AspisX2.nullifier.classify_nullifier_marker_account_v1 program account =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok preparation)
@AspisRefine.State.prepare_has_classifier : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.TerminalInputsV1) (rent : AspisX2.solana_rent.Rent) (runtime runtimeOut : R)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1) (created : Option Aeneas.Std.Usize)
  (h :
    AspisX2.pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), runtimeOut)),
  ∃ account preparation,
    accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
      AspisX2.nullifier.classify_nullifier_marker_account_v1 program account =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok preparation)
AspisRefine.State.terminal_admission : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (state : AspisX2.PhysicalAccountState)
  (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (state key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (ownerRead :
    ∀ (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize i = Aeneas.Std.Result.ok account → account.owner = (state account.key).copied_owner)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (h :
    AspisX2.pair_forest.process_pair_forest_terminal_v1
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 program accounts data slot
        rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), runtimeOut)),
  ∃ inputs layout marker plan created rt1 account,
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.prepare_terminal_marker_v1
            AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 program accounts inputs
            rent runtime =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), rt1) ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
          ¬AspisRefine.State.Occupied program state account.key
```

## Every logical premise of the compiled result

The parameters `state`, `program`, `accounts`, `data`, `slot`, `rent`, and the two emitted runtime values are arbitrary data, not additional assertions. All assertions are the following named premises; the full composed theorem appears above.

**EQ — reused**, `eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq`:

```lean
∀ p q, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq p q =
  .ok (decide (p = q))
```

**BORROW — reused**, `borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (state key).copied_data.deref)`:

```lean
∀ a guard release bytes,
  solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard,release) →
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
  bytes = (state a.key).copied_data.deref
```

This is the existing success-only entry-snapshot row. It does not guarantee borrow success or describe refreshed reads across writes. It must not be imposed on two different states for the same successful fixed handle; `AspisPoolBorrowSnapshotScope.borrow_snapshots_agree` records that limitation.

**OWNER-READ — explicit entry reconstruction premise**, `ownerRead`:

```lean
∀ i account, Slice.index_usize accounts i = .ok account →
  account.owner = (state account.key).copied_owner
```

This is a state/input correspondence premise, not the runtime rule that only the owner may modify data. It is an explicit additional premise of this local theorem; no claim is made that P1-ACC already discharged this Pool-wide instance. Its singleton form in `classifier_excludes_occupied` is `account.owner = (state account.key).copied_owner`.

**SOURCE-SUCCESS — emitted execution observation**, `h`:

```lean
pair_forest.process_pair_forest_terminal_v1
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)
```

The two helper theorems have only the successful emitted planner/preparation equations printed above. Their classifier-success equations are conclusions derived by monadic inversion, not assumptions about implementation correctness.

## Runtime rows expected for the requested theorem

These are an outstanding interface inventory, **not hypotheses of a completed theorem**.

**PERSIST-STATE1 — NEW, proposed, owner adoption required.** Let a ledger trace contain all intervening transaction attempts, indexed `0 ≤ i < n`, with canonical physical account snapshots `pre i` and `post i` taken at the same transaction boundary. Its full statement is:

```text
∀ i : Nat, i + 1 < n → pre (i + 1) = post i.
```

Equality is extensional over all public keys and the entire `AccountCopyV1` (owner, lamports, data). Snapshots cannot be independently chosen for successive calls. Any intervening state-changing event must be represented in the trace, rather than omitted while asserting persistence. Entry account reconstruction is a separate obligation, not smuggled into this equality. No source property or nullifier uniqueness occurs in this row. This proposed row has not been compiled or adopted in this pass.

**ATOMIC-STATE1 — expected runtime class; no compiled formal instance yet.** On the same transaction-effect snapshots, with `committed i` the final transaction outcome, the desired rollback statement is:

```text
∀ i : Nat, i < n → ¬ committed i → post i = pre i.
```

The precise boundary for runtime fees and other validator effects needs to be fixed before claiming this as equality of full physical account states. Marker owner/data rollback can be stated on that projection without claiming unchanged fee accounting. This record does not claim a joint model of these unfinalized full-state rows.

**SIGNED-COPY-ONE — reused available CPI row**, not consumed by the admission theorem:

```lean
AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute :=
  ∀ instruction infos seeds index,
    account_write.invoke_signed_copy_v1 instruction infos seeds index =
      execute instruction infos seeds index
```

**COPY-ONE-STATE — reused available CPI row**, not consumed by the admission theorem:

```lean
AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute post :=
  ∀ instruction infos seeds index copy account before,
    execute instruction infos seeds index = .ok (.Ok copy) →
    Slice.index_usize infos index = .ok account →
    post instruction infos seeds before account.key = copy
```

Both definitions are in `contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean`. Its header explicitly says “No System instruction behaviour or handler correctness is included here.” They do not alone prove that creation assigns the requested owner, zeroes the requested allocation, authenticates PDA signer seeds, or prevents reassignment of an existing Pool account. A full named System/PDA semantics row (or a reused row that actually states those facts) remains to be supplied. It is not silently replaced by a marker-preservation premise.

**OWNER-WRITE — expected runtime rule, no formal instance used.** For a successful invocation by `actor`, canonical snapshots `before`, `after`, and any `key`, its marker-relevant full statement is:

```text
∀ actor before after key,
  SuccessfulRuntimeInvocation actor before after →
  actor ≠ poolProgram →
  (before key).copied_owner = poolProgram →
  (after key).copied_owner = poolProgram ∧
  (after key).copied_data = (before key).copied_data.
```

Here `SuccessfulRuntimeInvocation` must identify one executed program and its actual runtime input/output snapshots. This rule concerns owner and data; it must not be strengthened to prohibit incoming lamports. It does not prohibit the Pool itself from writing its accounts: that is exactly why the four Pool source paths still need proof. This schema has no compiled trace interpretation or adoption claim here.

## Satisfiability, violators, and source findings

Joint satisfiability and per-row violator lemmas requested for the **complete** theorem have **not** been produced. No claim that the incomplete runtime inventory is sufficient or jointly satisfiable is made. The compile receipts establish only the local conditional source theorems, and their axiom inventories are reported without promoting them to a complete source-to-runtime refinement.

No compiled source path removing or rewriting a consumed marker was found. This is not an exhaustive noninterference result. Source inspection saw the intended occupied-marker rejection and zero-only initialization checks. The source tests around `pair_forest.rs:6650-6770` check `NullifierAlreadyConsumed` on fixture replay; they were read, not rerun and not promoted to a Lean theorem.

The missing work is concrete: compose dispatcher reachability; establish the terminal marker payload/nullifier and authenticated address on entry; prove the physical last write records that payload and preserves all earlier markers; derive marker noninterference from each AS8I/AS8C/AS8D source path and their CPI traces; supply occurrence-scoped runtime reconstruction, creation/authority and rollback semantics; then prove the sequence induction and its satisfiability/violator package. Neither `terminal_admission` nor P1-ACC's withdrawal-only physical settlement result closes these obligations.

A fixed Pool/program scope must be explicit in that theorem: the marker address derivation includes the Pool address. This record does not assert global nullifier uniqueness across unrelated Pools.

## Out of scope

- “one note, one nullifier”: extraction on both spends, the campaign theorem and commitment binding; zk-11's lane.
- Vault conservation: depends on P1-ACC round 21 `CUSTODY-TRACE20`; not duplicated here.
- Deposit correctness.

No source files in `aspis-next` or the read-only `future-version` worktree were modified. Host writes were confined to `W/state-1` apart from the slot service's normal receipts. No wallet keys were created or removed.
