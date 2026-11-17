# STATE round 2 — marker image provenance and last-write effect

Status: target not yet established.

The requested sequence theorem is **not complete**. This pass advances the first obligation in the requested order. It does not replace the missing source preservation results with assumptions. No new transaction model or runtime trust row is introduced.

## Completed scope

`AspisStateMarkerPost.lean` connects the successful emitted terminal to the exact marker payload's nullifier, the emitted encoder, and the actual final account-write call. This covers both transfer and withdrawal branches. The planner's output image is preserved by the creation helper, rather than supplied independently. The physical last-boundary theorem proves full image replacement on a 208-byte immediate predecessor, preserves its owner and lamports, and leaves every other address unchanged.

This is encoding provenance, not encoding correctness: `encode payload = ok (Ok image)` has not yet been shown to imply `page_bytes_are_zero image = ok false` and `decode image = ok (Ok payload)`. No assertion that an unrelated image records this nullifier is used as a hypothesis.

`AspisStateWriteModel.lean` constructs a total byte-replacement model for the reused write row. Its lost-write violator rejects an identity post-state on a successful, different marker image. Its oversized-account lemma shows why the 208-byte predecessor premise matters: a longer account keeps a suffix and cannot equal the 208-byte image.

## Rows and every assertion premise

All data parameters in the full signatures below are arbitrary. The following are the entire assertion inventory for the new results; the imported round-1 theorem is not applied by these proofs.

**WRITE-DATA — reused**, `boundary : AspisContracts.AccountWriteBoundary.poolWriteData post`. Full statement (from `contracts/AccountWriteBoundary_poolWriteData.lean`):

```lean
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

Satisfiability: `write_row_and_size_satisfiable` gives a joint physical model of WRITE-DATA and MARKER-SIZE. `byte_write_row_satisfiable` constructs `byteWriteModel` for arbitrary inputs, independently of SDK success. Violator: `lost_write_violates_row`, conditional on an observed successful marker write with a different image, proves the identity-state model violates this row. This is a semantic countermodel, not a source path losing the write.

**MARKER-SIZE — new local observation premise, NOT a runtime trust row**:

```lean
(before account.key).copied_data.deref.val.length = 208
```

`before` is the state immediately before the last marker boundary. It is not claimed to be the transaction entry or source preparation snapshot. `oversized_marker_retains_suffix` proves the violator for weakening this to a lower bound. The source-to-physical transport of this exact size across creation, verifier, settlement and preceding writes remains open for the complete STATE theorem. P1-ACC's existing withdrawal composition is not silently generalized to transfers.

**DIFFERENT-IMAGE — new countermodel observation premise, only in the violator**:

```lean
(before account.key).copied_data.deref.val ≠ image.val
```

It identifies a nontrivial lost write. It is not a hypothesis of any positive source or physical result.

**OVERSIZED — new countermodel observation premise, only in the size violator**:

```lean
208 < (before account.key).copied_data.deref.val.length
```

It is incompatible with MARKER-SIZE deliberately: these are separate positive/negative cases, not asserted jointly.

**SOURCE-PLAN — reused kind of successful emitted observation**:

```lean
nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program account payload =
  .ok (.Ok planned)
```

**SOURCE-PREPARE — reused kind of successful emitted observation**:

```lean
pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
  .ok (.Ok (layout,ready,plan,created),runtimeOut)
```

**SOURCE-TERMINAL — reused round-1 successful emitted observation**:

```lean
pair_forest.process_pair_forest_terminal_v1
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)
```

**SOURCE-WRITE — reused kind of successful SDK observation**:

```lean
account_write.write_account_data_v1 account 0#usize
  aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
  (Array.to_slice image) = .ok (.Ok ())
```

The four SOURCE equations are execution observations with their actual arguments, not replacement source-refinement rows. Their full quantifiers are in the printed signatures below. No joint existence of a successful terminal realisation under all still-open runtime rows is claimed. The complete theorem's requested joint satisfiability and per-row violator package remain incomplete. Only WRITE-DATA's model and the local lost-write/size negative results are supplied here.

## Reuse of round 21

`AspisTransactionRealisation21.lean` fits the required state, commit and rollback carrier and should be reused. `Execution21.Valid` sequences child pre/post states; `Thread21` sequences instruction roots; `TransactionRealisation21` links preprocessing, root success, commit, rollback, and a selected source call. Failed calls have their original state as `Execution21.post`. Failed transactions use `Transaction21.rolledBack`, explicitly allowing validator fee/nonce effects. Therefore full physical-state rollback equality to transaction entry must not be imposed indiscriminately; the marker owner/data projection needs preservation across preprocessing and rollback.

There is no replacement carrier here. Round 21's `SourceCall21` identifies the terminal helper, not `processor.process_instruction`; the required dispatcher proof must strengthen that connection. Cross-transaction endpoint threading is still needed. A sequence must include all intervening attempts and state-changing events. This pass does not assert that the round-21 carrier by itself supplies the missing Pool semantics or uniqueness.

## Exactly what remains, in requested order

1. Finish the first obligation: prove emitted marker codec correctness/nonzero and payload/address authentication; establish Pool ownership at the realised last-write predecessor and bind the last-write state to the successful terminal's physical endpoint, for transfers and withdrawals. Existing entry admission is not a post-state theorem.
2. Prove source noninterference for AS8I, AS8C, AS8D and terminal writes/CPI trees at every other consumed marker, including aliases and all successful branches. Prove marker owner/data preservation for preprocessing, failed calls, failed transactions and other owning-program invocations under precisely stated runtime semantics. No source preservation obligation has been adopted as a row.
3. Compose the actual dispatcher and `processor.process_instruction` with those results.
4. Reuse round 21's ordered realisation and prove cross-transaction induction yielding distinct nullifiers in one fixed Pool scope; provide joint satisfiability and a violator for every substantive runtime row actually used.

No compiled source marker-removal/rewrite witness was found; no exhaustive preservation proof is claimed. Source reads of `nullifier.rs`, `pair_forest.rs`, and `processor.rs` were checked against `ea976ef67b6`: their working-tree bytes are unchanged from that pin. No source tests, emissions or old Lean modules were rerun. No source files or wallet keys were changed.

Out of scope: one note/one nullifier (both-spend extraction, campaign theorem, commitment binding; zk-11), vault conservation (P1-ACC round 21 CUSTODY-TRACE20), and deposit correctness.

## Printed statements and evidence

The full successful `#check` output and axioms audits follow after compilation. `terminal_marker_last_write` composes source provenance with the last-boundary effect, universally over its explicitly local 208-byte predecessor. Round 1 admission is reused by receipt only: `STATE1-admission-08`, SHA256 `67847dbb7175f3a8e19fa4e0dc33a036679bb8fd4ba6f557ae9736ddd554508c`, exit 0, 3.26 seconds, peak RSS 2,759,200 KiB, swaps 0, recorded in `STATE-ROUND1-COMPILES.json`. Its bytes were not changed or recompiled.


### AspisStateWriteModel

```text
AspisRefine.State.byte_write_row_satisfiable : AspisContracts.AccountWriteBoundary.poolWriteData
  AspisRefine.State.byteWriteModel
AspisRefine.State.write_row_and_size_satisfiable : ∀ (account : AspisX2.solana_account_info.AccountInfo)
  (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize),
  ∃ post before,
    AspisContracts.AccountWriteBoundary.poolWriteData post ∧ (↑(before account.key).copied_data.deref).length = 208
AspisRefine.State.lost_write_violates_row : ∀ (before : AspisX2.PhysicalAccountState)
  (account : AspisX2.solana_account_info.AccountInfo) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (size : (↑(before account.key).copied_data.deref).length = 208)
  (different : ↑(before account.key).copied_data.deref ≠ ↑image)
  (success :
    AspisX2.account_write.write_account_data_v1 account 0#usize
        AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES image.to_slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  ¬AspisContracts.AccountWriteBoundary.poolWriteData fun x x_1 x_2 x_3 state => state
AspisRefine.State.oversized_marker_retains_suffix : ∀ (post : AspisX2.WriteDataPostState)
  (row : AspisContracts.AccountWriteBoundary.poolWriteData post) (before : AspisX2.PhysicalAccountState)
  (account : AspisX2.solana_account_info.AccountInfo) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (larger : 208 < (↑(before account.key).copied_data.deref).length)
  (success :
    AspisX2.account_write.write_account_data_v1 account 0#usize
        AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES image.to_slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  ↑(post account 0#usize AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
            image.to_slice before account.key).copied_data.deref ≠
    ↑image
```

### AspisStateMarkerPost

```text
AspisRefine.State.planner_encodes_payload : ∀ (program : solana_pubkey.Pubkey)
  (account : AspisX2.solana_account_info.AccountInfo)
  (payload : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
  (planned : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (h :
    AspisX2.nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program account payload =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok planned)),
  AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok planned.encoded_marker)
@AspisRefine.State.preparation_encodes_nullifier : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.TerminalInputsV1) (rent : AspisX2.solana_rent.Rent) (runtime runtimeOut : R)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (ready : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1) (created : Option Aeneas.Std.Usize)
  (h :
    AspisX2.pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, ready, plan, created), runtimeOut)),
  ∃ payload,
    inputs.request.public.nullifier = Aeneas.Std.Result.ok payload.nullifier ∧
      AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ready.encoded_marker)
AspisRefine.State.terminal_marker_image : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (h :
    AspisX2.pair_forest.process_pair_forest_terminal_v1
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 program accounts data slot
        rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), runtimeOut)),
  ∃ inputs layout payload image account,
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      inputs.request.public.nullifier = Aeneas.Std.Result.ok payload.nullifier ∧
        AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok image) ∧
          accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
            AspisX2.account_write.write_account_data_v1 account 0#usize
                AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES image.to_slice =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
AspisRefine.State.marker_last_write : ∀ (post : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post) (before : AspisX2.PhysicalAccountState)
  (account : AspisX2.solana_account_info.AccountInfo) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (size : (↑(before account.key).copied_data.deref).length = 208)
  (h :
    AspisX2.account_write.write_account_data_v1 account 0#usize
        AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES image.to_slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  have after :=
    post account 0#usize AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      image.to_slice before;
  (after account.key).copied_owner = (before account.key).copied_owner ∧
    (after account.key).copied_lamports = (before account.key).copied_lamports ∧
      ↑(after account.key).copied_data.deref = ↑image ∧
        ∀ (key : solana_pubkey.Pubkey), key ≠ account.key → after key = before key
AspisRefine.State.terminal_marker_last_write : ∀ (post : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (h :
    AspisX2.pair_forest.process_pair_forest_terminal_v1
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 program accounts data slot
        rent runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), runtimeOut)),
  ∃ inputs layout payload image account,
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      inputs.request.public.nullifier = Aeneas.Std.Result.ok payload.nullifier ∧
        AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok image) ∧
          accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
            AspisX2.account_write.write_account_data_v1 account 0#usize
                  AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                  image.to_slice =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
              ∀ (before : AspisX2.PhysicalAccountState),
                (↑(before account.key).copied_data.deref).length = 208 →
                  have after :=
                    post account 0#usize
                      AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                      image.to_slice before;
                  (after account.key).copied_owner = (before account.key).copied_owner ∧
                    (after account.key).copied_lamports = (before account.key).copied_lamports ∧
                      ↑(after account.key).copied_data.deref = ↑image ∧
                        ∀ (key : solana_pubkey.Pubkey), key ≠ account.key → after key = before key
```

Final compiles: `STATE1-r2-post-06` (exit 0, 1.69 s, peak RSS 2,763,400 KiB, swaps 0) and `STATE1-r2-model-04` (exit 0, 1.16 s, peak RSS 2,743,348 KiB, swaps 0). Both use the default 8 GiB cap, no swap, and the recorded X20 LEAN_PATH. Exact source SHA256s, commands, complete receipts and failed development attempts are in `STATE-ROUND2-COMPILES.json`; the successful axioms inventories are in `STATE-ROUND2-AXIOMS.json`. Both final stdout logs have no errors, warnings or `sorryAx`; imported emitted externals remain and are not discharged by this audit. Ten focused attempts total; no unchanged module was compiled.

Final source hashes:

| File | SHA256 |
| --- | --- |
| `AspisStateMarkerPost.lean` | `28afbb9b893456dc4b18af51c2620ec6de412cac366b5a35413d544f0ccb487e` |
| `AspisStateWriteModel.lean` | `0b8d19db7870050e7c5ac4fd6b2beb6a352cdff39aef3b73e6ecabcff967e500` |

Integration baseline: `future-version` was merged first, fast-forwarding this lane to `db290c7d6314888553897a126126d593c7eb5f79` (round 1 landed). Later movement of the shared `future-version` ref is not a change to this compilation baseline. During development, attempt `STATE1-r2-post-04` waited for shared slot locks; no other lane's processes, locks, limits or files were modified. All task scripts are retained beside this record. Host task writes stayed in `W/state-1`, apart from the standard `fv_slot` receipts.
