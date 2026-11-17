# STATE round 3 — marker size realisation finding

Status: target not yet established.

The requested marker post-state theorem is **not delivered**. MARKER-SIZE is not discharged at the realised transaction endpoint. This record stops at that obligation; it does not assume its answer in a new row.

Merged `future-version` first (fast-forward to 57baad5d33ff31ad1b3dd56d8117288efa9e4c78). Branch: `aspis/state-20261117`.

## Finding and its limits

`terminal_source_size_countermodel` composes round 2's actual emitted terminal source path with **the unchanged round-21 realisation relation**. For any successful source run, it supplies a single-root committed realisation, the loaded request and its nullifier, the emitted encoding and final marker write, and a physical marker that starts Pool-owned at 208 bytes and ends Pool-owned at 209 bytes. No marker size observation is a premise.

The countermodel instantiates the explicitly open `atom`, `invoke`, and `rollback` semantics with `True`. Those are **countermodel definitions, not adopted runtime rows**, and must never be treated as validator semantics. This demonstrates that `TransactionRealisation21` alone does not transport the marker effect to the physical endpoint. It does NOT demonstrate a Rust/validator execution that resizes the marker. It is not a counterexample to a theorem with properly connected validator semantics. No actual source resize path has been found or compiled, so the user's requested source-path failure witness is not fulfilled in that stronger sense.

The exact source/physical gap is in `SourceCall21`: it equates program, data, accounts, source execution result and success, but does not identify the physical child tree with the emitted calls. `Execution21.Valid` threads whatever events its open predicates admit. `successful_source_arbitrary_endpoints` proves that this permits arbitrary physical endpoints even for a SINGLE selected root. The gap is therefore independent of other handlers, dispatcher composition, and sequence induction.

The existing AccountWriteBoundary and CPI contracts relate successful SDK operations to their own post-state functions. Neither `SourceCall21` nor `TransactionRealisation21` mentions those functions. Merely carrying those rows beside the relation would not identify their post-state with the selected root or transaction endpoint. This pass does not assert or prove joint satisfiability of all adopted rows with the countermodel.

## Source size chain inspected, not discharged

At pin ea976ef67b6, `nullifier.rs` classification requires exactly 208 bytes on the Pool-owned path (lines 232–256). The System-owned path requires empty data and enters creation. The existing `marker_creation_physical` theorem links the final copied creation account to the ordered System CPI post-state and derives length 208 via the source recheck. `terminal_writes_physical` proves that the final lane/page/marker writes preserve lengths even with aliases, but retains the created-length-to-current-state shortcut premise. The verifier frame establishes read-only effects. Transport across settlement and occurrence-level binding into the selected physical root still need composition.

The read-only aspis-next worktree was at dd3a383a63f81e33cd14c9b36a846dd8580a1aa7; `git diff ea976ef67b6 HEAD -- programs/aspis-pool/src/{nullifier,pair_forest,processor}.rs` was empty. No source was edited, emitted, rebuilt or tested. There is no claim here that a source size check is absent.

## Theorems exactly as printed by #check

```text
AspisRefine.State.successful_source_arbitrary_endpoints : ∀ (r : AspisRefine.Payment.PaymentRun19)
  (success : AspisRefine.Payment.HandlerSuccess19 r) (before after : AspisX2.PhysicalAccountState),
  ∃ t,
    AspisRefine.Payment.TransactionRealisation21 (fun x x_1 => True) (fun x x_1 x_2 x_3 x_4 x_5 x_6 => True)
        (fun x x_1 x_2 x_3 => True) r t ∧
      t.committed = Bool.true ∧ t.instructions.length = 1 ∧ t.entry = before ∧ t.after = after
AspisRefine.State.terminal_source_size_countermodel : ∀ (r : AspisRefine.Payment.PaymentRun19)
  (success : AspisRefine.Payment.HandlerSuccess19 r),
  ∃ t inputs layout payload image account,
    AspisRefine.Payment.TransactionRealisation21 (fun x x_1 => True) (fun x x_1 x_2 x_3 x_4 x_5 x_6 => True)
        (fun x x_1 x_2 x_3 => True) r t ∧
      t.committed = Bool.true ∧
        t.instructions.length = 1 ∧
          AspisX2.pair_forest.load_terminal_inputs_v1 r.program r.accounts r.data =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
            inputs.request.public.nullifier = Aeneas.Std.Result.ok payload.nullifier ∧
              AspisX2.aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok image) ∧
                r.accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
                  AspisX2.account_write.write_account_data_v1 account 0#usize
                        AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                        image.to_slice =
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
                    (t.entry account.key).copied_owner = r.program ∧
                      (↑(t.entry account.key).copied_data.deref).length = 208 ∧
                        (t.after account.key).copied_owner = r.program ∧
                          (↑(t.after account.key).copied_data.deref).length = 209
```

## Every premise, marked new or reused

Both new theorems have exactly one assertion premise, **SOURCE-TERMINAL — reused**:

```lean
success : HandlerSuccess19 r
-- Full expansion:
pair_forest.process_pair_forest_terminal_v1
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  r.program r.accounts r.data r.slot r.rent r.before = .ok (.Ok (),r.after)
```

`r : PaymentRun19` is data: program, account slice, instruction bytes, slot, rent, and before/after emitted runtime values. `before after : PhysicalAccountState` in the helper are arbitrary data, not endpoint observations. The final theorem constructs its endpoints using `sizedState` with list lengths 208 and 209, proving their bounds for either platform word size. Commit, single-root length, loaded request, marker index, encoding, final write success, owner and both physical lengths are conclusions.

**New assertion premises: none. New runtime trust rows: none. MARKER-SIZE: neither assumed nor discharged.** The premise is conditional on successful emitted execution; this pass does not construct an unconditional successful terminal fixture. The usual emitted external axioms remain, enumerated in STATE-ROUND3-AXIOMS.json; no new global axiom or sorryAx occurs in the clean receipt. The countermodel is an interface violator, not a satisfiability package for the requested positive theorem.

## Validation and reuse

Final attempt: STATE1-r3-size-finding-05, exit 0, wall 1.83 seconds, maximum RSS 4,675,104 KiB, swaps 0, default MemoryMax 8 GiB and MemorySwapMax 0. Source SHA256: `ca26ce6509118613b89ef07672d4055c6543ec314c6648ce29be3a2c6b7f95c1`.

All five development receipts, input hashes, exact command/search path, resource receipts and failure explanations are in STATE-ROUND3-COMPILES.json. The missing-cache-path failure was fixed by adding the existing P1-ACC X20 object directory, without compiling its dependencies. The simplification failure was repaired using symbolic list lemmas and `simp only`; no recursion or memory limit was raised.

Unchanged source receipts reused without rerun:

- `AspisStateMarkerAdmission.lean`: `STATE1-admission-08`, `STATE-ROUND1-COMPILES.json`, SHA256 `67847dbb7175f3a8e19fa4e0dc33a036679bb8fd4ba6f557ae9736ddd554508c`.
- `AspisStateMarkerPost.lean`: `STATE1-r2-post-06`, `STATE-ROUND2-COMPILES.json`, SHA256 `28afbb9b893456dc4b18af51c2620ec6de412cac366b5a35413d544f0ccb487e`.
- `AspisStateWriteModel.lean`: `STATE1-r2-model-04`, `STATE-ROUND2-COMPILES.json`, SHA256 `0b8d19db7870050e7c5ac4fd6b2beb6a352cdff39aef3b73e6ecabcff967e500`.
- `AspisTransactionRealisation21.lean`: `P1-ACC-r21-realisation-2`, `P1-ACC-ROUND21-COMPILES.json`, SHA256 `68d5f381757e84b8b896c45b2f8124ee0d3272a419c7fffc6a74f501f276c1ed`.

The final module imports the cached dependency closure; it does not rebuild it. Additional X20 base dependencies use the environment-of-record caches. Host writes were confined to W/state-1, apart from fv_slot's own receipts. The host compile script is copied to evidence/aspis-extraction-20261112/state/round3/compile-round3.sh. No wallet keys were created, removed or changed.

## What remains

1. Bind the selected root's physical child events to the emitted System creation, read-only verifier, optional settlement and ordered final writes, using the adopted boundary post-state functions. This must be an operational source refinement, not a marker-size/effect observation premise or a validator predicate containing the desired marker conclusion.
2. Complete classification-to-entry and created-copy-to-write-predecessor ownership/208-byte transport for both transfer and withdrawal. Derive absence of an intervening resizing operation on that same physical trace.
3. Prove the marker encoder's nonzero and decoder properties and compose the final write with the realised committed endpoint. Those properties are not assumed here.
4. If “after the transaction” permits later instructions beyond the selected root, state and prove their preservation or constrain the transaction to the single call; round 21 allows multiple roots. The compiled countermodel already fails with one root, so this is a separate subsequent obligation.

Explicitly out of scope: preservation across the other handlers; dispatcher composition; sequence induction. Also unchanged from the prior briefs: one note/one nullifier (campaign extraction and commitment binding, zk-11); vault conservation (CUSTODY-TRACE20, not duplicated); deposit correctness.
