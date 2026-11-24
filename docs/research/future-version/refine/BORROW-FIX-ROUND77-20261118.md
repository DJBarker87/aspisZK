# BORROW-FIX round 77 — checkpoint reuse branch

Status: target not yet established.

[`checkpoint_reuse77`](../lean/refine/AspisCheckpointReuse77.lean:8) proves one missing handler step, the `ProgramOwnedZeroed` reuse branch of `create_checkpoint_account_if_needed_v1`. It returns `none` and the unchanged runtime for arbitrary runtime instance, program, accounts, plan and runtime. It is a local source-helper theorem; it has no hypotheses. Its complete statement is:

```lean
theorem checkpoint_reuse77 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (runtime : R) :
    pair_forest.create_checkpoint_account_if_needed_v1 inst program accounts planned
      processor.FreshPdaPreparationV1.ProgramOwnedZeroed runtime = .ok (.Ok none, runtime)
```

This is the reuse branch only: it does not establish that the planner selects that branch, that the account is zeroed and rent-exempt, or that writes succeed. It does not establish a System CPI. Owner item 32 adopts row R; item 33 adopts the array rows. Neither is used to derive a physical call-tree claim here.

The requested `checkpoint_run_success77` is not established. The wire and table gates of round 74, payer and lane views of round 75, decoder and roots of round 73 and master boundary of round 76 remain separate. In particular, `plan_checkpoint57` and `plan_value60` describe an already successful plan; they do not establish its success. Positive alias-free planning, the pure plan and encodings, fresh-PDA preparation, the zeroed-data check and write observations must still be joined over the same table. `checkpoint_run_stored60` consumes a successful handler run and cannot supply it. No counterexample is claimed.

## Item 31 scope

The composed withdrawal witness was not reached. `joint_load64` still requires a successful checkpoint run and its remaining observation and validity premises; the later withdrawal stages and a common table are not composed. Item 31 remains suspended. Next establish the positive planning and zeroed/write steps from the named source observations, then join the handler before composing the withdrawal.

The [compile receipts](BORROW-FIX-ROUND77-20261118-evidence/COMPILES.json) and [ordered search path](BORROW-FIX-ROUND77-20261118-evidence/LEAN-PATH.txt) record X21 pin `25693841f3e`. Attempt 01 failed to reduce the branch by `rfl`; attempt 02 changed the proof to unfold the preparation equality and passed. Each attempt used its own eight-GiB, zero-swap scope; no unchanged failed compile was repeated. Existing dependency objects were reused. The successful output includes the standard logical axioms and pinned emission externals; Pubkey operations are SdkTypeModels, Rc, RefCell and account operations S2TrustedSdkBorrow, slice comparison CoreArraySliceOps, Rent and System operations the corresponding SDK and runtime rows. The printed closure includes declarations from the unused creation branch and does not show those calls were reached. No background job remains.

landing check exits 0.

Status: target not yet established.
