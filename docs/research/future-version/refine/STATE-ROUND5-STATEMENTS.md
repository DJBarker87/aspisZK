# STATE round 5 — computed all-handler logs; endpoint scope remains open

Status: target not yet established.

To zk-73, 17 November 2026. **The requested marker-preservation theorem is not
delivered.** There is no `#check` output for that theorem. The completed piece
is the computed ordered call/write log for all four emitted handlers, composed
through the emitted `processor.process_instruction`. The exact named
`RuntimeFaithful31` does not supply physical endpoint coverage for the other
three handlers or transaction rollback. It has not been extended or adopted here.

Branch `aspis/state-20261117` first fast-forwarded from `5b1359a2a9f` to
`future-version` `ed2ec052a97`. Prior prompts 1–4 and their common rules apply.
The read-only Pool emission used for the adapters has Funs SHA256
`af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13`, matching
P1-ACC round 30's input record. No Rust, emitted definition, existing contract,
wallet, or account key was changed.

## Completed source result, as printed by #check

```text
AspisRefine.State.Log5.process_success_logged : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8),
  AspisX2.processor.process_instruction program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) →
    ∃ log,
      AspisRefine.State.Log5.processTrace5 program accounts data [] =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log)
```

[STATE-ROUND5-CHECKS.md](STATE-ROUND5-CHECKS.md) preserves the complete successful
compiler stdout, including all 26 `#print axioms` outputs and helper signatures.
[STATE-ROUND5-AXIOMS.json](STATE-ROUND5-AXIOMS.json) separates the inventories.
There is no `sorryAx` in any final compiled declaration. Emitted externals remain
in those inventories; this is not an external-discharge claim.

The adapters use P1-ACC's `Logged28.logged`, `CallRecord`, `Combined30.Entry`,
`collect`, `write`, `rootWrites`, `Projects`, and projection-composition lemmas.
All seven runtime methods retain their actual instruction, ordered infos,
seeds, copy indices, returned result and runtime states. Direct WRITE events
retain their actual account, bounds, bytes and returned result. No log is an
assumption. The new adapters preserve the emitted control flow; their projection
theorems are checked against the original emitted definitions.

| Emitted path | Computed trace and proved correspondence |
| --- | --- |
| AS8I | `initializeTrace_simulation`: creation stage logged in its actual order; then `initializeWrites`, with exactly nine successful WRITE occurrences |
| AS8C | `checkpointTrace_simulation`: optional checkpoint creation; then `checkpointWrites`, with exactly two successful WRITE occurrences |
| AS8D | `depositTrace_simulation`: writable-page preparation, transfer settlement, then `depositWrites`, including the existing `rootWrites` adapter |
| ASQ8 | Unchanged P1-ACC `Combined30.run_simulation` and `combined_log_exact`, cited by their round-30 receipts |
| Dispatcher and entrypoint | `dispatchTrace5_simulation`, `processTrace5_simulation`, and `process_success_logged` against the actual emitted dispatcher and processor |

The three new handler simulations quantify over arbitrary `R` and arbitrary
`PoolCpiRuntimeV1 R`. The processor itself chooses the emitted Solana instance,
as its source does. `initialize_success_logged`, `checkpoint_success_logged`,
and `deposit_success_logged` construct the corresponding successful logs for
arbitrary runtime instances. Projection also preserves returned ProgramErrors,
outer Aeneas abort and divergence; an outer abort/divergence has no returned log.
The write-stage count theorems require successful write-stage evaluation and
prove suffix length and that every suffix entry is WRITE. The concrete entries
and order are computed by the trace definitions, not supplied as parameters.

## Why the named conditional does not yet cover the requested roots

The exact proposed row is cited at
[contracts/RuntimeFaithful31.lean](../lean/refine/contracts/RuntimeFaithful31.lean),
with owner status and scope in
[P1-ACC-ROUND31-STATEMENTS.md](P1-ACC-ROUND31-STATEMENTS.md). **Proposed (P1-ACC),
unadopted.** Its formula is not restated or strengthened here.

Its referenced runner is `Combined30.run`, whose simulation theorem relates it
to the terminal handler only. `initializeTrace`, `checkpointTrace`,
`depositTrace` and `processTrace5` do not occur in that row. Source/log projection
equality does not identify any of these logs with a physical root endpoint.

This narrow interface fact now compiles:

```text
@AspisRefine.State.Scope5.terminal_rejection_faithful : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (runtime after : R)
  (error : AspisX2.solana_program_error.ProgramError) (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.run inst program accounts data slot rent runtime [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Err error, after), log) →
    ∀ (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
      (verifier : AspisX2.InvocationPostState) (writePost : AspisX2.WriteDataPostState)
      (root : AspisRefine.Payment.Execution21),
      AspisContracts.RuntimeFaithful31 inst program accounts data slot rent runtime unsigned signed verifier writePost
        root
```

This is a conditional logical scope lemma, **not** a concrete successful AS8I,
AS8C or AS8D counterexample. It does not assert that the adopted primitive
contracts jointly admit a real marker mutation. It shows precisely why the
terminal row cannot be treated as a dispatcher endpoint row. No source handler
has been proved to rewrite or reassign an existing valid marker in this pass;
no such source witness was compiled. Nor has absence of such a path been proved.

For the terminal itself, round 31 closes round 4's unlogged trailing-endpoint
gap when the row and actual primitive interpretations hold. Its existing
`satisfier`, `changed_endpoint_violator` and `endpoint209_violator` are reused,
not rerun. They are structural interface tests, not a joint actual-validator
satisfiability proof. This pass does not claim terminal marker preservation:
operation-specific marker exclusion and primitive effects still need composition.

## Failure and rollback

The reused `Execution21` model does give failed-root rollback:

```text
AspisRefine.State.Scope5.failed_root_unchanged : ∀ (ix : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (before tentative : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21),
  (AspisRefine.Payment.Execution21.call ix accounts signers before tentative Bool.false body).post = before
```

It does not equate `Transaction21.rolledBack` with `Transaction21.entry` or
`before`. The carrier deliberately permits separately interpreted fee/nonce
preprocessing and rollback. New
`rejected_source_rollback_countermodel` constructs, for a supplied actual
rejected terminal source evaluation and matching instruction identity, a
`TransactionRealisation21` under open `True` semantics whose failed transaction
has an arbitrary rollback endpoint. Its full printed statement is in CHECKS.
This is an **open-model witness**, not a marker-mutating source path, real
validator execution, or joint satisfier of adopted runtime contracts.

The desired rollback conclusion therefore requires an actual atomicity
interpretation. Literal equality of every AccountCopy field with the pre-fee
state additionally includes lamports; transaction fees are already distinguished
by this reused carrier. No new atomicity row was silently inserted.

## Every premise and its status

There is no completed marker-preservation theorem with a hidden premise list.
The completed declarations have these assertion premises; all remaining
arguments are typed data, functions, instructions or logs, without asserted
semantics. Their full types appear in CHECKS and the committed Lean sources.

| Premise | Status | Full assertion or exact reference |
| --- | --- | --- |
| SOURCE-PROCESS-SUCCESS | Reused source-observation schema; new occurrence parameter | `processor.process_instruction program accounts data = .ok (.Ok ())` |
| SOURCE-INITIALIZE-SUCCESS | Reused source-observation schema; new occurrence parameter | `pair_forest.process_pair_forest_initialize_with_runtime_v1 inst program accounts data rent before = .ok (.Ok (),after)` |
| SOURCE-CHECKPOINT-SUCCESS | Reused source-observation schema; new occurrence parameter | `pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent before = .ok (.Ok (),after)` |
| SOURCE-DEPOSIT-SUCCESS | Reused source-observation schema; new occurrence parameter | `pair_forest.process_pair_forest_deposit_with_runtime_v1 inst program accounts data rent before = .ok (.Ok (),after)` |
| INITIALIZE-WRITE-SUCCESS | New local observation premise | `initializeWrites accounts created master lanes initial = .ok (.Ok (),out)` |
| CHECKPOINT-WRITE-SUCCESS | New local observation premise | `checkpointWrites checkpoint master size checkpointImage masterImage initial = .ok (.Ok (),out)` |
| TERMINAL-LOGGED-REJECTION | Reused observation schema; new occurrence parameter | `Combined30.run inst program accounts data slot rent runtime [] = .ok ((.Err error,after),log)` |
| SOURCE-TERMINAL-REJECTION | Reused observation schema; new occurrence parameter | Emitted terminal with the Solana instance at `r.program r.accounts r.data r.slot r.rent r.before` returns `.ok (.Err error,r.after)` |
| SOURCE-INSTRUCTION-PROGRAM | Reused SourceCall21 identity requirement | `ix.program_id = r.program` |
| SOURCE-INSTRUCTION-DATA | Reused SourceCall21 identity requirement | `ix.data.slice = r.data` |
| RuntimeFaithful31 | Proposed (P1-ACC), unadopted | Exact named declaration linked above; a conclusion of the rejection scope lemma, not an assumed all-handler endpoint clause |

The nine runtime-stage simulations, three WRITE-stage simulations, three
handler simulations, dispatcher/processor simulations and
`failed_root_unchanged` have **no assertion hypotheses**. They use no new trust
row, clone row, marker-state premise, call-log premise, writable-disjointness
premise, or assumed preservation invariant. No primitive runtime contract is
claimed discharged by their instrumentation equality.

No new runtime row is proposed. Consequently there is no new row satisfiability
or violator package. The source projections provide instrumentation consistency
for every evaluation, but do not prove that a successful on-chain input exists.
Round 31's existing structural satisfier/violators retain their original scope.

## Validation and reuse

All six final new modules compiled in X20 through `fv_slot`, 60-second budget,
8 GiB MemoryMax, no swap. Exact commands, source hashes, resource measurements,
stdout, stderr and all failed attempts are in
[STATE-ROUND5-COMPILES.json](STATE-ROUND5-COMPILES.json).

| Module | Final attempt | Wall | Peak RSS KiB |
| --- | --- | --- | --- |
| AspisStateRuntimeLogs5 | STATE1-r5-runtime-01 | 7.64 s | 2,841,888 |
| AspisStateWriteLogs5 | STATE1-r5-writes-02 | 3.27 s | 2,803,284 |
| AspisStateHandlerLogs5 | STATE1-r5-handlers-01 | 3.01 s | 2,800,624 |
| AspisStateDispatcherLogs5 | STATE1-r5-dispatch-01 | 2.32 s | 2,770,252 |
| AspisStateScope5 | STATE1-r5-scope-01 | 2.37 s | 4,679,856 |
| AspisStateLogAudit5 | STATE1-r5-audit-01 | 5.53 s | 4,721,448 |

The first WRITE adapter attempt failed because the generated namespace omitted
`open Aeneas.Std.Result`. It was corrected before attempt 02. Its failure is
retained; its sorry-bearing error recovery output is not credited. No unchanged
module was rerun. No host build, emission or Rust test was run.

[STATE-ROUND5-REUSE.json](STATE-ROUND5-REUSE.json) freshly hashes 1,124 unchanged
repository lean-tree import sources against named historical compile receipts
or explicitly identified archived reuse chains. It includes the round-30 log
modules and round-31 contract. Upstream evidence/library objects retain their
historical chains; this is not a fresh full-object audit or manifest replay.

The local record validator first rejected a planted wrong source hash and a
planted `sorryAx` inventory, then accepted every real final source/receipt pair.
These are record-validator checks, not on-chain adversarial tests.

`STATE-ROUND5-generate.py` reproduces the four source-shaped adapter modules
from the exact hashed emission; the other two modules are handwritten proofs.
`STATE-ROUND5-compile.sh`, `collect.py`, and `record.py` preserve the commands
and evidence collection. Host writes stayed under `W/state-1` apart from the
slot script's normal receipt output.

## What remains

1. Physical endpoint coverage for AS8I, AS8C and AS8D, or for the logged processor,
   using independently supplied actual primitive interpretations. The named
   terminal-only row cannot be applied to these traces. Any changed runtime
   interface must remain a separate owner proposal; this pass creates none.
2. Derive exclusion of every pre-existing valid marker from direct writes and
   from any writable CPI effects, using emitted account validation, fresh-output
   checks and the existing primitive rows. Compose these facts over each
   computed log, and apply the appropriate physical endpoint clause. The broad
   historical `Occupied` predicate alone is not a valid account-type predicate:
   it also includes nonzero master/lane accounts that handlers intentionally write.
3. Instantiate transaction atomicity with the intended entry/fee baseline and
   account fields. Failed-root rollback above is only one local model fact.

Explicitly out of scope: **MARKER-SIZE (P1-ACC round 32), sequence induction,
and composition with NULLIFIER**. `returned_nullifier_model` was merged but is
not used or duplicated. Also untouched: one-note/one-nullifier extraction and
binding, vault conservation/CUSTODY-TRACE20, and deposit correctness.
