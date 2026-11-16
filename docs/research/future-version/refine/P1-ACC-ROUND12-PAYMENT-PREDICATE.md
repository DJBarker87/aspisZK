# Round 12 — concrete payment-join predicate statement

Design statement only. No verifier module is imported by this lane's Pool
modules, and no joint-import/payment-join theorem is claimed. Names below
are verifier-native names, as written by the pinned AspisX1 emission. The
Pool predicate will be the pullback of this graph along the joint import's
byte-, key-, order- and flag-preserving carrier conversions. Those conversions
and the selected-program/deployment identification remain join obligations.
They are not assumed solved by this note.

The accepted graph is successful execution on the **same instruction data
and same ordered account slice**, together with the same execution's form-5
return data. It does not contain a collision-free acceptance conclusion,
probability bound, payment fact, or model-step hypothesis.

Here is the exact proposed native statement. `SlotResult` abbreviates
`core.result.Result U64 solana_program_error.ProgramError`. In this block
`open Aeneas Aeneas.Std AspisX1` and
`open aspis_statement.pool_v1.pair_forest_accounts` are in scope.

```lean
-- Literal snapshot/Clock continuation of owned.stage2, not an arbitrary
-- relation between an entry AccountInfo slice and an owned slice.
def paymentOwnedEntry (accounts : Slice solana_account_info.AccountInfo) :
    Result (Slice r1_pool_adapter.owned.OwnedAccount × SlotResult) := do
  let proofBytes ← aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
  let proofLen ← aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES
  let bufferLen := Usize.wrapping_add proofBytes proofLen
  let a0 ← Slice.index_usize accounts 0#usize
  let o0 ← r1_pool_adapter.owned.snapshot a0 bufferLen bufferLen
  let a1 ← Slice.index_usize accounts 1#usize
  let o1 ← r1_pool_adapter.owned.snapshot a1
    POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
  let a2 ← Slice.index_usize accounts 2#usize
  let o2 ← r1_pool_adapter.owned.snapshot a2
    POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
  let a3 ← Slice.index_usize accounts 3#usize
  let laneLen ← POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
  let o3 ← r1_pool_adapter.owned.snapshot a3 laneLen laneLen
  let a4 ← Slice.index_usize accounts 4#usize
  let o4 ← r1_pool_adapter.owned.snapshot a4
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_BYTES
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_V2_BYTES
  let a5 ← Slice.index_usize accounts 5#usize
  let o5 ← r1_pool_adapter.owned.snapshot a5
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_BYTES
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_V2_BYTES
  let a6 ← Slice.index_usize accounts 6#usize
  let o6 ← r1_pool_adapter.owned.snapshot a6
    r1_pool_adapter.CHECKPOINT_TAIL_BYTES r1_pool_adapter.CHECKPOINT_TAIL_BYTES
  let clock ← solana_clock.Clock.Insts.Solana_sysvarSysvar.get
  let slot := match clock with
    | .Ok c => core.result.Result.Ok c.slot
    | .Err e => core.result.Result.Err e
  .ok (Array.to_slice (Array.make 7#usize [o0,o1,o2,o3,o4,o5,o6]), slot)

-- Here NativeInvocationReturnData is exactly
-- Option (solana_pubkey.Pubkey × alloc.vec.Vec U8).
def ConcreteVerifierAccepts
    (instruction : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo)
    (returned : NativeInvocationReturnData) : Prop :=
  ∃ (owned : Slice r1_pool_adapter.owned.OwnedAccount) (slot : SlotResult)
    (bytes : Array U8 792#usize)
    (resultData : alloc.vec.Vec U8)
    (validated : r1_pool_adapter.ValidatedAsqa),
    paymentOwnedEntry accounts = .ok (owned,slot) ∧
    r1_pool_adapter.owned.stage2 instruction.program_id accounts instruction.data.slice =
      .ok (.Ok bytes) ∧
    r1_pool_adapter.owned.stage2_owned instruction.program_id owned instruction.data.slice slot =
      .ok (.Ok bytes) ∧
    r1_pool_adapter.process instruction.program_id accounts instruction.data.slice =
      .ok (.Ok (some bytes)) ∧
    process_r1_cost_probe_instruction instruction.program_id accounts instruction.data.slice =
      .ok (.Ok ()) ∧
    r1_pool_adapter.owned.validate_asq8 instruction.program_id owned instruction.data.slice slot =
      .ok (.Ok validated) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1
      (AspisRefine.Adapter.statementResult validated.statement) = .ok (.Ok bytes) ∧
    set_return_data_v1 (Array.to_slice bytes) = .ok () ∧
    returned = some (instruction.program_id,resultData) ∧ resultData.slice.val = bytes.val
```

`paymentOwnedEntry` reproduces the pinned native `owned.stage2` snapshot
sizes and order, including the failed-Clock branch. It does not replace
S2-ENTRY by a borrow-success assumption. The native `owned.stage2` conjunct
retains its exact-seven-account and request-header checks. There is one
`bytes` witness throughout stage2, process, encoding, the form-5 setter and
the attributed returned vector. In particular the owned witness is not an
unrelated successful owned entry on different accounts.

At joint import the intended instantiation is exactly
`fun i accounts returned => ConcreteVerifierAccepts (instructionToVerifier i)
  (accountsToVerifier accounts) (returnDataToVerifier returned)`.
No default/constant conversion is permitted: prove preservation of every
instruction field, ordered account metadata and shared-cell interpretation,
input bytes, Option shape, returned program and returned bytes. Prove that
these are the entry accounts reconstructed from the actual CPI metas and
that the selected program is the pinned verifier deployment.

`returned_statement_result` supplies the decoded request, semantic public,
proof slice, successful verify_unobserved, statement-result encoding and
form-5 source output on this successful process/entry route. A new focused
snapshot-factorization lemma must retain the exact `paymentOwnedEntry`
witness when applying it; the old theorem's existential owned witness alone
does not identify that witness with a separately chosen EntryContext.
`deployed_acceptance_oca_six` is then applied to that same owned/slot/data
context with its displayed digest/std/semantic hypotheses. Its conclusion
retains the permitted collision alternative; it is not part of this predicate.
RuntimeReturnData must join the form-5 write to the Pool form-6 fresh return
buffer. This note is the statement to implement after the joint import,
not a proof that the present Pool invocation boundary is already instantiated.

Status: target not yet established.
