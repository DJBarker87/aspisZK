import CompilerRowBindEntry32a
import CompilerRowWrapper30
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

/-- The payment kind the client entry `publication_binding::prove_payment_for_publication_os` (publication_binding.rs:12-23
at 881b95545d0) takes. -/
abbrev Payment32 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1

/-- The typed public the entry's `match` builds (publication_binding.rs:18-21): the payload with the compilation's own
late public statement. -/
def publicOf32 (payment : Payment32) (compiled : I1.Compilation) : r0.Public :=
  match payment with
  | .PrivateTransfer p => r0.Public.Transfer p compiled.public_statement
  | .Withdrawal p => r0.Public.Withdrawal p compiled.public_statement

/-- The emitted entry is the publication entry applied to `publicOf32`: no further test of `payment` or `compiled`
(in particular none of the kind of `compiled`). -/
theorem entry_unfold32 (payment : Payment32) (compiled : I1.Compilation) (directory : std.path.PathBuf)
    (keys : Array (Array Std.U8 32#usize) 8#usize) :
    publication_binding.prove_payment_for_publication_os payment compiled directory keys
      = RealR1_client.publication.prove_for_publication_os (publicOf32 payment compiled) compiled directory keys := by
  cases payment <;> simp [publication_binding.prove_payment_for_publication_os, publicOf32]

/-- (1) bind_entry32: the new entry returned `Ok` gives `prove_for_publication_os` on the built public and the call's own
`compiled` returned the same `Ok`, hence an attempt ran `prove_masked_with_attempt` to `Ok` on `(publicOf32 payment
compiled, compiled)` with the literal S2 (reuse of `os_ok28`). -/
theorem bind_entry32 (payment : Payment32) (compiled : I1.Compilation) (directory : std.path.PathBuf)
    (keys : Array (Array Std.U8 32#usize) 8#usize) (v : RealR1_client.publication.Publication)
    (h : publication_binding.prove_payment_for_publication_os payment compiled directory keys
      = ok (core.result.Result.Ok v)) :
    RealR1_client.publication.prove_for_publication_os (publicOf32 payment compiled) compiled directory keys
        = ok (core.result.Result.Ok v) ∧
    AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (aspis_prover.state_only_entropy.NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        aspis_prover.state_only_entropy.StdFs.Insts.Aspis_proverState_only_entropyNonceLedgerFsFileErrorErrorKind)
      (publicOf32 payment compiled) compiled transport.Variant.S2 () := by
  rw [entry_unfold32] at h
  exact ⟨h, os_ok28 _ compiled directory keys v h⟩

/-- Per payment kind, written out: the transfer arm. -/
theorem bind_entry32_transfer (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (compiled : I1.Compilation) (directory : std.path.PathBuf)
    (keys : Array (Array Std.U8 32#usize) 8#usize) (v : RealR1_client.publication.Publication)
    (h : publication_binding.prove_payment_for_publication_os
      (aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.PrivateTransfer p)
      compiled directory keys = ok (core.result.Result.Ok v)) :
    RealR1_client.publication.prove_for_publication_os (r0.Public.Transfer p compiled.public_statement) compiled
      directory keys = ok (core.result.Result.Ok v) := by
  rw [entry_unfold32] at h
  exact h

/-- The withdrawal arm. -/
theorem bind_entry32_withdrawal (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (compiled : I1.Compilation) (directory : std.path.PathBuf)
    (keys : Array (Array Std.U8 32#usize) 8#usize) (v : RealR1_client.publication.Publication)
    (h : publication_binding.prove_payment_for_publication_os
      (aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal p)
      compiled directory keys = ok (core.result.Result.Ok v)) :
    RealR1_client.publication.prove_for_publication_os (r0.Public.Withdrawal p compiled.public_statement) compiled
      directory keys = ok (core.result.Result.Ok v) := by
  rw [entry_unfold32] at h
  exact h

/-- (2) The ONE per-execution antecedent about the honest input: `compiled` is the successful return of the compile entry
of the payment's own kind, on the payment's payload and some witness, context and live snapshot.  The kind match between
payment and compiled is IN this definition (the match on `payment` selects the entry): the entry's `Ok` does not force it
(`entry_unfold32`: the entry reads only the constructor of `payment` and `compiled.public_statement`, and
`prove_for_publication_os` takes its two arguments independently, see `CallerBound27`). -/
def CompileReturn32 (payment : Payment32) (compiled : I1.Compilation) : Prop :=
  match payment with
  | .PrivateTransfer p => ∃ w ctx s,
      compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok compiled)
  | .Withdrawal p => ∃ w ctx s,
      compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok compiled)

theorem spendinput32 (payment : Payment32) (compiled : I1.Compilation) (h : CompileReturn32 payment compiled) :
    SpendInputPair28 (publicOf32 payment compiled) compiled := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, he⟩ := h
    exact Or.inl ⟨p, w, ctx, s, he, rfl⟩
  | Withdrawal p =>
    obtain ⟨w, ctx, s, he⟩ := h
    exact Or.inr ⟨p, w, ctx, s, he, rfl⟩

theorem callerbound32 (payment : Payment32) (compiled : I1.Compilation) (h : CompileReturn32 payment compiled) :
    CallerBound27 (publicOf32 payment compiled) compiled :=
  spendbound_callerbound28 _ _ (spendinput32 payment compiled h)

theorem semantic_transfer32 p t : r0.Public.semantic (r0.Public.Transfer p t) = private_public p t := by
  unfold r0.Public.semantic
  rfl

theorem semantic_withdrawal32 p t : r0.Public.semantic (r0.Public.Withdrawal p t) = withdrawal_public p t := by
  unfold r0.Public.semantic
  rfl

#print axioms entry_unfold32
#print axioms bind_entry32
#print axioms spendinput32
#print axioms callerbound32
#print axioms semantic_transfer32
#print axioms semantic_withdrawal32
end I3
