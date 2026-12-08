import R2LEffectsTimedArgs
import R2LEffectsProviderNonce

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- A source digest occurrence and its actual successful public serialization.
No model serializer or adaptive-oracle identification is implicit here. -/
def SourceStatementDigest {H : Type} (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (statement : Array U8 32#usize) : Prop :=
  ∃ bytes, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = ok (.Ok bytes) ∧
    digest.digest hash (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes])) = ok statement

/-- One entered provider position contributes zero or one reservation. The
indexed key and source public digest are retained on the reservation branch. -/
def IndexedLedgerStep {F File Err Kind H : Type} (fs : NonceLedgerFs F File Err Kind)
    (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (hash : H)
    (keys : Array (Array U8 32#usize) 8#usize) (index : Nat)
    (initial final : LedgerModelState F Err Kind) : Prop :=
  final = initial ∨ ∃ (ki : Usize), ∃ nonce statement reserved,
    ki.val = index ∧ Array.index_usize keys ki = ok nonce ∧
    SourceStatementDigest digest pub hash statement ∧
    LedgerModelStep fs initial statement nonce reserved final

/-- Ordered, possibly reservation-free provider positions. The interval counts
all returned callbacks, including the final entropy failure. -/
inductive IndexedLedgerRun {F File Err Kind H : Type} (fs : NonceLedgerFs F File Err Kind)
    (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (hash : H)
    (keys : Array (Array U8 32#usize) 8#usize) :
    Nat → LedgerModelState F Err Kind → Nat → LedgerModelState F Err Kind → Prop
  | nil (index initial) : IndexedLedgerRun fs digest pub hash keys index initial index initial
  | cons {index initial middle stop final} :
      IndexedLedgerStep fs digest pub hash keys index initial middle →
      IndexedLedgerRun fs digest pub hash keys (index+1) middle stop final →
      IndexedLedgerRun fs digest pub hash keys index initial stop final

/-- A reached timed attempt uses exactly the selected caller key. -/
theorem timed_indexed_step {F File Err Kind H C : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (checkInst : prover.AttemptCheck C)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant)
    (secret : StateOnlyAttemptSecrets) (hash : H)
    (initial : LedgerModelState F Err Kind) (check : C)
    (keys : Array (Array U8 32#usize) 8#usize) (ki : Usize)
    (indexed : Array.index_usize keys ki = ok secret.mask_nonce) :
    EffectReturns (fun out => IndexedLedgerStep fs digest pub hash keys ki.val initial out.2.1)
      (prover.prove_masked_attempt_timed_with_digest digest (ledgerModelStore fs) checkInst
        pub compiled variant hash secret initial check) := by
  intro out returned
  rcases timed_reservation_arguments fs digest checkInst pub compiled variant secret hash initial check out returned with same | ⟨bytes,statement,reserved,publicEq,digestEq,step⟩
  · exact Or.inl same
  · exact Or.inr ⟨ki,secret.mask_nonce,statement,reserved,rfl,indexed,⟨bytes,publicEq,digestEq⟩,step⟩

/-- Provenance strengthens, rather than assumes, the prior reservation bound. -/
theorem indexed_run_progress {F File Err Kind H : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (hash : H)
    (keys : Array (Array U8 32#usize) 8#usize)
    {index stop : Nat} {initial final : LedgerModelState F Err Kind}
    (run : IndexedLedgerRun fs digest pub hash keys index initial stop final) :
    index ≤ stop ∧ LedgerProgress fs initial final (stop-index) := by
  induction run with
  | nil => exact ⟨Nat.le_refl _,ledger_progress_refl fs _ _⟩
  | @cons index initial middle stop final step tail ih =>
      obtain ⟨bound,progress⟩ := ih
      refine ⟨by omega,?_⟩
      have first : LedgerProgress fs initial middle 1 := by
        rcases step with same | ⟨ki,nonce,statement,reserved,_,_,_,step⟩
        · subst middle; exact ledger_progress_refl fs initial 1
        · exact ⟨1,Nat.le_refl _,.step .nil step⟩
      exact ledger_progress_mono fs initial final (ledger_progress_trans fs initial middle final first progress) (by omega)

end PTOP.R2L
end
