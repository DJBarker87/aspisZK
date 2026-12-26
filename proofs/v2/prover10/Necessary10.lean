import Layout10
import compose.Prover
namespace V2.Prover10
open V2.Prover7 V2.Prover7.Withdrawal V2.Prover8 V2.Prover9
open V2.Compose V2.ProverRefine2 Aeneas Aeneas.Std AspisV2Prover
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem issued_needs_rows {proof} (h : Fixture.Issued proof) : ∃ a, Returned a := by
  obtain ⟨_,_,_,_,mat,pr,run,_⟩ := h
  exact mask_needs_rows Prover7.Withdrawal.alg () Prover7.Withdrawal.binding
    Prover7.Withdrawal.digest0 Prover7.Withdrawal.nonce Prover7.Withdrawal.entropy mat pr run

/-- Preserve every operation at the specialisations in the sixteen contracts.
Only the sort needs to vary to preclude enumeration. -/
theorem one_call (lib : Pinned) :
    ∃ s : SortOp,
      All (at32 pinned s pinnedDedup) aspis_prover.host_hashv
        (@core.iter.traits.iterator.Iterator.any.default) ∧
      (∀ xs, sort16 s xs = .div) ∧
      ∀ zs, enumerate s pinnedDedup ≠ Result.ok (.Ok zs) := by
  refine ⟨@sorter pinned.sort,?_,?_,?_⟩
  · simp only [at32,sorter,extend,_root_.dite_true]
    exact lib
  · intro xs
    simp only [sort16,sorter,extend,dite_eq_right widths]
  · intro zs hz
    obtain ⟨_,_,_,hs,_⟩ := (enum_iff _ _ _).mp hz
    simp only [sort16,sorter,extend,dite_eq_right widths] at hs
    simp at hs

#print axioms issued_needs_rows
#print axioms one_call
end
end V2.Prover10
