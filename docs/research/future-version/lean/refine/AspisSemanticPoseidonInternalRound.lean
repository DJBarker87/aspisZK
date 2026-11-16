import AspisSemanticPoseidonInternal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- The actual internal round, including the lane-zero add/sbox, refines the
unchanged model for arbitrary canonical state and constant. -/
theorem state_internal_round_refines (state : Array aspis_core.field.QM31 16#usize)
    (constant : aspis_core.field.QM31)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : CanonQM31 constant) :
    ∃ out, internal_round state constant = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonInternalRound (fun k => absQM31 (arrayAt state k)) (absQM31 constant) j) := by
  let zero : Fin (16#usize).val := ⟨0,by scalar_tac⟩
  obtain ⟨x,hx,cx,ex⟩ := qm31_add_refines (arrayAt state zero) constant (hc zero) hk
  obtain ⟨q,hq,cq,eq⟩ := state_poseidon_pow5_refines x cx
  obtain ⟨a,ha,ea⟩ := state_array_update state 0#usize q (by decide)
  have ca (j) : CanonQM31 (arrayAt a j) := by
    rw [ea]; split_ifs; exact cq; exact hc j
  obtain ⟨out,hout,cout,eout⟩ := state_internal_linear_refines a ca
  have em : (fun k : Fin 16 => absQM31 (arrayAt a k)) =
      (fun k : Fin 16 => if k=0 then
        R0P.poseidonPow5 (absQM31 (arrayAt state zero)+absQM31 constant)
        else absQM31 (arrayAt state k)) := by
    funext k
    simp only [ea,show (0#usize).val=0 from by scalar_tac]
    have he : (k=0) ↔ k.val=0 := Fin.ext_iff
    simp only [he]
    split_ifs with h
    · rw [eq,ex]
    · rfl
  refine ⟨out,?_,cout,?_⟩
  · dsimp only [zero] at hx
    simp only [internal_round,array_index_at state 0#usize (by decide),
      show (0#usize).val=0 from by scalar_tac,hx,hq,ha,bind_ok]
    exact hout
  · intro j; rw [eout,em]; rfl

#print axioms state_internal_round_refines
end AspisRefine.Semantic
