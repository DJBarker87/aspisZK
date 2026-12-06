import AspisSemanticPoseidonExternal
import AspisSemanticPoseidonInternalRound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- One actual full-round nonlinear lane update. -/
theorem state_full_nonlinear_step (state constants : Array aspis_core.field.QM31 16#usize)
    (s e : Usize) (hs : s.val < e.val) (he : e.val ≤ 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt constants j)) :
    ∃ t b, t.val=s.val+1 ∧
      full_round_loop.body constants {start:=s,«end»:=e} state =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=s.val then
        R0P.poseidonPow5 (absQM31 (arrayAt state j)+absQM31 (arrayAt constants j))
        else absQM31 (arrayAt state j)) := by
  obtain ⟨t,et,ht⟩ := usize_range_next_lt s e hs
  let k : Fin (16#usize).val := ⟨s.val,by scalar_tac⟩
  obtain ⟨x,hx,cx,ex⟩ := qm31_add_refines (arrayAt state k) (arrayAt constants k) (hc k) (hk k)
  obtain ⟨q,hq,cq,eq⟩ := state_poseidon_pow5_refines x cx
  obtain ⟨b,hb,eb⟩ := state_array_update state s q (by scalar_tac)
  dsimp only [k] at hx
  refine ⟨t,b,et,?_,?_,?_⟩
  · simp only [full_round_loop.body,ht,bind_ok,uncurry,
      array_index_at state s (by scalar_tac),array_index_at constants s (by scalar_tac),hx,hq,hb]
  · intro j; rw [eb]; split_ifs; exact cq; exact hc j
  · intro j; rw [eb]; split_ifs with hj
    · have ej : j=k := Fin.ext hj
      subst j; rw [eq,ex]
    · rfl

/-- Complete nonlinear full-round range, including exhausted starts. -/
theorem state_full_nonlinear_loop (state constants : Array aspis_core.field.QM31 16#usize)
    (s e : Usize) (he : e.val ≤ 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt constants j)) :
    ∃ b, full_round_loop {start:=s,«end»:=e} state constants = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val ≤ j.val ∧ j.val < e.val then
        R0P.poseidonPow5 (absQM31 (arrayAt state j)+absQM31 (arrayAt constants j))
        else absQM31 (arrayAt state j)) := by
  by_cases hs : s.val < e.val
  · obtain ⟨t,a,et,ha,ca,ea⟩ := state_full_nonlinear_step state constants s e hs he hc hk
    obtain ⟨b,hb,cb,eb⟩ := state_full_nonlinear_loop a constants t e he ca hk
    refine ⟨b,?_,cb,?_⟩
    · unfold full_round_loop; rw [loop.eq_1]
      simp only [uncurry,ha,bind_ok]; exact hb
    · intro j
      rw [eb]
      by_cases hj : j.val=s.val
      · have hjt : ¬(t.val ≤ j.val ∧ j.val < e.val) := by omega
        simp only [hjt,ite_false,ea,if_pos hj,if_pos (by omega : s.val ≤ j.val ∧ j.val < e.val)]
      · have hsame : absQM31 (arrayAt a j) = absQM31 (arrayAt state j) := by
          simp only [ea,if_neg hj]
        simp only [hsame]
        have hh : (t.val ≤ j.val ∧ j.val < e.val) ↔ (s.val ≤ j.val ∧ j.val < e.val) := by omega
        simp only [hh]
  · refine ⟨state,?_,hc,?_⟩
    · have hn := usize_range_next_ge s e (by omega)
      unfold full_round_loop; rw [loop.eq_1]
      simp only [uncurry,full_round_loop.body,hn,bind_ok]
    · intro j; simp only [if_neg (by omega : ¬(s.val ≤ j.val ∧ j.val < e.val))]
termination_by e.val-s.val
decreasing_by omega

/-- Actual full round against unchanged model full-round semantics. -/
theorem state_full_round_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state constants : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt constants j)) :
    ∃ out, full_round state constants = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonFullRound (fun k => absQM31 (arrayAt state k))
          (fun k => absQM31 (arrayAt constants k)) j) := by
  obtain ⟨a,ha,ca,ea⟩ := state_full_nonlinear_loop state constants 0#usize 16#usize (by decide) hc hk
  obtain ⟨out,ho,co,eo⟩ := state_external_linear_refines contract a ca
  refine ⟨out,?_,co,?_⟩
  · simp only [full_round,aspis_statement.poseidon2.POSEIDON2_WIDTH,ha,bind_ok]; exact ho
  · intro j
    rw [eo]
    have ee : (fun k : Fin 16 => absQM31 (arrayAt a k)) =
        (fun k : Fin 16 => R0P.poseidonPow5 (absQM31 (arrayAt state k)+absQM31 (arrayAt constants k))) := by
      funext k
      simpa only [show (0#usize).val=0 from by scalar_tac,show (16#usize).val=16 from by scalar_tac,
        Nat.zero_le,k.isLt,and_self,ite_true] using ea k
    rw [ee]; rfl

#print axioms state_full_nonlinear_step
#print axioms state_full_nonlinear_loop
#print axioms state_full_round_refines
end AspisRefine.Semantic
