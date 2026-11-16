import AspisSemanticPoseidonM31Round
import AspisSemanticPoseidonConstants
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- One actual rate-word absorption, with exact source range and array writes. -/
theorem state_absorb_step (state absorption : Array aspis_core.field.QM31 16#usize)
    (s e : Usize) (hs : s.val<e.val) (he : e.val≤16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt absorption j)) :
    ∃ t b, t.val=s.val+1 ∧
      leading_pair_packed_loop.body absorption {start:=s,«end»:=e} state =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=s.val then
        absQM31 (arrayAt state j)+absQM31 (arrayAt absorption j) else absQM31 (arrayAt state j)) := by
  obtain ⟨t,et,ht⟩ := usize_range_next_lt s e hs
  let k : Fin (16#usize).val := ⟨s.val,by scalar_tac⟩
  obtain ⟨q,hq,cq,eq⟩ := qm31_add_refines (arrayAt state k) (arrayAt absorption k) (hc k) (hk k)
  obtain ⟨b,hb,eb⟩ := state_array_update state s q (by scalar_tac)
  dsimp only [k] at hq
  refine ⟨t,b,et,?_,?_,?_⟩
  · simp only [leading_pair_packed_loop.body,ht,bind_ok,uncurry,
      array_index_at state s (by scalar_tac),array_index_at absorption s (by scalar_tac),hq,hb]
  · intro j; rw [eb]; split_ifs; exact cq; exact hc j
  · intro j; rw [eb]; split_ifs with hj
    · have ej : j=k := Fin.ext hj
      subst j; exact eq
    · rfl

/-- Complete nonlinear full-round range, including exhausted starts. -/
theorem state_absorb_loop (state absorption : Array aspis_core.field.QM31 16#usize)
    (s e : Usize) (he : e.val ≤ 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt absorption j)) :
    ∃ b, leading_pair_packed_loop {start:=s,«end»:=e} absorption state = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val ≤ j.val ∧ j.val < e.val then
        (absQM31 (arrayAt state j)+absQM31 (arrayAt absorption j))
        else absQM31 (arrayAt state j)) := by
  by_cases hs : s.val < e.val
  · obtain ⟨t,a,et,ha,ca,ea⟩ := state_absorb_step state absorption s e hs he hc hk
    obtain ⟨b,hb,cb,eb⟩ := state_absorb_loop a absorption t e he ca hk
    refine ⟨b,?_,cb,?_⟩
    · unfold leading_pair_packed_loop; rw [loop.eq_1]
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
      unfold leading_pair_packed_loop; rw [loop.eq_1]
      simp only [uncurry,leading_pair_packed_loop.body,hn,bind_ok]
    · intro j; simp only [if_neg (by omega : ¬(s.val ≤ j.val ∧ j.val < e.val))]
termination_by e.val-s.val
decreasing_by omega


/-- Complete actual leading pair, against the unchanged absorb/round model. -/
theorem state_leading_pair_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (openings : StateOnlyPoseidonOpenings)
    (hc : ∀ j, CanonQM31 (arrayAt openings.z j))
    (ha : ∀ j, CanonQM31 (arrayAt openings.xor12_z j)) :
    ∃ out, leading_pair_packed openings = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonLeadingPair
            (fun j => absQM31 (arrayAt openings.z j))
            (fun j => absQM31 (arrayAt openings.xor12_z j))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩)) := by
  obtain ⟨a,ha',ca,ea⟩ := state_absorb_loop openings.z openings.xor12_z 0#usize 8#usize (by decide) hc ha
  obtain ⟨b,hb,cb,eb⟩ := state_external_linear_refines contract a ca
  let k0 := arrayAt aspis_statement.poseidon2.EXTERNAL_INITIAL ⟨0,by scalar_tac⟩
  let k1 := arrayAt aspis_statement.poseidon2.EXTERNAL_INITIAL ⟨1,by scalar_tac⟩
  obtain ⟨c,hc',cc,ec⟩ := state_full_round_m31_refines contract b k0 cb (state_initial_constant_bound 0)
  obtain ⟨out,ho,co,eo⟩ := state_full_round_m31_packed_refines contract c k1 cc (state_initial_constant_bound 1)
  dsimp only [k0,k1] at hc' ho
  refine ⟨out,?_,co,?_⟩
  · simp only [leading_pair_packed,aspis_statement.poseidon2.RATE,ha',hb,bind_ok,
      array_index_at aspis_statement.poseidon2.EXTERNAL_INITIAL 0#usize (by decide),
      array_index_at aspis_statement.poseidon2.EXTERNAL_INITIAL 1#usize (by decide),
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,hc',ho]
  · intro g
    rw [eo]
    have ea' : (fun j : Fin 16 => absQM31 (arrayAt a j)) =
        (fun j : Fin 16 => if j.val<8 then absQM31 (arrayAt openings.z j)+absQM31 (arrayAt openings.xor12_z j)
          else absQM31 (arrayAt openings.z j)) := by
      funext j
      simpa only [show (0#usize).val=0 from by scalar_tac,show (8#usize).val=8 from by scalar_tac,
        Nat.zero_le,true_and] using ea j
    have eb' := funext eb
    have ec' := funext ec
    have ek0 : (fun j : Fin 16 => ((arrayAt k0 j).val : QM31Exact)) = R0P.poseidonExternalInitial 0 :=
      funext (state_initial_constant_model 0)
    have ek1 : (fun j : Fin 16 => ((arrayAt k1 j).val : QM31Exact)) = R0P.poseidonExternalInitial 1 :=
      funext (state_initial_constant_model 1)
    rw [ec',eb',ea',ek0,ek1]
    rfl

#print axioms state_absorb_step
#print axioms state_absorb_loop
#print axioms state_leading_pair_refines
end AspisRefine.Semantic
