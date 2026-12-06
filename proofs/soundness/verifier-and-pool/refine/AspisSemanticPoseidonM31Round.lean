import AspisSemanticPoseidonPackedRound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Exact mutable array read/backward pair, on its in-bounds source domain. -/
theorem state_array_mut_at {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val<N.val) :
    Array.index_mut_usize a i = .ok (arrayAt a ⟨i.val,hi⟩,Aeneas.Std.Array.set a i) := by
  change Aeneas.Std.bind (Array.index_usize a i) (fun x => .ok (x,Aeneas.Std.Array.set a i)) = _
  rw [array_index_at a i hi,bind_ok]

theorem state_arrayAt_set {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α) (j : Fin N.val) :
    arrayAt (Aeneas.Std.Array.set a i x) j = if j.val=i.val then x else arrayAt a j := by
  simp [arrayAt,Aeneas.Std.Array.set,List.getElem_set,eq_comm]

/-- Base-field constant addition modifies precisely the real coordinate of c0. -/
theorem state_qm31_add_m31 (x : aspis_core.field.QM31) (k : U32)
    (hx : CanonQM31 x) (hk : k.val<2147483647) :
    ∃ m, aspis_core.field.M31.add x.c0.a k = .ok m ∧
      CanonQM31 ({x with c0:={x.c0 with a:=m}} : aspis_core.field.QM31) ∧
      absQM31 ({x with c0:={x.c0 with a:=m}} : aspis_core.field.QM31) =
        absQM31 x+(k.val : QM31Exact) := by
  obtain ⟨m,hm,cm,em⟩ := m31_add_refines x.c0.a k hx.1.1 hk
  refine ⟨m,hm,⟨⟨cm,hx.1.2⟩,hx.2⟩,?_⟩
  simp only [absM31] at em
  ext <;> simp [absQM31,absCM31,absM31,em]

/-- One actual M31-constant nonlinear lane update, including the mutable write. -/
theorem state_m31_nonlinear_step (state : Array aspis_core.field.QM31 16#usize)
    (constants : Array U32 16#usize) (s e : Usize) (hs : s.val<e.val) (he : e.val≤16)
    (hc : ∀ j, CanonQM31 (arrayAt state j))
    (hk : ∀ j, (arrayAt constants j).val<2147483647) :
    ∃ t b, t.val=s.val+1 ∧
      full_round_m31_constants_loop.body constants {start:=s,«end»:=e} state =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=s.val then
        R0P.poseidonPow5 (absQM31 (arrayAt state j)+((arrayAt constants j).val : QM31Exact))
        else absQM31 (arrayAt state j)) := by
  obtain ⟨t,et,ht⟩ := usize_range_next_lt s e hs
  let j : Fin (16#usize).val := ⟨s.val,by scalar_tac⟩
  let x := arrayAt state j
  obtain ⟨m,hm,cm,em⟩ := state_qm31_add_m31 x (arrayAt constants j) (hc j) (hk j)
  let value : aspis_core.field.QM31 := {x with c0:={x.c0 with a:=m}}
  let state1 := Aeneas.Std.Array.set state s value
  obtain ⟨q,hq,cq,eq⟩ := state_poseidon_pow5_refines value cm
  obtain ⟨b,hb,eb⟩ := state_array_update state1 s q (by scalar_tac)
  have read1 : Array.index_usize state1 s = .ok value := by
    rw [array_index_at state1 s (by scalar_tac)]
    simp only [state1,state_arrayAt_set,Fin.val_mk,ite_true]
  refine ⟨t,b,et,?_,?_,?_⟩
  · dsimp only [x,j] at hm
    simp only [full_round_m31_constants_loop.body,ht,bind_ok,uncurry,
      array_index_at state s (by scalar_tac),array_index_at constants s (by scalar_tac),
      hm,state_array_mut_at state s (by scalar_tac)]
    change (do let q ← Array.index_usize state1 s
               let q' ← pow5 q
               let b ← Array.update state1 s q'
               pure (ControlFlow.cont (({start:=t,«end»:=e} : core.ops.range.Range Usize),b))) = _
    simp only [read1,hq,hb,bind_tc_eq,bind_ok]
    rfl
  · intro k; rw [eb]; split_ifs with h
    · exact cq
    · simpa only [state1,state_arrayAt_set,if_neg h] using hc k
  · intro k; rw [eb]; split_ifs with h
    · have heq : k=j := Fin.ext h
      subst k; rw [eq,em]
    · simp only [state1,state_arrayAt_set,if_neg h]

/-- The packed and ordinary M31 nonlinear loops are identical source computations. -/
theorem state_packed_m31_nonlinear_eq (state : Array aspis_core.field.QM31 16#usize)
    (constants : Array U32 16#usize) (iter : core.ops.range.Range Usize) :
    full_round_m31_constants_packed_loop iter state constants =
      full_round_m31_constants_loop iter state constants := by rfl

/-- Complete nonlinear full-round range, including exhausted starts. -/
theorem state_m31_nonlinear_loop (state : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize)
    (s e : Usize) (he : e.val ≤ 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, (arrayAt constants j).val<2147483647) :
    ∃ b, full_round_m31_constants_loop {start:=s,«end»:=e} state constants = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val ≤ j.val ∧ j.val < e.val then
        R0P.poseidonPow5 (absQM31 (arrayAt state j)+((arrayAt constants j).val : QM31Exact))
        else absQM31 (arrayAt state j)) := by
  by_cases hs : s.val < e.val
  · obtain ⟨t,a,et,ha,ca,ea⟩ := state_m31_nonlinear_step state constants s e hs he hc hk
    obtain ⟨b,hb,cb,eb⟩ := state_m31_nonlinear_loop a constants t e he ca hk
    refine ⟨b,?_,cb,?_⟩
    · unfold full_round_m31_constants_loop; rw [loop.eq_1]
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
      unfold full_round_m31_constants_loop; rw [loop.eq_1]
      simp only [uncurry,full_round_m31_constants_loop.body,hn,bind_ok]
    · intro j; simp only [if_neg (by omega : ¬(s.val ≤ j.val ∧ j.val < e.val))]
termination_by e.val-s.val
decreasing_by omega


/-- Actual M31-constant full round against the existing full-round model. -/
theorem state_full_round_m31_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j))
    (hk : ∀ j, (arrayAt constants j).val<2147483647) :
    ∃ out, full_round_m31_constants state constants = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonFullRound (fun k => absQM31 (arrayAt state k))
          (fun k => ((arrayAt constants k).val : QM31Exact)) j) := by
  obtain ⟨a,ha,ca,ea⟩ := state_m31_nonlinear_loop state constants 0#usize 16#usize (by decide) hc hk
  obtain ⟨out,ho,co,eo⟩ := state_external_linear_refines contract a ca
  refine ⟨out,?_,co,?_⟩
  · simp only [full_round_m31_constants,aspis_statement.poseidon2.POSEIDON2_WIDTH,ha,bind_ok]; exact ho
  · intro j
    rw [eo]
    have ee : (fun k : Fin 16 => absQM31 (arrayAt a k)) =
        (fun k : Fin 16 => R0P.poseidonPow5 (absQM31 (arrayAt state k)+((arrayAt constants k).val : QM31Exact))) := by
      funext k
      simpa only [show (0#usize).val=0 from by scalar_tac,show (16#usize).val=16 from by scalar_tac,
        Nat.zero_le,k.isLt,and_self,ite_true] using ea k
    rw [ee]; rfl

/-- Actual packed full-round output is the group packing of the existing full round. -/
theorem state_full_round_m31_packed_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, (arrayAt constants j).val<2147483647) :
    ∃ out, full_round_m31_constants_packed state constants = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonFullRound (fun j => absQM31 (arrayAt state j))
            (fun j => ((arrayAt constants j).val : QM31Exact))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩)) := by
  obtain ⟨a,ha,ca,ea⟩ := state_m31_nonlinear_loop state constants 0#usize 16#usize (by decide) hc hk
  obtain ⟨out,ho,co,eo⟩ := state_external_packed_refines contract a ca
  refine ⟨out,?_,co,?_⟩
  · simp only [full_round_m31_constants_packed,state_packed_m31_nonlinear_eq,aspis_statement.poseidon2.POSEIDON2_WIDTH,ha,bind_ok]
    exact ho
  · intro g
    rw [eo]
    have ee : (fun j : Fin 16 => absQM31 (arrayAt a j)) =
        (fun j : Fin 16 => R0P.poseidonPow5 (absQM31 (arrayAt state j)+((arrayAt constants j).val : QM31Exact))) := by
      funext j
      simpa only [show (0#usize).val=0 from by scalar_tac,show (16#usize).val=16 from by scalar_tac,
        Nat.zero_le,j.isLt,and_self,ite_true] using ea j
    rw [ee]; rfl


#print axioms state_full_round_m31_packed_refines
#print axioms state_array_mut_at
#print axioms state_arrayAt_set
#print axioms state_qm31_add_m31
#print axioms state_m31_nonlinear_step
#print axioms state_packed_m31_nonlinear_eq
#print axioms state_m31_nonlinear_loop
#print axioms state_full_round_m31_refines
end AspisRefine.Semantic
