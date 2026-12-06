import AspisWeightsMaskAccumulate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
open scoped BigOperators
attribute [local irreducible] absQM31 CanonQM31
noncomputable section

def weightsMaskGroupTail (groups : Fin 12 → QM31Exact) : Nat → Nat → Fin 16 → QM31Exact
  | 0,_,_ => 0
  | n+1,i,s => (if h : i < 12 then if (AspisWeightsInactive.masks ⟨i,h⟩).testBit s.val
      then groups ⟨i,h⟩ else 0 else 0) + weightsMaskGroupTail groups n (i+1) s

theorem weights_mask_group_tail_sum (groups : Fin 12 → QM31Exact) (n i : Nat) (s : Fin 16) :
    weightsMaskGroupTail groups n i s =
      (List.ofFn (fun j : Fin n => if h : i+j.val < 12 then
        if (AspisWeightsInactive.masks ⟨i+j.val,h⟩).testBit s.val
        then groups ⟨i+j.val,h⟩ else 0 else 0)).sum := by
  induction n generalizing i with
  | zero => simp [weightsMaskGroupTail]
  | succ n ih => simp [weightsMaskGroupTail,List.ofFn_succ,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Compose all remaining source groups, without expanding the field sums. -/
theorem weights_mask_group_loop_refines
    (groups : Array aspis_core.field.QM31 12#usize)
    (hg : ∀ g, CanonQM31 (arrayAt groups g))
    (n : Nat) (i : Usize) (hi : i.val+n = 12)
    (m : Array aspis_core.field.QM31 16#usize) (hm : ∀ s, CanonQM31 (arrayAt m s)) :
    ∃ out, weights.Weights.inactive_tensor_loop0 {start := i, «end» := 12#usize} groups m = .ok out ∧
      (∀ s, CanonQM31 (arrayAt out s)) ∧
      ∀ s : Fin 16, absQM31 (arrayAt out s) = absQM31 (arrayAt m s) +
        weightsMaskGroupTail (fun g => absQM31 (arrayAt groups g)) n i.val s := by
  induction n generalizing i m with
  | zero =>
    refine ⟨m,?_,hm,by intro s; simp [weightsMaskGroupTail]⟩
    have hn := usize_range_next_ge i 12#usize (by scalar_tac)
    unfold weights.Weights.inactive_tensor_loop0
    rw [loop]
    simp [weights.Weights.inactive_tensor_loop0.body,hn,uncurry]
  | succ n ih =>
    have hil : i.val < 12 := by omega
    have hn := weights_range_next i 12#usize (by scalar_tac) (by scalar_tac)
    have hin := pairing_count_increment i (by omega)
    obtain ⟨m1,hm1,cm1,em1⟩ := weights_mask_bit_loop_refines groups hg i hil
      16 0#usize (by scalar_tac) m hm
    obtain ⟨out,hout,cout,eout⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) m1 cm1
    refine ⟨out,?_,cout,?_⟩
    · have body : weights.Weights.inactive_tensor_loop0.body groups
          {start := i, «end» := 12#usize} m =
          .ok (.cont ({start := Usize.wrapping_add i 1#usize, «end» := 12#usize},m1)) := by
        simp only [weights.Weights.inactive_tensor_loop0.body,hn,bind_ok,uncurry,hm1]
      unfold weights.Weights.inactive_tensor_loop0 at hout ⊢
      rw [loop]
      simpa only [body,bind_ok] using hout
    · intro s
      rw [eout,em1,hin,weightsMaskGroupTail,dif_pos hil]
      simp only [show (0#usize).val = 0 from by scalar_tac,Nat.zero_le,true_and]
      exact add_assoc _ _ _

/-- The actual zero-initialized twelve-group builder computes the existing maskColumn. -/
theorem weights_mask_columns_refines
    (groups : Array aspis_core.field.QM31 12#usize)
    (hg : ∀ g, CanonQM31 (arrayAt groups g)) :
    ∃ out, weights.Weights.inactive_tensor_loop0 {start := 0#usize, «end» := 12#usize}
        groups (Array.repeat 16#usize aspis_core.field.QM31.ZERO) = .ok out ∧
      (∀ s, CanonQM31 (arrayAt out s)) ∧
      ∀ s : Fin 16, absQM31 (arrayAt out s) =
        AspisWeightsInactive.maskColumn (fun g => absQM31 (arrayAt groups g)) s := by
  have hzero (s : Fin (16#usize).val) :
      arrayAt (Array.repeat 16#usize aspis_core.field.QM31.ZERO) s = aspis_core.field.QM31.ZERO := by
    change (List.replicate (16#usize).val aspis_core.field.QM31.ZERO)[s.val] = _
    simp only [List.getElem_replicate]
  have hz : ∀ s, CanonQM31 (arrayAt (Array.repeat 16#usize aspis_core.field.QM31.ZERO) s) := by
    intro s
    rw [hzero]
    exact qm31_zero_canon
  obtain ⟨out,hout,cout,eout⟩ := weights_mask_group_loop_refines groups hg
    12 0#usize (by scalar_tac) _ hz
  refine ⟨out,hout,cout,?_⟩
  intro s
  rw [eout,hzero,absQM31_zero,zero_add,weights_mask_group_tail_sum,List.sum_ofFn]
  simp only [show (0#usize).val = 0 from by scalar_tac,Nat.zero_add,Fin.isLt,dif_pos,Fin.eta]
  rfl

#print axioms weights_mask_group_tail_sum
#print axioms weights_mask_group_loop_refines
#print axioms weights_mask_columns_refines
end
end AspisRefine
