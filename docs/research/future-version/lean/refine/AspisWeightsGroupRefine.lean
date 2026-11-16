import AspisWeightsProductRows
import AspisWeightsInactiveGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
attribute [local irreducible] absQM31 CanonQM31
open scoped BigOperators
noncomputable section

theorem weights_group_source (j : Fin 64) :
    (arrayAt weights.S2_INACTIVE_GROUPS j).val = (AspisWeightsInactive.group j).val := by
  fin_cases j <;> simp [arrayAt,weights.S2_INACTIVE_GROUPS,AspisWeightsInactive.group]

theorem weights_range_next (i e : Usize) (hi : i.val < e.val) (he : e.val ≤ 4096) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize {start := i, «end» := e} =
      .ok (some i,{start := Usize.wrapping_add i 1#usize, «end» := e}) := by
  obtain ⟨j,hj,h⟩ := usize_range_next_lt i e hi
  have hv := pairing_count_increment i (by omega)
  have hj' : j = Usize.wrapping_add i 1#usize := UScalar.val_eq_imp _ _ (by rw [hv]; exact hj)
  simpa only [hj'] using h

def weightsGroupTail (e : Fin 64 → QM31Exact) : Nat → Nat → Fin 12 → QM31Exact
  | 0,_,_ => 0
  | n+1,i,g => (if h : i < 64 then if AspisWeightsInactive.group ⟨i,h⟩ = g then e ⟨i,h⟩ else 0 else 0) +
      weightsGroupTail e n (i+1) g

theorem weights_group_tail_sum (e : Fin 64 → QM31Exact) (n i : Nat) (g : Fin 12) :
    weightsGroupTail e n i g =
      (List.ofFn (fun j : Fin n => if h : i+j.val < 64 then
        if AspisWeightsInactive.group ⟨i+j.val,h⟩ = g then e ⟨i+j.val,h⟩ else 0 else 0)).sum := by
  induction n generalizing i with
  | zero => simp [weightsGroupTail]
  | succ n ih => simp [weightsGroupTail,List.ofFn_succ,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Counted source group updates; the table and every array/write bound are proved. -/
theorem weights_group_loop_refines (eq : Array aspis_core.field.QM31 64#usize)
    (he : ∀ j, CanonQM31 (arrayAt eq j))
    (n : Nat) (i : Usize) (hi : i.val+n = 64)
    (groups : Array aspis_core.field.QM31 12#usize)
    (hg : ∀ g, CanonQM31 (arrayAt groups g)) :
    ∃ out, weights.inactive_groups_loop {start := i, «end» := 64#usize} eq groups = .ok out ∧
      (∀ g, CanonQM31 (arrayAt out g)) ∧
      ∀ g : Fin 12, absQM31 (arrayAt out g) = absQM31 (arrayAt groups g) +
        weightsGroupTail (fun j => absQM31 (arrayAt eq j)) n i.val g := by
  induction n generalizing i groups with
  | zero =>
    refine ⟨groups,?_,hg,by intro g; simp [weightsGroupTail]⟩
    have hn := usize_range_next_ge i 64#usize (by scalar_tac)
    unfold weights.inactive_groups_loop
    rw [loop]
    simp [weights.inactive_groups_loop.body,hn,uncurry]
  | succ n ih =>
    have hil : i.val < 64 := by omega
    have hn := weights_range_next i 64#usize (by scalar_tac) (by scalar_tac)
    have hin := pairing_count_increment i (by omega)
    let j : Fin 64 := ⟨i.val,hil⟩
    let g := AspisWeightsInactive.group j
    let slot := UScalar.cast .Usize (arrayAt weights.S2_INACTIVE_GROUPS j)
    have eslot : slot.val = g.val := by
      dsimp [slot,g]
      rw [U8.cast_Usize_val_eq,weights_group_source]
    have hs : slot.val < (12#usize).val := by have := g.isLt; scalar_tac
    obtain ⟨v,hv,cv,ev⟩ := qm31_add_refines (arrayAt groups ⟨slot.val,hs⟩)
      (arrayAt eq j) (hg _) (he _)
    let groups1 := Aeneas.Std.Array.set groups slot v
    have cg1 : ∀ g, CanonQM31 (arrayAt groups1 g) := by
      intro g
      dsimp [groups1]
      rw [arrayAt_set]
      split
      · exact cv
      · exact hg g
    obtain ⟨out,hout,cout,eout⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) groups1 cg1
    refine ⟨out,?_,cout,?_⟩
    · have body : weights.inactive_groups_loop.body eq {start := i, «end» := 64#usize} groups =
          .ok (.cont ({start := Usize.wrapping_add i 1#usize, «end» := 64#usize},groups1)) := by
        simp only [weights.inactive_groups_loop.body,hn,bind_ok,uncurry,
          array_index_at weights.S2_INACTIVE_GROUPS i hil,bind_lift,array_index_at eq i hil]
        change (do
          let q ← Array.index_usize groups slot
          let q2 ← aspis_core.field.QM31.add q (arrayAt eq j)
          let a ← Array.update groups slot q2
          .ok (ControlFlow.cont (β := Array aspis_core.field.QM31 12#usize)
            (({start := Usize.wrapping_add i 1#usize, «end» := 64#usize} : core.ops.range.Range Usize),a))) = _
        simp [Bind.bind,array_index_at groups slot hs,hv,weights_array_update groups slot hs v,groups1]

      unfold weights.inactive_groups_loop at hout ⊢
      rw [loop]
      simpa only [body,bind_ok] using hout
    · intro a
      rw [eout,hin,weightsGroupTail,dif_pos hil]
      dsimp [groups1]
      rw [arrayAt_set]
      by_cases ha : g = a
      · subst a
        have hidx : (⟨slot.val,hs⟩ : Fin (12#usize).val) = g := Fin.ext eslot
        simp only [eslot,ite_true,ev,hidx]
        simp only [g,j,ite_true,Fin.eta,add_assoc]
      · have hidx : a.val ≠ slot.val := by
          intro h
          apply ha
          apply Fin.ext
          exact eslot.symm.trans h.symm
        simp only [hidx,ite_false]
        have hga : AspisWeightsInactive.group ⟨i.val,hil⟩ ≠ a := ha
        simp only [hga,ite_false,zero_add]

theorem weights_inactive_groups_refines (eq : Array aspis_core.field.QM31 64#usize)
    (he : ∀ j, CanonQM31 (arrayAt eq j)) :
    ∃ out, weights.inactive_groups eq = .ok out ∧ (∀ g, CanonQM31 (arrayAt out g)) ∧
      ∀ g : Fin 12, absQM31 (arrayAt out g) =
        AspisWeightsInactive.groupSum (fun j => absQM31 (arrayAt eq j)) g := by
  have hzero (g : Fin (12#usize).val) :
      arrayAt (Array.repeat 12#usize aspis_core.field.QM31.ZERO) g = aspis_core.field.QM31.ZERO := by
    change (List.replicate (12#usize).val aspis_core.field.QM31.ZERO)[g.val] = _
    simp only [List.getElem_replicate]
  have hz : ∀ g, CanonQM31 (arrayAt (Array.repeat 12#usize aspis_core.field.QM31.ZERO) g) := by
    intro g
    rw [hzero]
    exact qm31_zero_canon
  obtain ⟨out,hout,cout,eout⟩ := weights_group_loop_refines eq he 64 0#usize
    (by scalar_tac) _ hz
  refine ⟨out,hout,cout,?_⟩
  intro g
  rw [eout,hzero,absQM31_zero,zero_add,weights_group_tail_sum,List.sum_ofFn]
  simp only [show (0#usize).val = 0 from by scalar_tac,Nat.zero_add,Fin.isLt,dif_pos,Fin.eta]
  rfl

#print axioms weights_group_source
#print axioms weights_range_next
#print axioms weights_group_tail_sum
#print axioms weights_group_loop_refines
#print axioms weights_inactive_groups_refines
end
end AspisRefine
