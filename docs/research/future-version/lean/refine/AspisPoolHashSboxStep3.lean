import AspisPoolHashSboxExact3
import AspisPoolHashLinearProbe3

/-! A symbolic range step and a single emitted external S-box body. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1

theorem range_next3 (it : core.ops.range.Range Usize) (lt : it.start.val < it.end.val)
    (bound : it.end.val ≤ 20) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it =
      .ok (some it.start,⟨Usize.wrapping_add it.start (1#usize),it.end⟩) := by
  obtain ⟨⟨opt,next⟩,he,hopt,hs,heq⟩ := spec_result
    (core.iter.range.IteratorRange.next_UScalar_some_spec (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize) (fun _ => rfl) (fun _ _ => rfl) it lt)
  have ws : (Usize.wrapping_add it.start (1#usize)).val = it.start.val+1 := by
    rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt]
    · scalar_tac
    · have := (20#usize).hSize; scalar_tac
  have ns : next.start = Usize.wrapping_add it.start (1#usize) := UScalar.eq_of_val_eq (hs.trans ws.symm)
  have ne : next = ⟨Usize.wrapping_add it.start (1#usize),it.end⟩ := by
    cases next
    congr
  simpa only [hopt,ne] using he

theorem range_none3 (it : core.ops.range.Range Usize) (ge : it.end.val ≤ it.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it = .ok (none,it) := by
  obtain ⟨⟨opt,next⟩,he,rfl,rfl⟩ := spec_result
    (core.iter.range.IteratorRange.next_UScalar_none_spec (partialOrdInst := core.cmp.PartialOrdUsize) (fun _ _ => rfl) it ge)
  exact he

theorem sbox_body3 (constants state : Array U32 16#usize) (i : Usize) (bound : i.val < 16)
    (hs : Canon (state.val[i.val]'(by simpa using bound)))
    (hc : Canon (constants.val[i.val]'(by simpa using bound))) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body constants ⟨i,16#usize⟩ state =
      .ok (.cont (⟨Usize.wrapping_add i (1#usize),16#usize⟩,
        Aeneas.Std.Array.set state i (pow5Word3 (modWord3
          ((state.val[i.val]'(by simpa using bound)).val+(constants.val[i.val]'(by simpa using bound)).val))))) := by
  obtain ⟨_,sg,rfl⟩ := spec_result (Array.index_usize_spec state i (by simpa using bound))
  obtain ⟨_,cg,rfl⟩ := spec_result (Array.index_usize_spec constants i (by simpa using bound))
  obtain ⟨_,ug,rfl⟩ := spec_result (Array.update_spec state i
    (pow5Word3 (modWord3 ((state.val[i.val]'(by simpa using bound)).val+
      (constants.val[i.val]'(by simpa using bound)).val))) (by simpa using bound))
  have rn : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i,16#usize⟩
      ⦃ fun p => p = (some i,(⟨Usize.wrapping_add i (1#usize),16#usize⟩ : core.ops.range.Range Usize)) ⦄ := by
    rw [range_next3 _ (by simpa using bound) (by scalar_tac),spec_ok]
  have bspec : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body constants ⟨i,16#usize⟩ state
      ⦃ fun r => r = .cont (⟨Usize.wrapping_add i (1#usize),16#usize⟩,
        Aeneas.Std.Array.set state i (pow5Word3 (modWord3
          ((state.val[i.val]'(by simpa using bound)).val+(constants.val[i.val]'(by simpa using bound)).val)))) ⦄ := by
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body
    apply spec_bind rn
    intro p hp
    subst p
    try dsimp only
    simp only [sg,cg,add_returns3 _ _ hs hc,pow5_returns3 _ (mod_word_canonical3 _),ug,bind_ok,spec_ok]
  obtain ⟨_,he,rfl⟩ := spec_result bspec
  exact he

#print axioms range_next3
#print axioms range_none3
#print axioms sbox_body3
end AspisRefine.PoolHash3
end
