import AspisPoolHashSboxExact3
import AspisPoolHashLinearProbe3

/-! A symbolic range step and a single emitted external S-box body. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1

theorem width16_bound3 : 16 ≤ UScalar.cMax .Usize := by decide

def nextSmall3 (i : Usize) (bound : i.val < 20) : Usize :=
  UScalar.ofNatCore (i.val+1) (by
    have size := (20#usize).hSize
    scalar_tac)

@[simp] theorem next_small_val3 (i : Usize) (bound : i.val < 20) :
    (nextSmall3 i bound).val = i.val+1 := by simp only [nextSmall3,UScalar.ofNatCore_val_eq]

theorem range_next3 (it : core.ops.range.Range Usize) (lt : it.start.val < it.end.val)
    (bound : it.end.val ≤ 20) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it =
      .ok (some it.start,⟨nextSmall3 it.start (by omega),it.end⟩) := by
  obtain ⟨⟨opt,next⟩,he,hopt,hs,heq⟩ := spec_result
    (core.iter.range.IteratorRange.next_UScalar_some_spec (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize) (fun _ => rfl) (fun _ _ => rfl) it lt)
  have ns : next.start = nextSmall3 it.start (by omega) := by
    apply UScalar.eq_of_val_eq
    simpa only [next_small_val3] using hs
  have ne : next = ⟨nextSmall3 it.start (by omega),it.end⟩ := by
    cases next
    congr
  simpa only [hopt,ne] using he

theorem range_none3 (it : core.ops.range.Range Usize) (ge : it.end.val ≤ it.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it = .ok (none,it) := by
  obtain ⟨⟨opt,next⟩,he,rfl,rfl⟩ := spec_result
    (core.iter.range.IteratorRange.next_UScalar_none_spec (partialOrdInst := core.cmp.PartialOrdUsize) (fun _ _ => rfl) it ge)
  exact he

theorem sbox_body3 (constants state : Array U32 (Usize.ofNat 16 width16_bound3)) (i : Usize) (bound : i.val < 16)
    (hs : Canon (state.val[i.val]'(by simpa using bound)))
    (hc : Canon (constants.val[i.val]'(by simpa using bound))) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body constants ⟨i,(Usize.ofNat 16 width16_bound3)⟩ state =
      .ok (.cont (⟨nextSmall3 i (by omega),(Usize.ofNat 16 width16_bound3)⟩,
        Aeneas.Std.Array.set state i (pow5Word3 (modWord3
          ((state.val[i.val]'(by simpa using bound)).val+(constants.val[i.val]'(by simpa using bound)).val))))) := by
  obtain ⟨_,sg,rfl⟩ := spec_result (Array.index_usize_spec state i (by simpa using bound))
  obtain ⟨_,cg,rfl⟩ := spec_result (Array.index_usize_spec constants i (by simpa using bound))
  obtain ⟨_,ug,rfl⟩ := spec_result (Array.update_spec state i
    (pow5Word3 (modWord3 ((state.val[i.val]'(by simpa using bound)).val+
      (constants.val[i.val]'(by simpa using bound)).val))) (by simpa using bound))
  have rn : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i,(Usize.ofNat 16 width16_bound3)⟩
      ⦃ fun p => p = (some i,(⟨nextSmall3 i (by omega),(Usize.ofNat 16 width16_bound3)⟩ : core.ops.range.Range Usize)) ⦄ := by
    rw [range_next3 _ (by simpa using bound) (by scalar_tac),spec_ok]
  have bspec : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body constants ⟨i,(Usize.ofNat 16 width16_bound3)⟩ state
      ⦃ fun r => r = .cont (⟨nextSmall3 i (by omega),(Usize.ofNat 16 width16_bound3)⟩,
        Aeneas.Std.Array.set state i (pow5Word3 (modWord3
          ((state.val[i.val]'(by simpa using bound)).val+(constants.val[i.val]'(by simpa using bound)).val)))) ⦄ := by
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body
    apply spec_bind rn
    intro p hp
    subst p
    try simp only [uncurry'_pair]
    trace_state
    simp only [sg,cg,add_returns3 _ _ hs hc,pow5_returns3 _ (mod_word_canonical3 _),ug,bind_ok,spec_ok]
  obtain ⟨_,he,rfl⟩ := spec_result bspec
  exact he

#print axioms width16_bound3
#print axioms next_small_val3
#print axioms range_next3
#print axioms range_none3
#print axioms sbox_body3
end AspisRefine.PoolHash3
end
