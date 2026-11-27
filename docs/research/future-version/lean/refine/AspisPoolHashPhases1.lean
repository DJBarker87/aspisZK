import AspisPoolHashExternalRound1
import AspisPoolHashInternalRound1

/-! Terminating phase loops: four initial, fourteen internal, four final.
The state invariant is preserved at each emitted round. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11

@[step] theorem final_sboxes (constants : State) (iter : Range) (state : State)
    (cc : CanonicalWords11 constants) (hc : CanonicalWords11 state)
    (he : iter.end = 16#usize) (hs : iter.start.val ≤ 16) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0 iter state constants
      ⦃ CanonicalWords11 ⦄ := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0
  apply loop.spec_decr_nat (fun s => 16 - s.1.start.val) (RoundInv 16#usize)
    CanonicalWords11
  · rintro ⟨range, current⟩ ⟨hend,hbound,hcanon⟩
    dsimp only at hend hbound hcanon
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0.body
    apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec
      (fun _ => rfl) (fun _ _ => rfl) range)
    rintro ⟨opt,next⟩ ⟨hnext,hendnext⟩
    have hend' : next.end = 16#usize := hendnext.trans hend
    change range.start.val ≤ 16 at hbound
    by_cases hlt : range.start.val < range.end.val
    · rw [if_pos hlt] at hnext
      rcases hnext with ⟨rfl,hstart⟩
      have hi : range.start.val < 16 := by scalar_tac
      dsimp only
      step*
      dsimp only [RoundInv]
      refine ⟨⟨hend',?_,by assumption⟩,?_⟩ <;> scalar_tac
    · rw [if_neg hlt] at hnext
      rcases hnext with ⟨rfl,_⟩
      step*
  · exact ⟨he,hs,hc⟩


@[step] theorem initial_constant_spec (i : Usize) (hi : i.val < 4) :
    Array.index_usize aspis_statement.poseidon2.EXTERNAL_INITIAL i ⦃ CanonicalWords11 ⦄ := by
  apply spec_mono (Array.index_usize_spec _ i (by simpa using hi))
  intro c he
  rw [he]
  exact initial_constants _ (List.getElem_mem _)

@[step] theorem final_constant_spec (i : Usize) (hi : i.val < 4) :
    Array.index_usize aspis_statement.poseidon2.EXTERNAL_FINAL i ⦃ CanonicalWords11 ⦄ := by
  apply spec_mono (Array.index_usize_spec _ i (by simpa using hi))
  intro c he
  rw [he]
  exact final_constants _ (List.getElem_mem _)

@[step] theorem initial_phase (iter : Range) (state : State)
    (hc : CanonicalWords11 state) (he : iter.end = 4#usize)
    (hs : iter.start.val ≤ 4) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0 iter state
      ⦃ CanonicalWords11 ⦄ := by
  have hconstants := internal_constants
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0
  apply loop.spec_decr_nat (fun s => 4 - s.1.start.val) (RoundInv 4#usize)
    CanonicalWords11
  · rintro ⟨range,current⟩ ⟨hend,hbound,hcanon⟩
    dsimp only at hend hbound hcanon
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0.body
    apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec
      (fun _ => rfl) (fun _ _ => rfl) range)
    rintro ⟨opt,next⟩ ⟨hnext,hendnext⟩
    have hend' : next.end = 4#usize := hendnext.trans hend
    change range.start.val ≤ 4 at hbound
    by_cases hlt : range.start.val < range.end.val
    · rw [if_pos hlt] at hnext
      rcases hnext with ⟨rfl,hstart⟩
      have hi : range.start.val < 4 := by scalar_tac
      dsimp only
      step*
      dsimp only [RoundInv]
      refine ⟨⟨hend',?_,by assumption⟩,?_⟩ <;> scalar_tac
    · rw [if_neg hlt] at hnext
      rcases hnext with ⟨rfl,_⟩
      step*
  · exact ⟨he,hs,hc⟩

@[step] theorem internal_phase (iter : Range) (state : State)
    (hc : CanonicalWords11 state) (he : iter.end = 14#usize)
    (hs : iter.start.val ≤ 14) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop1 iter state
      ⦃ CanonicalWords11 ⦄ := by
  have hconstants := internal_constants
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1
  apply loop.spec_decr_nat (fun s => 14 - s.1.start.val) (RoundInv 14#usize)
    CanonicalWords11
  · rintro ⟨range,current⟩ ⟨hend,hbound,hcanon⟩
    dsimp only at hend hbound hcanon
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1.body
    apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec
      (fun _ => rfl) (fun _ _ => rfl) range)
    rintro ⟨opt,next⟩ ⟨hnext,hendnext⟩
    have hend' : next.end = 14#usize := hendnext.trans hend
    change range.start.val ≤ 14 at hbound
    by_cases hlt : range.start.val < range.end.val
    · rw [if_pos hlt] at hnext
      rcases hnext with ⟨rfl,hstart⟩
      have hi : range.start.val < 14 := by scalar_tac
      dsimp only
      step*
      dsimp only [RoundInv]
      refine ⟨⟨hend',?_,by assumption⟩,?_⟩ <;> scalar_tac
    · rw [if_neg hlt] at hnext
      rcases hnext with ⟨rfl,_⟩
      step*
  · exact ⟨he,hs,hc⟩

@[step] theorem final_phase (iter : Range) (state : State)
    (hc : CanonicalWords11 state) (he : iter.end = 4#usize)
    (hs : iter.start.val ≤ 4) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop2 iter state
      ⦃ CanonicalWords11 ⦄ := by
  have hconstants := internal_constants
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2
  apply loop.spec_decr_nat (fun s => 4 - s.1.start.val) (RoundInv 4#usize)
    CanonicalWords11
  · rintro ⟨range,current⟩ ⟨hend,hbound,hcanon⟩
    dsimp only at hend hbound hcanon
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2.body
    apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec
      (fun _ => rfl) (fun _ _ => rfl) range)
    rintro ⟨opt,next⟩ ⟨hnext,hendnext⟩
    have hend' : next.end = 4#usize := hendnext.trans hend
    change range.start.val ≤ 4 at hbound
    by_cases hlt : range.start.val < range.end.val
    · rw [if_pos hlt] at hnext
      rcases hnext with ⟨rfl,hstart⟩
      have hi : range.start.val < 4 := by scalar_tac
      dsimp only
      step*
      dsimp only [RoundInv]
      refine ⟨⟨hend',?_,by assumption⟩,?_⟩ <;> scalar_tac
    · rw [if_neg hlt] at hnext
      rcases hnext with ⟨rfl,_⟩
      step*
  · exact ⟨he,hs,hc⟩

#print axioms final_sboxes
#print axioms initial_constant_spec
#print axioms final_constant_spec
#print axioms initial_phase
#print axioms internal_phase
#print axioms final_phase
end AspisRefine.PoolHash1
end
