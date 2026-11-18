import AspisPoolHashRootAppendBytes2

/-! Symbolic success invariants for the two emitted tree loops. Neither loop
is expanded into twenty iterations. No root value is computed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1
open aspis_statement.pool_v1.incremental_merkle

@[step] theorem parent_step (left right : Digest12)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right) :
    aspis_statement.pool_v1.format.pool_v1_tree_parent left right ⦃ CanonicalWords11 ⦄ := by
  obtain ⟨out,he,hc⟩ := tree_parent_success left right hl hr
  rw [he,spec_ok]
  exact hc

@[step] theorem nodes_update {N : Usize} (nodes : Array Digest12 N) (i : Usize) (node : Digest12)
    (hc : CanonicalNodes12 nodes) (hi : i.val < N.val) (hn : CanonicalWords11 node) :
    Array.update nodes i node ⦃ CanonicalNodes12 ⦄ := by
  apply spec_mono (Array.update_spec nodes i node (by simpa using hi))
  intro out he
  rw [he]
  intro x hx
  simp only [Array.set_val_eq] at hx
  rcases List.mem_or_eq_of_mem_set hx with hm | rfl
  · exact hc x hm
  · exact hn

 def CarryInv (s : Frontier12 × Digest12 × Usize) : Prop :=
  CanonicalNodes12 s.1 ∧ CanonicalWords11 s.2.1 ∧ s.2.2.val ≤ 20

 theorem carry_loop (n : U64) (empty : EmptyRoots12) (frontier : Frontier12)
    (carry : Digest12) (level : Usize) (he : CanonicalNodes12 empty)
    (hf : CanonicalNodes12 frontier) (hc : CanonicalWords11 carry) (hl : level.val ≤ 20) :
    append_one_core_v1_loop n empty frontier carry level ⦃ CarryInv ⦄ := by
  have nextval : ∀ j : Usize, j.val < 20 → (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
    intro j hj
    rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt]
    · scalar_tac
    · have hs := (20#usize).hSize
      scalar_tac
  unfold append_one_core_v1_loop
  apply loop.spec_decr_nat (fun s => 20 - s.2.2.val) CarryInv CarryInv
  · rintro ⟨f,c,l⟩ ⟨hfc,hcc,hlc⟩
    dsimp only at hfc hcc hlc
    unfold append_one_core_v1_loop.body aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    step*
    all_goals try (dsimp only [CarryInv]; scalar_tac)
    have hnext : carry_level1.val = l.val + 1 := by
      rw [carry_level1_post,nextval _ (by scalar_tac)]
    exact ⟨⟨a2_post,carry1_post,by scalar_tac⟩,by scalar_tac⟩
  · exact ⟨hf,hc,hl⟩

 def ReconstructInv (s : core.ops.range.Range Usize × Digest12) : Prop :=
  s.1.end = 20#usize ∧ s.1.start.val ≤ 20 ∧ CanonicalWords11 s.2

 theorem reconstruct_loop (iter : core.ops.range.Range Usize) (n : U64)
    (frontier : Frontier12) (empty : EmptyRoots12) (node : Digest12)
    (he : iter.end = 20#usize) (hi : iter.start.val ≤ 20)
    (hf : CanonicalNodes12 frontier) (hc : CanonicalNodes12 empty)
    (hn : CanonicalWords11 node) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop iter n frontier empty node
      ⦃ CanonicalWords11 ⦄ := by
  unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
  apply loop.spec_decr_nat (fun s => 20 - s.1.start.val) ReconstructInv CanonicalWords11
  · rintro ⟨range,current⟩ ⟨hend,hbound,hcanon⟩
    dsimp only at hend hbound hcanon
    unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
    apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec
      (fun _ => rfl) (fun _ _ => rfl) range)
    rintro ⟨opt,next⟩ ⟨hnext,hendnext⟩
    have hend' : next.end = 20#usize := hendnext.trans hend
    by_cases hlt : range.start.val < range.end.val
    · rw [if_pos hlt] at hnext
      rcases hnext with ⟨rfl,hstart⟩
      have hi' : range.start.val < 20 := by scalar_tac
      dsimp only
      step*
      all_goals (dsimp only [ReconstructInv]; scalar_tac)
    · rw [if_neg hlt] at hnext
      rcases hnext with ⟨rfl,_⟩
      step*
  · exact ⟨he,hi,hn⟩

#print axioms parent_step
#print axioms nodes_update
#print axioms carry_loop
#print axioms reconstruct_loop
end AspisRefine.PoolHash2
end
