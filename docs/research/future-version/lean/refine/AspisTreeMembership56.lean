import AspisTreeMembershipClimb56

/-! Round 56, part 2b. `reconstruct_two56`: the emitted `reconstruct_nonfull_root_from_level` on a tree of next leaf index 2 whose frontier holds `c1` at level 1, started at level 1, returns a canonical `r` with
`Climb56 empty 1 c1 r`: the level-1 body is the non-empty-chain body `rec_one_body56` (left child `c1`, right sibling `empty[1]`), levels 2 .. 19 are `rec_loop_climb56`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash56
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.incremental_merkle

theorem reconstruct_two56 (empty : EmptyRoots12) (ec : CanonicalNodes12 empty) (c1 : Digest12) (cc1 : CanonicalWords11 c1)
    (frontier2 : Frontier12) (root0 : Digest12) (nextIndex : U64) (hn : nextIndex.val = 2)
    (l : Usize) (hl : l.val = 1) (hf : frontier2.val[1]'(by simp) = c1) :
    ∃ r, CanonicalWords11 r ∧
      IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level ⟨nextIndex,root0,frontier2⟩ empty l = .ok (.Ok r) ∧
      Climb56 empty 1 c1 r := by
  obtain ⟨capacity,cap,value⟩ := spec_result capacity3
  have lidx : l = index3 1 (by decide) := by apply UScalar.eq_of_val_eq; simp [index_val3,hl]
  subst lidx
  obtain ⟨out,parent,oc⟩ := tree_parent_success c1 (emptyAt3 empty 1) cc1 (canonical_empty_at56 empty ec 1 (by omega))
  have bit1 : bitNat3 nextIndex.val 1 = 1 := by simp [bitNat3,hn]
  have body := rec_one_body56 nextIndex frontier2 empty 1 (by omega) bit1 (emptyAt3 empty 1) out (by simpa only [hf] using parent)
  have zeros : ∀ i, 2 ≤ i → i < 20 → bitNat3 nextIndex.val i = 0 := by
    intro i hi _
    unfold bitNat3
    rw [hn]
    have four : 4 ≤ 2^i := by
      calc 4 = 2^2 := by norm_num
        _ ≤ 2^i := Nat.pow_le_pow_right (by omega) hi
    rw [Nat.div_eq_of_lt (by omega)]
  obtain ⟨r,rc,run,climb⟩ := rec_loop_climb56 nextIndex frontier2 empty ec 18 2 (by omega) (by omega) zeros out oc
  refine ⟨r,rc,?_,?_⟩
  · have low : ¬nextIndex ≥ capacity := by scalar_tac
    have le : ¬(index3 1 (by decide)) > index3 20 (by decide) := by
      intro h
      simp only [GT.gt,UScalar.lt_equiv,index_val3] at h
      omega
    have depth : aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH = index3 20 (by decide) := by
      unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
      apply UScalar.eq_of_val_eq
      simp only [index_val3,UScalar.ofNatCore_val_eq]
    unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
    simp only [cap,bind_ok,low,ite_false,le,empty_read3 empty 1 (by omega),depth]
    rw [reconstruct_loop_frame3,loop_cont3 _ _ _ body]
    rw [run]
    simp only [bind_ok]
  · rw [climb_unfold56]
    simp only [show (1:Nat) < 20 from by omega,ite_true]
    exact ⟨out,parent,by simpa using climb⟩

#print axioms reconstruct_two56
end AspisRefine.PoolHash56
end
