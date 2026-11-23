import AspisPoolHashAppendCoherent3
import AspisPoolHashTreeParent2

/-! Round 56, part 2a. The tail of the emitted root reconstruction as an authentication-path climb.

`Climb56 empty k x r` says: starting at level `k` with node `x`, hashing with the emitted `pool_v1_tree_parent` against the empty root of each level `k, k+1, .., 19` (the node is the left child)
yields `r`. `rec_loop_climb56` proves that the emitted `reconstruct_nonfull_root_from_level_loop`, run from level `k` on a node `x`, over a tree index whose bits at levels `k .. 19` are zero, returns an `r` with
`Climb56 empty k x r`; every hash it uses succeeds because every digest involved is canonical (`tree_parent_success`). `rec_zero_body56` and `rec_one_body56` are the two non-empty-chain body lemmas
(the round 3 file proves only the body at an empty-root node, `reconstruct_empty_body3`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash56
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.incremental_merkle

def Climb56 (empty : EmptyRoots12) (k : Nat) (x r : Digest12) : Prop :=
  if k < 20 then ∃ y, aspis_statement.pool_v1.format.pool_v1_tree_parent x (emptyAt3 empty k) = .ok y ∧ Climb56 empty (k+1) y r
  else x = r
termination_by 20 - k
decreasing_by omega

theorem climb_unfold56 (empty : EmptyRoots12) (k : Nat) (x r : Digest12) :
    Climb56 empty k x r ↔ (if k < 20 then ∃ y, aspis_statement.pool_v1.format.pool_v1_tree_parent x (emptyAt3 empty k) = .ok y ∧ Climb56 empty (k+1) y r
      else x = r) := by
  rw [Climb56]

theorem rec_zero_body56 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12)
    (i : Nat) (bound : i < 20) (zero : bitNat3 n.val i = 0) (node out : Digest12)
    (parent : aspis_statement.pool_v1.format.pool_v1_tree_parent node (emptyAt3 empty i) = .ok out) :
    reconstructBody3 n frontier empty
      (⟨index3 i (by omega),index3 20 (by decide)⟩,node) =
      .ok (.cont (⟨index3 (i+1) (by omega),index3 20 (by decide)⟩,out)) := by
  have bitZero : (U64.wrapping_shr n (UScalar.cast .U32 (index3 i (by omega))) &&& (1#u64)) = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [tree_bit3 n _ (by simpa only [index_val3] using bound)]
    simpa only [index_val3,bitNat3,UScalar.ofNatCore_val_eq] using zero
  unfold reconstructBody3 IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
  simp only [range_next3 (⟨index3 i (by omega),index3 20 (by decide)⟩ : core.ops.range.Range Usize) (by simpa only [index_val3] using bound) (by simpa only [index_val3] using Nat.le_refl 20),
    bind_ok,uncurry_apply_pair,lift,bitZero,eq_self_iff_true,ite_true,empty_read3 empty i (by omega),parent,
    next_index3 i bound]

theorem frontier_read56 (frontier : Frontier12) (i : Nat) (bound : i < 20) :
    Array.index_usize frontier (index3 i (by omega)) = .ok (frontier.val[i]'(by simp; omega)) := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec frontier (index3 i (by omega)) (by
    simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]
    omega))
  simpa only [index_val3] using he

theorem rec_one_body56 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12)
    (i : Nat) (bound : i < 20) (one : bitNat3 n.val i = 1) (node out : Digest12)
    (parent : aspis_statement.pool_v1.format.pool_v1_tree_parent (frontier.val[i]'(by simp; omega)) node = .ok out) :
    reconstructBody3 n frontier empty
      (⟨index3 i (by omega),index3 20 (by decide)⟩,node) =
      .ok (.cont (⟨index3 (i+1) (by omega),index3 20 (by decide)⟩,out)) := by
  have bitOne : (U64.wrapping_shr n (UScalar.cast .U32 (index3 i (by omega))) &&& (1#u64)) = 1#u64 := by
    apply UScalar.eq_of_val_eq
    rw [tree_bit3 n _ (by simpa only [index_val3] using bound)]
    simpa only [index_val3,bitNat3,UScalar.ofNatCore_val_eq] using one
  unfold reconstructBody3 IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
  simp only [range_next3 (⟨index3 i (by omega),index3 20 (by decide)⟩ : core.ops.range.Range Usize) (by simpa only [index_val3] using bound) (by simpa only [index_val3] using Nat.le_refl 20),
    bind_ok,uncurry_apply_pair,lift,bitOne,frontier_read56 frontier i bound,parent,
    next_index3 i bound]
  simp

theorem rec_end56 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12) (node : Digest12) :
    reconstructBody3 n frontier empty
      (⟨index3 20 (by decide),index3 20 (by decide)⟩,node) = .ok (.done node) := by
  unfold reconstructBody3 IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
  simp only [range_none3 (⟨index3 20 (by decide),index3 20 (by decide)⟩ : core.ops.range.Range Usize) (by simp only [index_val3] ; omega),bind_ok]
  rfl

theorem canonical_empty_at56 (empty : EmptyRoots12) (ec : CanonicalNodes12 empty) (k : Nat) (bound : k < 20) :
    CanonicalWords11 (emptyAt3 empty k) := by
  rw [empty_at_eq3 empty k (by omega)]
  exact ec _ (List.getElem_mem _)

theorem rec_loop_climb56 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12) (ec : CanonicalNodes12 empty) :
    ∀ (d k : Nat), 20 - k = d → (hk : k ≤ 20) → (∀ i, k ≤ i → i < 20 → bitNat3 n.val i = 0) →
    ∀ (node : Digest12), CanonicalWords11 node →
    ∃ r, CanonicalWords11 r ∧
      loop (reconstructBody3 n frontier empty) (⟨index3 k hk,index3 20 (by decide)⟩,node) = .ok r ∧
      Climb56 empty k node r := by
  intro d
  induction d with
  | zero =>
    intro k hd hk zeros node nc
    have k20 : k = 20 := by omega
    subst k20
    refine ⟨node,nc,loop_done3 _ _ _ (rec_end56 n frontier empty node),?_⟩
    rw [climb_unfold56]
    simp
  | succ d ih =>
    intro k hd hk zeros node nc
    have small : k < 20 := by omega
    obtain ⟨out,parent,oc⟩ := tree_parent_success node (emptyAt3 empty k) nc (canonical_empty_at56 empty ec k small)
    have body := rec_zero_body56 n frontier empty k small (zeros k (Nat.le_refl k) small) node out parent
    obtain ⟨r,rc,run,climb⟩ := ih (k+1) (by omega) (by omega) (fun i hi hi' => zeros i (by omega) hi') out oc
    refine ⟨r,rc,?_,?_⟩
    · rw [loop_cont3 _ _ _ body]
      exact run
    · rw [climb_unfold56]
      simp only [small,ite_true]
      exact ⟨out,parent,climb⟩

#print axioms rec_zero_body56
#print axioms rec_one_body56
#print axioms rec_end56
#print axioms rec_loop_climb56
end AspisRefine.PoolHash56
end
