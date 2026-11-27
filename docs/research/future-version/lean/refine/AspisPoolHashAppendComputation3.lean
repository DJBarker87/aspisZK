import AspisPoolHashReconstruct3

/-! Append computation success and canonical outputs. The frontier-shape
and reconstruction-versus-validation join are deliberately separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle
@[local step] theorem carry_canonical3 (n : U64) (e : EmptyRoots12) (f : Frontier12)
    (c : Digest12) (l : Usize) (he : CanonicalNodes12 e) (hf : CanonicalNodes12 f)
    (hc : CanonicalWords11 c) (hl : l.val ≤ 20) : append_one_core_v1_loop n e f c l
      ⦃ fun s => CanonicalNodes12 s.1 ∧ CanonicalWords11 s.2.1 ∧ s.2.2.val ≤ 20 ⦄ :=
  carry_loop n e f c l he hf hc hl

@[local step] theorem append_location3 (n : U64) :
    aspis_statement.pool_v1.root_history.root_history_location n ⦃ fun _ => True ⦄ := by
  obtain ⟨location,success,_⟩ := root_location_success n
  rw [success,spec_ok]
  trivial

 theorem append_computation3 (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (bound : n.val+1 < 2^20) (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 frontier)
    (ec : CanonicalNodes12 empty) :
    ∃ (next : Tree12) (append : AppendOneV1),
      IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨n,oldRoot,frontier⟩ leaf empty =
        .ok (.Ok (next,append)) ∧ next.next_leaf_index.val = n.val+1 ∧
      append.leaf_index = n ∧ append.root_sequence = next.next_leaf_index ∧ append.root = next.root ∧
      CanonicalWords11 next.root ∧ CanonicalNodes12 next.frontier := by
  have nv : (U64.wrapping_add n (1#u64)).val = n.val+1 := by
    rw [U64.wrapping_add_val_eq,Nat.mod_eq_of_lt]
    · scalar_tac
    · have := n.hBounds; scalar_tac
  have hs : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨n,oldRoot,frontier⟩ leaf empty
      ⦃ fun r => ∃ (next : Tree12) (append : AppendOneV1), r = .Ok (next,append) ∧
        next.next_leaf_index.val = n.val+1 ∧ append.leaf_index = n ∧
        append.root_sequence = next.next_leaf_index ∧ append.root = next.root ∧
        CanonicalWords11 next.root ∧ CanonicalNodes12 next.frontier ⦄ := by
    unfold IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots append_one_core_v1
    step*
    all_goals try (refine ⟨_,_,rfl,?_,rfl,rfl,rfl,?_,?_⟩)
    all_goals simp_all [CarryInv,aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH]
    all_goals scalar_tac
  obtain ⟨_,success,next,append,rfl,props⟩ := spec_result hs
  exact ⟨next,append,success,props⟩

#print axioms carry_canonical3
#print axioms append_location3
#print axioms append_computation3
end AspisRefine.PoolHash3
end
