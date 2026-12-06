import AspisPoolHashCarryResult3
import AspisPoolHashRootJoinClosed3

/-! Append correctness with the explicit empty-root recurrence premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

def TreeAppendCoherentGoal3 : Prop :=
  ∀ (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12),
    n.val < 2^20 → CanonicalWords11 leaf → CanonicalNodes12 frontier →
    CanonicalNodes12 empty → FrontierShape12 n frontier empty → EmptyChain3 empty →
    ∃ (next : Tree12) (append : AppendOneV1),
      IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨n,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)) ∧
      next.next_leaf_index.val = n.val+1 ∧ append.leaf_index = n ∧
      append.root_sequence = next.next_leaf_index ∧ append.root = next.root ∧
      CanonicalWords11 next.root ∧ CanonicalNodes12 next.frontier ∧
      FrontierShape12 next.next_leaf_index next.frontier empty ∧
      IncrementalMerkleTreeV1.validate_with_empty_roots next empty = .ok (.Ok ())

theorem validate_full3 (n : U64) (root : Digest12) (f : Frontier12) (empty : EmptyRoots12)
    (full : n.val = 2^20) (shape : FrontierShape12 n f empty) :
    IncrementalMerkleTreeV1.validate_with_empty_roots ⟨n,root,f⟩ empty = .ok (.Ok ()) := by
  obtain ⟨cap,capacity,value⟩ := spec_result capacity3
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots
  simp only [capacity,bind_ok,show ¬n > cap from by scalar_tac,ite_false,
    validate_shape3 n f empty shape,ite_true,show ¬n = 0#u64 from by scalar_tac,
    show ¬n < cap from by scalar_tac]

theorem append_coherent3 : TreeAppendCoherentGoal3 := by
  intro n oldRoot leaf frontier empty bound lc fc ec shape chain
  obtain ⟨f,c,l,carry,inv,stop⟩ := carry_from_zero3 n empty frontier leaf ec fc lc
  let nextIndex := U64.wrapping_add n (1#u64)
  have nv : nextIndex.val = n.val+1 := by
    dsimp only [nextIndex]
    rw [U64.wrapping_add_val_eq,Nat.mod_eq_of_lt]
    · scalar_tac
    · have := n.hBounds
      scalar_tac
  obtain ⟨cap,capacity,cv⟩ := spec_result capacity3
  have ncap : ¬n = cap := by scalar_tac
  obtain ⟨history,location,_⟩ := root_location_success nextIndex
  dsimp only [nextIndex] at location
  by_cases full : l.val = 20
  · have nextFull : nextIndex.val = 2^20 := nv.trans (full_after_carry3 n l bound full inv.2.2.2.1)
    have nextShape := frontier_after_full3 n nextIndex empty frontier f c l inv full
    have valid := validate_full3 nextIndex c f empty nextFull nextShape
    have levelEq : l = aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
      unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
      apply UScalar.eq_of_val_eq
      simpa only [UScalar.ofNatCore_val_eq] using full
    refine ⟨⟨nextIndex,c,f⟩,⟨n,nextIndex,c,history⟩,?_,nv,rfl,rfl,rfl,inv.2.1,inv.1,nextShape,valid⟩
    unfold IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots append_one_core_v1
    simp only [capacity,ncap,ite_false,carry,bind_ok,uncurry_apply_pair,lift,levelEq,ite_true,location,nextIndex]
  · have small : l.val < 20 := by have := inv.2.2.1; omega
    have zero := stop.resolve_left full
    have nextBound : nextIndex.val < 2^20 := by
      rw [nv]
      exact nonfull_after_stop3 n l bound small inv.2.2.2.1 zero
    let nextF := Aeneas.Std.Array.set f l c
    have nextCanon : CanonicalNodes12 nextF := canonical_set3 f l c inv.1 inv.2.1
    have nextShape : FrontierShape12 nextIndex nextF empty := frontier_after_stop3 n nextIndex empty frontier f c l shape inv small zero nv
    obtain ⟨_,update,rfl⟩ := spec_result (Array.update_spec f l c (by scalar_tac))
    obtain ⟨_,reconstruction,root,rfl,rootCanon⟩ := spec_result (reconstruct3
      ⟨nextIndex,Array.repeat 8#usize (0#u32),nextF⟩ empty l nextBound inv.2.2.1 nextCanon ec)
    dsimp only [nextIndex,nextF] at reconstruction
    have zeros : ∀ i < l.val, bitNat3 nextIndex.val i = 0 := by
      intro i hi
      have b := trailing_increment3 l.val n.val inv.2.2.2.1 zero i
      simpa only [←nv,hi,ite_true] using b
    have reconstructed : IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
        ⟨nextIndex,root,nextF⟩ empty (0#usize) = .ok (.Ok root) := by
      rw [reconstruction_join3 _ _ _ nextBound inv.2.2.1 chain zeros,
        reconstruct_root_irrelevant3 nextIndex root (Array.repeat 8#usize (0#u32)) nextF empty l]
      exact reconstruction
    have valid := validate_reconstructed3 nextIndex root nextF empty (by omega) nextBound nextShape reconstructed
    refine ⟨⟨nextIndex,root,nextF⟩,⟨n,nextIndex,root,history⟩,?_,nv,rfl,rfl,rfl,rootCanon,nextCanon,nextShape,valid⟩
    have levelNe : l ≠ aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
      unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
      scalar_tac
    unfold IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots append_one_core_v1
    simp only [capacity,ncap,ite_false,carry,bind_ok,uncurry_apply_pair,lift,levelNe,
      update,aspis_core.field.M31.ZERO,reconstruction,location,nextIndex,nextF]

#print axioms TreeAppendCoherentGoal3
#print axioms validate_full3
#print axioms append_coherent3
end AspisRefine.PoolHash3
end
