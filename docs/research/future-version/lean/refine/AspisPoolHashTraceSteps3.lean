import AspisPoolHashCarryInvariant3

/-! Named tree-loop steps for a finite certificate trace. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem nodes_read_bang3 {N : Usize} (nodes : Array Digest12 N) (i : Usize) (bound : i.val < N.val) :
    Array.index_usize nodes i = .ok (nodes[i.val]!) := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec nodes i (by simpa using bound))
  simpa only [Array.getElem!_Nat_eq,getElem!_pos,show i.val < nodes.val.length from by simpa using bound] using he

theorem nodes_set_self3 {N : Usize} (nodes : Array Digest12 N) (i : Usize) (bound : i.val < N.val) :
    Aeneas.Std.Array.set nodes i (nodes[i.val]!) = nodes := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp only [Array.set_val_eq,List.length_set]
  · intro j hj hj'
    have lhs : j < (Aeneas.Std.Array.set nodes i (nodes[i.val]!)).val.length := hj
    have eq : (Aeneas.Std.Array.set nodes i (nodes[i.val]!))[j]! = nodes[j]! := by
      by_cases same : i.val = j
      · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨same,hj'⟩,same]
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
    simpa only [Array.getElem!_Nat_eq,getElem!_pos,lhs,hj'] using eq

theorem reconstruct_zero_step3 (n : U64) (f : Frontier12) (empty : EmptyRoots12)
    (i : Nat) (bound : i < 20) (node out : Digest12) (zero : bitNat3 n.val i = 0)
    (parent : aspis_statement.pool_v1.format.pool_v1_tree_parent node (emptyAt3 empty i) = .ok out) :
    reconstructBody3 n f empty (⟨index3 i (by omega),index3 20 (by decide)⟩,node) =
      .ok (.cont (⟨index3 (i+1) (by omega),index3 20 (by decide)⟩,out)) := by
  have bitZero : (U64.wrapping_shr n (UScalar.cast .U32 (index3 i (by omega))) &&& (1#u64)) = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [tree_bit3 n _ (by simpa only [index_val3] using bound)]
    simpa only [index_val3,bitNat3,UScalar.ofNatCore_val_eq] using zero
  unfold reconstructBody3 IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
  simp only [range_next3 (⟨index3 i (by omega),index3 20 (by decide)⟩ : core.ops.range.Range Usize)
    (by simpa only [index_val3] using bound) (by simpa only [index_val3] using Nat.le_refl 20),
    bind_ok,uncurry_apply_pair,lift,bitZero,ite_true,empty_read3 empty i (by omega),parent,next_index3 i bound]

theorem reconstruct_one_step3 (n : U64) (f : Frontier12) (empty : EmptyRoots12)
    (i : Nat) (bound : i < 20) (node out : Digest12) (one : bitNat3 n.val i = 1)
    (parent : aspis_statement.pool_v1.format.pool_v1_tree_parent (f[i]!) node = .ok out) :
    reconstructBody3 n f empty (⟨index3 i (by omega),index3 20 (by decide)⟩,node) =
      .ok (.cont (⟨index3 (i+1) (by omega),index3 20 (by decide)⟩,out)) := by
  have bitOne := (tree_bit_one3 n (index3 i (by omega)) (by simpa only [index_val3] using bound)).mpr
    (by simpa only [index_val3] using one)
  have fr := nodes_read_bang3 f (index3 i (by omega)) (by simp only [index_val3,UScalar.ofNatCore_val_eq]; omega)
  simp only [index_val3] at fr
  unfold reconstructBody3 IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
  simp only [range_next3 (⟨index3 i (by omega),index3 20 (by decide)⟩ : core.ops.range.Range Usize)
    (by simpa only [index_val3] using bound) (by simpa only [index_val3] using Nat.le_refl 20),
    bind_ok,uncurry_apply_pair,lift,bitOne,show ¬(1#u64) = 0#u64 from by decide,ite_false,fr,parent,next_index3 i bound]

theorem reconstruct_finished3 (n : U64) (f : Frontier12) (empty : EmptyRoots12) (node : Digest12) :
    reconstructBody3 n f empty (⟨index3 20 (by decide),index3 20 (by decide)⟩,node) = .ok (.done node) := by
  unfold reconstructBody3 IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
  simp only [range_none3,bind_ok,uncurry_apply_pair]

theorem mask_bit3 (m i : Nat) (small : i < m) : bitNat3 (2^m-1) i = 1 := by
  have h := Nat.testBit_two_pow_sub_one m i
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true small] at h
  exact of_decide_eq_true h

theorem mask_end_bit3 (m : Nat) : bitNat3 (2^m-1) m = 0 := by
  have pos := Nat.two_pow_pos m
  unfold bitNat3
  rw [Nat.div_eq_of_lt (by omega),Nat.zero_mod]

#print axioms nodes_read_bang3
#print axioms nodes_set_self3
#print axioms reconstruct_zero_step3
#print axioms reconstruct_one_step3
#print axioms reconstruct_finished3
#print axioms mask_bit3
#print axioms mask_end_bit3
end AspisRefine.PoolHash3
end
