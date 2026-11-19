import AspisPoolHashLoopPrefix3

/-! The empty-chain premise and the zero-prefix reconstruction join.
The premise is explicit; canonical words alone do not supply it. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

def emptyAt3 (empty : EmptyRoots12) (i : Nat) : Digest12 :=
  if h : i < 21 then empty.val[i]'(by simpa using h) else zeroDigest

def EmptyChain3 (empty : EmptyRoots12) : Prop :=
  ∀ i : Fin 20, aspis_statement.pool_v1.format.pool_v1_tree_parent
    (emptyAt3 empty i.val) (emptyAt3 empty i.val) = .ok (emptyAt3 empty (i.val+1))

theorem empty_at_eq3 (empty : EmptyRoots12) (i : Nat) (bound : i < 21) :
    emptyAt3 empty i = empty.val[i]'(by simpa using bound) := by
  unfold emptyAt3
  rw [dif_pos bound]

theorem empty_read_level3 (empty : EmptyRoots12) (level : Usize) (bound : level.val ≤ 20) :
    Array.index_usize empty level = .ok (emptyAt3 empty level.val) := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec empty level (by
    simp only [Array.length,Array.length_eq,UScalar.ofNatCore_val_eq]
    omega))
  rw [empty_at_eq3 _ _ (by omega)]
  exact he

theorem empty_read3 (empty : EmptyRoots12) (i : Nat) (bound : i ≤ 20) :
    Array.index_usize empty (index3 i bound) = .ok (emptyAt3 empty i) := by
  simpa only [index_val3] using empty_read_level3 empty (index3 i bound) (by simpa only [index_val3] using bound)

theorem loop_prefix_fin3 {α β : Type} (body : α → Result (ControlFlow α β))
    (n : Nat) (states : Fin (n+1) → α)
    (steps : ∀ i : Fin n, body (states ⟨i.val,by omega⟩) = .ok (.cont (states ⟨i.val+1,by omega⟩))) :
    loop body (states ⟨0,by omega⟩) = loop body (states ⟨n,by omega⟩) := by
  let bounded : Nat → α := fun i => states ⟨min i n,by omega⟩
  have step : ∀ i < n, body (bounded i) = .ok (.cont (bounded (i+1))) := by
    intro i hi
    simpa only [bounded,Nat.min_eq_left (by omega : i ≤ n),Nat.min_eq_left (by omega : i+1 ≤ n)] using steps ⟨i,hi⟩
  simpa only [bounded,Nat.zero_min,Nat.min_self] using loop_prefix3 body bounded n step

def reconstructBody3 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12)
    (s : core.ops.range.Range Usize × Digest12) : Result (ControlFlow (core.ops.range.Range Usize × Digest12) Digest12) :=
  IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body n frontier empty s.1 s.2

theorem reconstruct_loop_frame3 (it : core.ops.range.Range Usize) (n : U64) (frontier : Frontier12)
    (empty : EmptyRoots12) (node : Digest12) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop it n frontier empty node =
      loop (reconstructBody3 n frontier empty) (it,node) := by
  unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop reconstructBody3
  congr 1
  all_goals funext p
  all_goals rcases p with ⟨iter,current⟩
  all_goals simp only [uncurry_apply_pair]

theorem reconstruct_empty_body3 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12)
    (i : Nat) (bound : i < 20) (chain : EmptyChain3 empty) (zero : bitNat3 n.val i = 0) :
    reconstructBody3 n frontier empty
      (⟨index3 i (by omega),index3 20 (by decide)⟩,emptyAt3 empty i) =
      .ok (.cont (⟨index3 (i+1) (by omega),index3 20 (by decide)⟩,emptyAt3 empty (i+1))) := by
  have bitZero : (U64.wrapping_shr n (UScalar.cast .U32 (index3 i (by omega))) &&& (1#u64)) = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [tree_bit3 n _ (by simpa only [index_val3] using bound)]
    simpa only [index_val3,bitNat3,UScalar.ofNatCore_val_eq] using zero
  have parent := chain ⟨i,bound⟩
  unfold reconstructBody3 IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
  simp only [range_next3 (⟨index3 i (by omega),index3 20 (by decide)⟩ : core.ops.range.Range Usize) (by simpa only [index_val3] using bound) (by simpa only [index_val3] using Nat.le_refl 20),
    bind_ok,uncurry_apply_pair,lift,bitZero,eq_self_iff_true,ite_true,empty_read3 empty i (by omega),parent,
    next_index3 i bound]

#print axioms EmptyChain3
#print axioms empty_at_eq3
#print axioms empty_read_level3
#print axioms empty_read3
#print axioms loop_prefix_fin3
#print axioms reconstruct_loop_frame3
#print axioms reconstruct_empty_body3
end AspisRefine.PoolHash3
end
