import AspisPoolHashReconstruct3

/-! The first append starts reconstruction at zero. Its root witness is
obtained from the symbolic reconstruction theorem, without evaluating it. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

 theorem zero_carry_body3 (empty : EmptyRoots12) (frontier : Frontier12) (leaf : Digest12) :
    append_one_core_v1_loop.body (0#u64) empty frontier leaf (0#usize) =
      .ok (.done (frontier,leaf,0#usize)) := by
  have bit : (U64.wrapping_shr (0#u64) (UScalar.cast .U32 (0#usize)) &&& (1#u64)) = 0#u64 := by
    bvify 64
    simp
  unfold append_one_core_v1_loop.body aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  simp only [show (0#usize) < 20#usize from by decide,ite_true,lift,bind_ok,bit,
    show ¬(0#u64) = 1#u64 from by decide,ite_false]


 theorem zero_carry3 (empty : EmptyRoots12) (frontier : Frontier12) (leaf : Digest12) :
    append_one_core_v1_loop (0#u64) empty frontier leaf (0#usize) =
      .ok (frontier,leaf,0#usize) := by
  unfold append_one_core_v1_loop
  rw [loop.eq_1]
  simp only [zero_carry_body3,bind_ok]

 theorem first_append3 (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (hf : CanonicalNodes12 frontier) (he : CanonicalNodes12 empty) (hl : CanonicalWords11 leaf) :
    ∃ root append,
      IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        ⟨0#u64,oldRoot,frontier⟩ leaf empty = .ok (.Ok (⟨1#u64,root,Aeneas.Std.Array.set frontier (0#usize) leaf⟩,append)) ∧
      CanonicalWords11 root ∧ CanonicalNodes12 (Aeneas.Std.Array.set frontier (0#usize) leaf) ∧
      IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
        ⟨1#u64,Array.repeat 8#usize (0#u32),Aeneas.Std.Array.set frontier (0#usize) leaf⟩ empty (0#usize) = .ok (.Ok root) := by
  have update := Array.update_spec frontier (0#usize) leaf (by scalar_tac)
  obtain ⟨out,hu,rfl⟩ := spec_result update
  have hc : CanonicalNodes12 (Aeneas.Std.Array.set frontier (0#usize) leaf) := by
    intro x hx
    simp only [Array.set_val_eq] at hx
    rcases List.mem_or_eq_of_mem_set hx with hm | rfl
    · exact hf x hm
    · exact hl
  obtain ⟨capacity,hcap,hcv⟩ := spec_result capacity3
  have ce : capacity = 1048576#u64 := by apply UScalar.eq_of_val_eq; simpa using hcv
  subst capacity
  obtain ⟨r,hr,root,rfl,canon⟩ := spec_result (reconstruct3
    ⟨1#u64,Array.repeat 8#usize (0#u32),Aeneas.Std.Array.set frontier (0#usize) leaf⟩ empty (0#usize)
    (by scalar_tac) (by scalar_tac) hc he)
  obtain ⟨location,loc,props⟩ := root_location_success (1#u64)
  refine ⟨root,⟨0#u64,1#u64,root,location⟩,?_,canon,hc,hr⟩
  unfold IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots append_one_core_v1
  simp only [hcap,show ¬(0#u64) = 1048576#u64 from by decide,ite_false,zero_carry3,
    bind_ok,lift,show U64.wrapping_add (0#u64) (1#u64) = 1#u64 from rfl]
  unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH aspis_core.field.M31.ZERO
  change (do
    let f ← Array.update frontier (0#usize) leaf
    let r ← IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
      ⟨1#u64,Array.repeat 8#usize (0#u32),f⟩ empty (0#usize)
    match r with
    | .Ok out => do
      let history ← aspis_statement.pool_v1.root_history.root_history_location (1#u64)
      .ok (core.result.Result.Ok ((⟨1#u64,out,f⟩ : Tree12),(⟨0#u64,1#u64,out,history⟩ : AppendOneV1)))
    | .Err err => .ok (core.result.Result.Err err)) = _
  simp only [bind_tc_eq,hu,bind_ok,hr,loc]

#print axioms zero_carry_body3
#print axioms zero_carry3
#print axioms first_append3
end AspisRefine.PoolHash3
end
