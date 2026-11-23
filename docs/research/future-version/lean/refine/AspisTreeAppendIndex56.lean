import AspisTreeMembershipTop56

/-! Round 56, part 2d. The index of the appended tree: `next.next_leaf_index = n + 1` for every successful emitted append at a non-full tree with canonical leaf, frontier and empty roots
(the carry loop result comes from `carry_from_zero3`; both branches of the emitted append are unfolded as in `append_coherent3`, AspisPoolHashAppendCoherent3.lean:35, which concludes the same fact
but under the shape and empty-chain premises that the deposit witness does not export). It lets the old index `n = 1` be recovered from `next.next_leaf_index = 2`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash56
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.incremental_merkle

theorem append_index56 (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (bound : n.val < 2^20) (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 frontier) (ec : CanonicalNodes12 empty)
    (next : Tree12) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨n,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append))) :
    next.next_leaf_index = U64.wrapping_add n (1#u64) := by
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
  · have levelEq : l = aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
      unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
      apply UScalar.eq_of_val_eq
      simpa only [UScalar.ofNatCore_val_eq] using full
    have built : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨n,oldRoot,frontier⟩ leaf empty =
        .ok (.Ok (⟨nextIndex,c,f⟩,⟨n,nextIndex,c,history⟩)) := by
      unfold IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots append_one_core_v1
      simp only [capacity,ncap,ite_false,carry,bind_ok,uncurry_apply_pair,lift,levelEq,ite_true,location,nextIndex]
    have same := Result.ok_injective (app.symm.trans built)
    have pair := core.result.Result.Ok.inj same
    rw [(Prod.mk.inj pair).1]
  · have small : l.val < 20 := by have := inv.2.2.1; omega
    have zero := stop.resolve_left full
    have nextBound : nextIndex.val < 2^20 := by
      rw [nv]
      exact nonfull_after_stop3 n l bound small inv.2.2.2.1 zero
    let nextF := Aeneas.Std.Array.set f l c
    have nextCanon : CanonicalNodes12 nextF := canonical_set3 f l c inv.1 inv.2.1
    obtain ⟨_,update,rfl⟩ := spec_result (Array.update_spec f l c (by scalar_tac))
    obtain ⟨_,reconstruction,root,rfl,rootCanon⟩ := spec_result (reconstruct3
      ⟨nextIndex,Array.repeat 8#usize (0#u32),nextF⟩ empty l nextBound inv.2.2.1 nextCanon ec)
    have levelNe : l ≠ aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
      unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
      scalar_tac
    have built : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨n,oldRoot,frontier⟩ leaf empty =
        .ok (.Ok (⟨nextIndex,root,nextF⟩,⟨n,nextIndex,root,history⟩)) := by
      unfold IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots append_one_core_v1
      simp only [capacity,ncap,ite_false,carry,bind_ok,uncurry_apply_pair,lift,levelNe,
        update,aspis_core.field.M31.ZERO,reconstruction,location,nextIndex,nextF]
    have same := Result.ok_injective (app.symm.trans built)
    have pair := core.result.Result.Ok.inj same
    rw [(Prod.mk.inj pair).1]

theorem valid_le56 (n : U64) (root : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (valid : IncrementalMerkleTreeV1.validate_with_empty_roots ⟨n,root,frontier⟩ empty = .ok (.Ok ())) :
    n.val ≤ 2^20 := by
  obtain ⟨cap,capacity,cv⟩ := spec_result capacity3
  by_contra h
  have gt : n > cap := by scalar_tac
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots at valid
  simp only [capacity,bind_ok,gt,ite_true] at valid
  simp at valid

theorem append_ne_cap56 (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (next : Tree12) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨n,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append))) :
    n.val ≠ 2^20 := by
  obtain ⟨cap,capacity,cv⟩ := spec_result capacity3
  intro h
  have eq : n = cap := by apply UScalar.eq_of_val_eq; scalar_tac
  unfold IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots append_one_core_v1 at app
  simp only [capacity,eq,ite_true,bind_ok] at app
  simp at app

/-- The old index is 1: `next.next_leaf_index = 2` and a validated non-full tree. -/
theorem old_index_one56 (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 frontier) (ec : CanonicalNodes12 empty)
    (valid : IncrementalMerkleTreeV1.validate_with_empty_roots ⟨n,oldRoot,frontier⟩ empty = .ok (.Ok ()))
    (next : Tree12) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨n,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)))
    (two : next.next_leaf_index = 2#u64) : n = 1#u64 := by
  have le := valid_le56 n oldRoot frontier empty valid
  have ne := append_ne_cap56 n oldRoot leaf frontier empty next append app
  have idx := append_index56 n oldRoot leaf frontier empty (by omega) lc fc ec next append app
  rw [two] at idx
  have v := congrArg UScalar.val idx
  rw [U64.wrapping_add_val_eq] at v
  simp only [UScalar.ofNatCore_val_eq,UScalarTy.U64_numBits_eq] at v
  have small : n.val + 1 < UScalar.size UScalarTy.U64 := by
    have : n.val ≤ 2^20 := le
    simp only [UScalar.size,UScalarTy.U64_numBits_eq]
    norm_num at this ⊢
    omega
  rw [Nat.mod_eq_of_lt small] at v
  apply UScalar.eq_of_val_eq
  simp only [UScalar.ofNatCore_val_eq]
  omega

/-- The authentication path of the appended leaf, from the facts the deposit witness exposes (`LoadFacts54`): a validated tree `T`, canonical leaf digest, frontier and empty roots, a successful
emitted append, and the appended tree's index 2. Left sibling `T.frontier.val[0]`, right siblings the empty roots of levels 1 .. 19. -/
theorem membership_of_append56 (T : Tree12) (leaf : Digest12) (empty : EmptyRoots12)
    (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 T.frontier) (ec : CanonicalNodes12 empty)
    (valid : IncrementalMerkleTreeV1.validate_with_empty_roots T empty = .ok (.Ok ()))
    (next : Tree12) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots T leaf empty = .ok (.Ok (next,append)))
    (two : next.next_leaf_index = 2#u64) :
    T.next_leaf_index = 1#u64 ∧
    ∃ c, aspis_statement.pool_v1.format.pool_v1_tree_parent (T.frontier.val[0]'(by simp)) leaf = .ok c ∧ Climb56 empty 1 c next.root := by
  obtain ⟨n0,r0,f0⟩ := T
  have one := old_index_one56 n0 r0 leaf f0 empty lc fc ec valid next append app two
  subst one
  exact ⟨rfl,(leaf_membership56 r0 leaf f0 empty lc fc ec next append app).2⟩

#print axioms append_index56
#print axioms valid_le56
#print axioms append_ne_cap56
#print axioms old_index_one56
#print axioms membership_of_append56
end AspisRefine.PoolHash56
end
