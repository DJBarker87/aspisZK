import AspisTreeMembership56

/-! Round 56, part 2c. `leaf_membership56`: Merkle membership of the second leaf of a lane tree, from the emitted `append_one_to_validated_with_empty_roots`.

The tree has `next_leaf_index = 1` with frontier `frontier` (its only leaf digest is `frontier.val[0]`), the digest `leaf` is appended, and the emitted append returns `(next, append)`.
Then `next.next_leaf_index = 2` and, with `first := frontier.val[0]`, the authentication path of `leaf` in `next` is: left sibling `first` at level 0 (`c = pool_v1_tree_parent first leaf`),
then the empty root of each level 1 .. 19 as the right sibling (`Climb56 empty 1 c next.root`). Every hash is the emitted `pool_v1_tree_parent`; no hash value is evaluated.
Premises: canonical `leaf`, `frontier`, `empty` (domain facts of a validated tree). The empty-root recurrence `EmptyChain3` is not needed: the climb starts at level 1 with `empty[1]`. The proof follows
the non-full branch of `append_coherent3` (AspisPoolHashAppendCoherent3.lean:35) with the carry loop evaluated at `n = 1` (`carry_one_body3`, `carry_done_body3`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash56
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.incremental_merkle

theorem leaf_membership56 (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 frontier) (ec : CanonicalNodes12 empty)
    (next : Tree12) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨1#u64,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append))) :
    next.next_leaf_index = 2#u64 ∧
    ∃ c, aspis_statement.pool_v1.format.pool_v1_tree_parent (frontier.val[0]'(by simp)) leaf = .ok c ∧ Climb56 empty 1 c next.root := by
  have f0c : CanonicalWords11 (frontier.val[0]'(by simp)) := fc _ (List.getElem_mem _)
  obtain ⟨c1,parent0,cc1⟩ := tree_parent_success (frontier.val[0]'(by simp)) leaf f0c lc
  have hfr : frontier[(0#usize).val]! = frontier.val[0]'(by simp) := by
    simp only [Array.getElem!_Nat_eq,getElem!_pos,show (0#usize).val < frontier.val.length from by simp]
    simp
  have parent0' : aspis_statement.pool_v1.format.pool_v1_tree_parent (frontier[(0#usize).val]!) leaf = .ok c1 := by
    rw [hfr]; exact parent0
  have body0 := carry_one_body3 1#u64 empty frontier leaf c1 (0#usize) (by scalar_tac) (by simp [bitNat3]) parent0'
  have val1 : (Usize.wrapping_add (0#usize) (1#usize)).val = 1 := by
    have := carry_next_val3 (0#usize) (by scalar_tac)
    simpa using this
  have body1 := carry_done_body3 1#u64 empty (Aeneas.Std.Array.set frontier (0#usize) (empty[(0#usize).val]!)) c1
    (Usize.wrapping_add (0#usize) (1#usize)) (Or.inr (by rw [val1]; simp [bitNat3])) (by omega)
  have carry : append_one_core_v1_loop 1#u64 empty frontier leaf (0#usize) =
      .ok (Aeneas.Std.Array.set frontier (0#usize) (empty[(0#usize).val]!),c1,Usize.wrapping_add (0#usize) (1#usize)) := by
    rw [carry_loop_frame3,loop_cont3 _ _ _ body0,loop_done3 _ _ _ body1]
  generalize hl : Usize.wrapping_add (0#usize) (1#usize) = l at carry val1
  generalize hf : Aeneas.Std.Array.set frontier (0#usize) (empty[(0#usize).val]!) = f at carry
  have fcanon : CanonicalNodes12 f := by
    rw [← hf]
    exact canonical_set3 frontier 0#usize _ fc (canonical_at3 empty 0#usize ec (by simp))
  let nextIndex := U64.wrapping_add (1#u64) (1#u64)
  have nv : nextIndex.val = 2 := by
    dsimp only [nextIndex]
    rw [U64.wrapping_add_val_eq,Nat.mod_eq_of_lt]
    · simp
    · first | (simp [U64.size,U64.numBits,UScalarTy.U64_numBits_eq]; done) | scalar_tac | decide
  obtain ⟨cap,capacity,cv⟩ := spec_result capacity3
  have ncap : ¬(1#u64) = cap := by scalar_tac
  obtain ⟨history,location,_⟩ := root_location_success nextIndex
  dsimp only [nextIndex] at location
  have levelNe : l ≠ aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    scalar_tac
  have nextBound : nextIndex.val < 2^20 := by rw [nv]; norm_num
  let nextF := Aeneas.Std.Array.set f l c1
  have nextCanon : CanonicalNodes12 nextF := canonical_set3 f l c1 fcanon cc1
  obtain ⟨_,update,rfl⟩ := spec_result (Array.update_spec f l c1 (by scalar_tac))
  have nextF1 : nextF.val[1]'(by simp [nextF]) = c1 := by
    have : l = (1#usize) := by apply UScalar.eq_of_val_eq; simpa using val1
    subst this
    simp [nextF,Aeneas.Std.Array.set]
  obtain ⟨r,rc,reconstruction,climb⟩ := reconstruct_two56 empty ec c1 cc1 nextF (Array.repeat 8#usize (0#u32)) nextIndex nv l val1 nextF1
  have built : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨1#u64,oldRoot,frontier⟩ leaf empty =
      .ok (.Ok (⟨nextIndex,r,nextF⟩,⟨1#u64,nextIndex,r,history⟩)) := by
    unfold IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots append_one_core_v1
    simp only [capacity,ncap,ite_false,carry,bind_ok,uncurry_apply_pair,lift,levelNe,
      update,aspis_core.field.M31.ZERO,reconstruction,location,nextIndex,nextF]
  have same := Result.ok_injective (app.symm.trans built)
  have pair := core.result.Result.Ok.inj same
  have n1 : next = ⟨nextIndex,r,nextF⟩ := (Prod.mk.inj pair).1
  refine ⟨?_,c1,parent0,?_⟩
  · rw [n1]; apply UScalar.eq_of_val_eq; simpa using nv
  · rw [n1]; exact climb

#print axioms leaf_membership56
end AspisRefine.PoolHash56
end
