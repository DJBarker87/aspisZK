import AspisWithdrawLoad19
import AspisPoolHashAppendCoherent3

/-! Round 52, part 1e. Satisfiability of the lane-tree premises of `load_relative52` and its dependents: the lane tree after one
append to the first-append tree of `initial_tree19` has next leaf index 2, canonical root and frontier, the frontier shape for index 2,
and passes the emitted `validate_with_empty_roots`, for the emitted pair empty-root table. This is the tree the deposit's
`prepare_deposit_append_v1` writes (`deposit_next_counter46`, AspisSharedLaneConflict46.lean:63), obtained from the same
POOL-HASH theorem `append_coherent3`. No digest and no tree is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix52
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix19
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.incremental_merkle
attribute [local instance] Classical.propDecidable

theorem two_leaf_tree52 (leaf : Digest12) (hl : CanonicalWords11 leaf) :
    ∃ (empty : EmptyRoots12) (old next : Tree12),
      empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧ old.next_leaf_index = 1#u64 ∧ CanonicalWords11 old.root ∧
      next.next_leaf_index = 2#u64 ∧ CanonicalWords11 next.root ∧ CanonicalNodes12 next.frontier ∧
      FrontierShape12 next.next_leaf_index next.frontier empty ∧
      IncrementalMerkleTreeV1.validate_with_empty_roots next empty = .ok (.Ok ()) := by
  obtain ⟨empty,old,emptyOk,indexOne,canonical,nodes,shape,_⟩ := initial_tree19
  obtain ⟨table,success,emptyCanonical,chain⟩ := fixed_pair_empty_chain3
  have same : table = empty := Result.ok_injective (success.symm.trans emptyOk)
  subst same
  obtain ⟨next,append,_,index,_,_,_,rootCanonical,nodesCanonical,nextShape,valid⟩ :=
    append_coherent3 old.next_leaf_index old.root leaf old.frontier table (by rw [indexOne]; decide) hl nodes
      emptyCanonical shape chain
  have nextIndex : next.next_leaf_index = 2#u64 := by
    apply UScalar.eq_of_val_eq
    rw [index,indexOne]; rfl
  exact ⟨table,old,next,emptyOk,indexOne,canonical,nextIndex,rootCanonical,nodesCanonical,nextShape,valid⟩

#print axioms two_leaf_tree52
end AspisRefine.BorrowFix52
end
