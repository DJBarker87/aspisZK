import AspisWithdrawEncodingCorrection22

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs
open aspis_statement.pool_v1.incremental_merkle

/-- Equality checks of inactive nodes follow directly from the stated shape. -/
theorem shaped_comparison4 (n : U64) (f : Frontier12) (empty : EmptyRoots12)
    (shape : FrontierShape12 n f empty) (i : Usize) (bound : i.val < 20)
    (zero : (U64.wrapping_shr n (UScalar.cast .U32 i) &&& (1#u64)) = 0#u64) :
    f.val[i.val]'(by simp; omega) = empty.val[i.val]'(by simp; omega) := by
  have bit := tree_bit3 n i bound
  have z : (n.val / 2^i.val)%2 = 0 := by rw [←bit,zero]; rfl
  have same := shape ⟨i.val,bound⟩ z
  simpa only [List.getElem?_eq_getElem (by simp; omega : i.val < f.val.length),
    List.getElem?_eq_getElem (by simp; omega : i.val < empty.val.length),Option.some.injEq] using same

/-- The authenticated encoder has exactly the previously proved shape scan. -/
theorem authenticated_shape_body4 (n : U64) (f : Frontier12) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (b : Bool) (i : Usize) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop0.body n f b i =
      IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body n f empty b i := by
  unfold pair_forest.encode_lane_from_authenticated_result_v1_loop0.body
    IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  simp only [emptyOk,bind_ok]

theorem authenticated_shape4 (n : U64) (f : Frontier12) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 n f empty) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop0 n f true 0#usize = .ok true := by
  have equal : pair_forest.encode_lane_from_authenticated_result_v1_loop0 n f true 0#usize =
      IncrementalMerkleTreeV1.validate_with_empty_roots_loop n f empty true 0#usize := by
    unfold pair_forest.encode_lane_from_authenticated_result_v1_loop0
      IncrementalMerkleTreeV1.validate_with_empty_roots_loop
    apply congrArg (fun body => loop body (true,0#usize))
    funext s
    exact authenticated_shape_body4 n f empty emptyOk s.1 s.2
  exact equal.trans (validate_shape3 n f empty shape)

#print axioms shaped_comparison4
#print axioms authenticated_shape_body4
#print axioms authenticated_shape4
end AspisRefine.PoolHash4
end
