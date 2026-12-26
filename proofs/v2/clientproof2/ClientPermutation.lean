import RoundProof
import Forest
namespace V2.ClientProof
open Aeneas Aeneas.Std AspisV2Client aspis_statement.poseidon24
open V2.Funds.BoundedCollision
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
abbrev State := Array U32 24#usize

open AspisV2Pool.pair_forest_w24

private theorem mix (s : State) (col : Usize) :
    external_linear_24_loop1.body s col = external_linear_24_pool_loop1.body s col := by
  have zero : Usize.wrapping_add 0#usize col = col := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,Nat.zero_add,Nat.mod_eq_of_lt (UScalar.hSize col)]
  by_cases h : col < 4#usize
  · have lt : col.val < s.val.length := by rw [s.property]; exact lt_trans h (by decide : (4#usize).val < (24#usize).val)
    have read : Array.index_usize s col = .ok s.val[col.val] :=
      Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem lt)
    simp only [external_linear_24_loop1.body,external_linear_24_pool_loop1.body,h,ite_true,
      lift,bind_ok,zero,read]
    with_unfolding_all rfl
  simp only [external_linear_24_loop1.body,external_linear_24_pool_loop1.body,h,ite_false]

theorem linear : external_linear_24 = external_linear_24_pool := by
  funext s
  simp only [external_linear_24,external_linear_24_pool,external_linear_24_loop1,
    external_linear_24_pool_loop1,mix]
  with_unfolding_all rfl

theorem full : full_round_24 = full_round_24_pool := by
  funext s r
  simp only [full_round_24,full_round_24_pool,linear]
  with_unfolding_all rfl

theorem permEq : permute24 = permute24_pool := by
  funext s
  simp only [permute24,permute24_pool,linear,permute24_loop0,permute24_pool_loop0,
    permute24_loop2,permute24_pool_loop2,permute24_loop0.body,permute24_pool_loop0.body,
    permute24_loop2.body,permute24_pool_loop2.body,full]
  with_unfolding_all rfl

theorem permutation (s : State) :
    ∃ y : State, permute24 s = .ok y ∧ Perm.StateCanonical y ∧
      Perm.state24OfArray y = Perm.permute24 (Perm.state24OfArray s) := by
  have h : permute24 s = AspisV2Pool.pair_forest_w24.permute24_pool s := by
    rw [permEq]
  rw [h]
  exact Perm.permute24_pool_spec s

theorem node (a b : Words) :
    ∃ y : Words, merkle_node_compress_24 a b = .ok y ∧ Perm.DigestCanonical y ∧
      Perm.digest24OfArray y = Perm.nodeCompress (Perm.digest24OfArray a) (Perm.digest24OfArray b) := by
  have h : merkle_node_compress_24 a b =
      AspisV2Pool.pair_forest_w24.merkle_node_compress_24_pool a b := by
    simp only [merkle_node_compress_24,merkle_node_compress_24_pool,permEq,digest_from_state_24]
    with_unfolding_all rfl
  rw [h]
  exact Perm.merkle_node_compress_24_pool_spec a b

theorem pair (a b : Words) (occ : Bool) :
    pair_leaf_compress_24 a b occ =
      AspisV2Pool.pair_forest_w24.pair_leaf_compress_24_pool a b occ := by
  simp only [pair_leaf_compress_24,pair_leaf_compress_24_pool,permEq,digest_from_state_24]
  with_unfolding_all rfl

#print axioms permutation
#print axioms node
#print axioms pair
end V2.ClientProof
