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

theorem permEq : permute24 = permute24_pool := by
  funext s
  obtain ⟨y1, hy1, hc1, he1⟩ := Perm.permute24_client_spec s
  obtain ⟨y2, hy2, hc2, he2⟩ := Perm.permute24_pool_spec s
  rw [hy1, hy2]
  exact congrArg Result.ok (Perm.stateCanonical_eq_of_state24OfArray_eq hc1 hc2 (he1.trans he2.symm))

theorem permutation (s : State) :
    ∃ y : State, permute24 s = .ok y ∧ Perm.StateCanonical y ∧
      Perm.state24OfArray y = Perm.permute24 (Perm.state24OfArray s) :=
  Perm.permute24_client_spec s

theorem node (a b : Words) :
    ∃ y : Words, merkle_node_compress_24 a b = .ok y ∧ Perm.DigestCanonical y ∧
      Perm.digest24OfArray y = Perm.nodeCompress (Perm.digest24OfArray a) (Perm.digest24OfArray b) :=
  Perm.merkle_node_compress_24_client_spec a b

theorem pair (a b : Words) (occ : Bool) :
    pair_leaf_compress_24 a b occ =
      AspisV2Pool.pair_forest_w24.pair_leaf_compress_24_pool a b occ := by
  obtain ⟨y1, hy1, hc1, he1⟩ := Perm.pair_leaf_compress_24_client_spec a b occ
  obtain ⟨y2, hy2, hc2, he2⟩ := V2.Funds11.Poseidon24Ref.pair_leaf_compress_24_pool_spec a b occ
  rw [hy1, hy2]
  exact congrArg Result.ok (Perm.digestCanonical_eq_of_digest24OfArray_eq hc1 hc2 (he1.trans he2.symm))

#print axioms permutation
#print axioms node
#print axioms pair
end V2.ClientProof
