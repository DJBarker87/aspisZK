import AspisV2Pool.Types
import AspisV2Pool.Funs
import SolmathFields.Types
import SolmathFields.Funs
import Poseidon
import poolswap.CratePool
import poolswap.PoolPermute
import poolswap.PoseidonEquiv
import poolswap.PoseidonEquivPool
import funds11.EmptyRoots24
import funds11.Poseidon24Ref
import nkrefine.PoolCodeNK
import nkrefine.Single8Code

-- Crate and Pool Poseidon2 full-swap headlines (standard Lean axioms only)
#print axioms SolmathFields.Correct.permute_correct
#print axioms AspisV2Pool.solmath_fields.Correct.permute_correct
#print axioms V2.PoolSwap.PoseidonEquiv.solmath_permutation_eq_permute24
#print axioms V2.PoolSwap.PoseidonEquivPool.solmath_permutation_eq_permute24
#print axioms V2.PoolSwap.PoolPermute.permute24_pool_crate
#print axioms V2.Funds11.Poseidon24Ref.permute24_pool_spec
#print axioms V2.Funds11.Poseidon24Ref.merkle_node_compress_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.pair_leaf_compress_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.derive_deposit_salt_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.note_commitment_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.pair_forest_global_root_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.append_one_24_pool_preserves_invariant
#print axioms V2.Funds11.Poseidon24Ref.verifier_afterstate_preserves_invariant

-- V2-PIN-9 + full-swap Pool code headlines (must match exact 86-name baseline)
#print axioms V2.NKRefine.PoolCode.cross_crate_binding_24_pin8_pool_eq
#print axioms V2.NKRefine.PoolCode.starkFailure_code_le
#print axioms V2.NKRefine.PoolCode.physicalCustody_code
#print axioms V2.NKRefine.PoolCode.PoolCodeRuntimeNK.toPoolRuntimeNK
#print axioms V2.NKRefine.Closeout8.pool8_code
#print axioms V2.NKRefine.Closeout8.native_pool8_general_code
#print axioms V2.NKRefine.Closeout8.spl_pool8_general_code
#print axioms V2.NKRefine.Closeout8.single8_code
#print axioms V2.NKRefine.Closeout8.native_pool8_code
#print axioms V2.NKRefine.Closeout8.spl_pool8_code
