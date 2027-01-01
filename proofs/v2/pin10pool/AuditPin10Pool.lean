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
import f10.Dispatch
import funds5.Outer
import f10.Calls
import f10.Processor
import f10.Sequence
import f10.Joint
import funds11.RuntimeLinks
import pin10pool.As2lFrame
import nkrefine.PoolCodeNK
import nkrefine.Single8Code

-- 1. Crate and Pool Poseidon2 full-swap headlines (standard Lean axioms only)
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

-- 2. Ported dispatcher, deposit, custody, and AS2L account/CPI frame headlines
#print axioms V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact
#print axioms V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch
#print axioms V2.Funds5.deposit_calls
#print axioms V2.Funds5P.deposit_calls_exact
#print axioms V2.Funds5P.setLimits_calls_exact
#print axioms V2.Funds10.setLimits_effect
#print axioms V2.Funds10.processAtW24_sound
#print axioms V2.Funds10.funds_pin5_w24
#print axioms V2.Funds10.payout_requires_proof_w24
#print axioms V2.Funds10.funds_pin5_w24_joint
#print axioms V2.Funds11.physical_custody_w24
#print axioms V2.Funds11.native_sol_physical_custody_w24
#print axioms V2.Funds11.legacy_spl_physical_custody_w24
#print axioms V2.Pin10Pool.As2lFrame.create_or_allocate_pda_copy_cpis
#print axioms V2.Pin10Pool.As2lFrame.as2l_payer_never_vault_and_cpis
#print axioms V2.Pin10Pool.As2lFrame.as2l_limits_disjoint_from_protected_accounts
#print axioms V2.Pin10Pool.As2lFrame.as2l_preserves_protected_accounts

-- 3. V2-PIN-10-POOL code headlines (must match exact 86-name baseline)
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
