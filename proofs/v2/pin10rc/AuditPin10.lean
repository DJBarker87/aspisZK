import Single7
import Pool7
import Joint
import poolswap.CratePool
import poolswap.PoolPermute
import poolswap.PoseidonEquivPool
import funds11.Poseidon24Ref
import f10.Dispatch
import funds5.Outer
import f10.Calls
import f10.Processor
import f10.Sequence
import f10.Joint
import funds11.RuntimeLinks
import pin10pool.As2lFrame
import nkmodel.Pool8
import nkmodel.Single8
import nkwallet.mask.B12PrivacyNK
import nkwallet.arith.Pin9ProverArith
import nkwallet.arith.ArithDecisionNK
import nkwallet.join.ArithDecisionBridgeNK
import nkwallet.join.Client7NK
import nkwallet.join.Wallet7NK
import nkrefine.CrateVerifierEq
import nkrefine.CrateFieldBridge
import nkrefine.Pin9VerifierArith
import nkrefine.KeyTreeCodeNK
import nkrefine.VerifierNK
import nkrefine.ProverNK
import nkrefine.WalletCodeNK
import nkrefine.PoolCodeNK
import nkrefine.Single8Code
import complete9.Complete9

-- V2-PIN-7 closeout7 and joint-witness headlines
#print axioms V2.Closeout7.single
#print axioms V2.Closeout7.native_pool7
#print axioms V2.Closeout7.spl_pool7
#print axioms V2.Closeout7.pool7
#print axioms V2.Closeout7.native_pool7_general
#print axioms V2.Closeout7.spl_pool7_general
#print axioms V2.JointWitness.joint_native
#print axioms V2.JointWitness.joint_spl

-- V2-PIN-10 Pool Poseidon2 full-swap headlines
#print axioms AspisV2Pool.solmath_fields.Correct.permute_correct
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

-- V2-PIN-10 Poolcap dispatch, deposit, custody, and AS2L account/CPI frame headlines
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

-- V2-PIN-10 verifier and prover arithmetic reduction headlines
#print axioms V2.NKRefine.Pin9VerifierArith.eq_pin9_red_u64
#print axioms V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt
#print axioms V2.NKWallet.Arith.Pin9ProverArith.eq_pin9_red_u64
#print axioms V2.NKWallet.Arith.Pin9ProverArith.red1_eq_of_lt

-- Split-key model headlines
#print axioms V2Model.NK.Pool8.pool8
#print axioms V2Model.NK.Pool8.native_pool8_general
#print axioms V2Model.NK.Pool8.spl_pool8_general
#print axioms V2Model.NK.Pool8.single8
#print axioms V2Model.NK.Pool8.native_pool8
#print axioms V2Model.NK.Pool8.spl_pool8

-- Wallet coupling headlines (mask, arith, join)
#print axioms V2.NKWallet.Mask.PrivacyNK.ownerPrivacyWithSeedNK
#print axioms V2.NKWallet.Mask.PrivacyNK.pin8Header_privacy_nk
#print axioms V2.NKWallet.Arith.attempt_nk_open_refines_wire
#print axioms V2.NKWallet.Join.ArithDecisionBridgeNK.decision15_arithmetic_exact_nk
#print axioms V2.NKWallet.Join.Client7NK.client7_nk
#print axioms V2.NKWallet.Join.Wallet7NK.marginal_nk

-- Code-level headlines (VerifierNK, WalletCodeNK, PoolCodeNK, Single8Code)
#print axioms V2.NKRefine.Verifier.verifier_pin8_accepts_implies_acceptsNK
#print axioms V2.NKRefine.Verifier.verifier_pin8_extracts_nk
#print axioms V2.NKRefine.WalletCode.WalletCodeNK.budget
#print axioms V2.NKRefine.WalletCode.WalletCodeNK.marginal_privacy
#print axioms V2.NKRefine.WalletCode.WalletCodeNK.wallet_privacy
#print axioms V2.NKRefine.WalletCode.WalletCodeNK.browser_privacy
#print axioms V2.NKRefine.WalletCode.WalletCodeNK.browser_drive_privacy
#print axioms V2.NKRefine.WalletCode.WalletCodeNK.prover_verifier_parity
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

-- Composed per-step completeness headlines (Complete9)
#print axioms V2.Complete9.reachable_honest_payment_accepts_and_settles_pin8
#print axioms V2.Complete9.reachable_step_completeness_pin8
#print axioms V2.Complete9.reachable_wallet_realOut_step_bound_pin8
#print axioms V2.Complete9.v2_pin8_sol_and_spl_realisable9
