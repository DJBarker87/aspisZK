import Single7
import Pool7
import Joint
import nkmodel.Pool8
import nkmodel.Single8
import nkwallet.mask.B12PrivacyNK
import nkwallet.arith.Pin9ProverArith
import nkwallet.arith.ArithDecisionNK
import nkwallet.join.ArithDecisionBridgeNK
import nkwallet.join.Client7NK
import nkwallet.join.Wallet7NK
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

-- V2-PIN-9 arithmetic reduction headlines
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

-- V2-PIN-9 wallet coupling headlines (mask, arith, join)
#print axioms V2.NKWallet.Mask.PrivacyNK.ownerPrivacyWithSeedNK
#print axioms V2.NKWallet.Mask.PrivacyNK.pin8Header_privacy_nk
#print axioms V2.NKWallet.Arith.attempt_nk_open_refines_wire
#print axioms V2.NKWallet.Join.ArithDecisionBridgeNK.decision15_arithmetic_exact_nk
#print axioms V2.NKWallet.Join.Client7NK.client7_nk
#print axioms V2.NKWallet.Join.Wallet7NK.marginal_nk

-- V2-PIN-9 code-level headlines (VerifierNK, WalletCodeNK, PoolCodeNK, Single8Code)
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

-- V2-PIN-9 composed per-step completeness headlines (Complete9)
#print axioms V2.Complete9.reachable_honest_payment_accepts_and_settles_pin8
#print axioms V2.Complete9.reachable_step_completeness_pin8
#print axioms V2.Complete9.reachable_wallet_realOut_step_bound_pin8
#print axioms V2.Complete9.v2_pin8_sol_and_spl_realisable9
