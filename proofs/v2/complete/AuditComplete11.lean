import WalletJoint
import ReserveSites
import SchedulerDeterminism

/-! Headline audit for the completeness cone (`FIX11`/`FIX12`): axioms of every headline, checked by
`audit_complete11.py` against the UNIFY10 axiom set of `fresh_driver_noPublication_bound`. -/

#print axioms V2.Complete.fresh_driver_noPublication_bound
#print axioms V2.Complete.driver_accepted_of_not_failure
#print axioms V2.Complete.seedRejected_notSampled
#print axioms V2.Complete.fill_birthday
#print axioms V2.Complete.path_collision_bound
#print axioms V2.Complete.flag_scope_sub
#print axioms V2.Complete.collision_numeric
#print axioms V2.Complete.honest_inj_of_release
#print axioms V2.Complete.composed_noAcceptedPublication_le
#print axioms V2.Complete.wallet_clauses
#print axioms V2.Complete.composed_wallet_noAcceptedPublication
#print axioms V2.Complete.composed_real_withdrawal_noAcceptedPublication
#print axioms V2.Coupling.Fifteen.Arith.reserveCallSites_of_spec
#print axioms V2.ClientProof.RealWallet10.RealWalletExecution.outputDeterministic
#print axioms V2.Complete.VPub.valid_variantV
#print axioms V2.Complete.VPub.statementValid_pubV
#print axioms V2.Complete.VPub.statementMatch_pubV
#print axioms V2.Complete.VPub.supplied_slicesV
#print axioms V2.Complete.VPub.commonCaller_pubV
#print axioms V2.Complete.composed_real_withdrawal_joint
