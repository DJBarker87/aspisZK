import OneSpendFinalEpsS5
import OneSpendBoundEpsS5
import QPCCorollary
import PublicationProjectionS5

-- Keep external names unambiguous in the recorded trust boundary.
set_option pp.fullNames true
set_option pp.maxSteps 2000000

-- Fully qualified, with no open directive. These are model/conditional statements.
#check @PTOP.AspisPrivacyCertificate62.privacy_native_wallet69_charged
#print axioms PTOP.AspisPrivacyCertificate62.privacy_native_wallet69_charged
#check @PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps
#print axioms PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps
#check @PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100
#print axioms PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100
#check @PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_quick
#print axioms PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_quick
#check @PTOP.GuardModel.source_issued_guards_imply_specPassT
#print axioms PTOP.GuardModel.source_issued_guards_imply_specPassT
#check @PTOP.QPC.model_call_eq
#print axioms PTOP.QPC.model_call_eq
#check @PTOP.QPC.output_law_eq
#print axioms PTOP.QPC.output_law_eq
#check @PTOP.PublicationProjectionS5.publication_v2_is_projection
#print axioms PTOP.PublicationProjectionS5.publication_v2_is_projection
#check @PTOP.PublicationProjectionS5.push_comp
#print axioms PTOP.PublicationProjectionS5.push_comp
#check @PTOP.PublicationProjectionS5.near_projection
#print axioms PTOP.PublicationProjectionS5.near_projection

#check @PTOP.AspisPrivacyCertificate56aP.binding_nonce_read56
#print axioms PTOP.AspisPrivacyCertificate56aP.binding_nonce_read56
#check @PTOP.PublicationProjectionS5.G0_projection
#print axioms PTOP.PublicationProjectionS5.G0_projection
#check @PTOP.PublicationProjectionS5.G4_pullObserver
#print axioms PTOP.PublicationProjectionS5.G4_pullObserver

#check @PTOP.PublicationProjectionS5.projectObs62
#print axioms PTOP.PublicationProjectionS5.projectObs62
#check @PTOP.PublicationProjectionS5.project_encodeObs62
#print axioms PTOP.PublicationProjectionS5.project_encodeObs62
