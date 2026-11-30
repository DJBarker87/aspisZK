import SatCloseFinal

/-! Statement and axiom audit of the close pass, with full names and no `open`. -/

#check @PTOP.Satisfier.Close.all_masks_of_bank
#check @PTOP.Satisfier.Close.payment_boundary
#check @PTOP.Satisfier.Close.material_cube_clear_of_bank
#check @PTOP.Satisfier.Close.valid_of_bank
#check @PTOP.Satisfier.Close.bank_cells
#check @PTOP.Satisfier.Close.cell_tree
#check @PTOP.Satisfier.Close.poseidon_fact
#check @PTOP.Satisfier.Close.digest_fact
#check @PTOP.Satisfier.Close.nz_fact
#check @PTOP.Satisfier.Payment.payment_bank
#check @PTOP.Satisfier.Payment.privacy_one_spend_inhabited
#check @PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps

#print axioms PTOP.Satisfier.Close.all_masks_of_bank
#print axioms PTOP.Satisfier.Close.payment_boundary
#print axioms PTOP.Satisfier.Close.material_cube_clear_of_bank
#print axioms PTOP.Satisfier.Close.valid_of_bank
#print axioms PTOP.Satisfier.Close.bank_cells
#print axioms PTOP.Satisfier.Close.cell_tree
#print axioms PTOP.Satisfier.Close.poseidon_fact
#print axioms PTOP.Satisfier.Close.digest_fact
#print axioms PTOP.Satisfier.Close.nz_fact
#print axioms PTOP.Satisfier.Payment.payment_bank
#print axioms PTOP.Satisfier.Payment.privacy_one_spend_inhabited
