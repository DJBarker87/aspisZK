import Priv.P16.NonVacuity

set_option format.width 110
set_option maxRecDepth 4096
set_option pp.proofs false

-- Binding.lean
#check @V2.SimSound.publicBytes_binds_payment
#print axioms V2.SimSound.publicBytes_binds_payment
#check @V2.SimSound.publicBytes_ne_of_transfer_ne
#print axioms V2.SimSound.publicBytes_ne_of_transfer_ne
#check @V2.SimSound.publicBytes_ne_of_recipient_ne
#print axioms V2.SimSound.publicBytes_ne_of_recipient_ne
#check @V2.SimSound.publicBytes_ne_of_destination_ne
#print axioms V2.SimSound.publicBytes_ne_of_destination_ne
#check @V2.SimSound.publicBytes_ne_of_amount_ne
#print axioms V2.SimSound.publicBytes_ne_of_amount_ne
#check @V2.SimSound.publicBytes_ne_of_fee_ne
#print axioms V2.SimSound.publicBytes_ne_of_fee_ne
#check @V2.SimSound.publicBytes_ne_of_nullifier_ne
#print axioms V2.SimSound.publicBytes_ne_of_nullifier_ne
#check @V2.SimSound.publicBytes_ne_of_payout_ne
#print axioms V2.SimSound.publicBytes_ne_of_payout_ne
#check @V2.SimSound.publicBytes_ne_of_delivery_ne
#print axioms V2.SimSound.publicBytes_ne_of_delivery_ne
#check @V2.SimSound.publicBytes_ne_of_asset_ne
#print axioms V2.SimSound.publicBytes_ne_of_asset_ne
#check @V2.SimSound.normStmt_eq_of_publicBytes_eq
#print axioms V2.SimSound.normStmt_eq_of_publicBytes_eq
#check @V2.SimSound.completeAir_normStmt
#print axioms V2.SimSound.completeAir_normStmt
#check @V2.SimSound.relation_normStmt
#print axioms V2.SimSound.relation_normStmt
#check @V2.SimSound.absorb_ne_leaf_and_branch
#print axioms V2.SimSound.absorb_ne_leaf_and_branch
#check @V2.SimSound.fresh_initialKey_ne_publicLog
#print axioms V2.SimSound.fresh_initialKey_ne_publicLog

-- AdaptiveSound.lean
#check @V2.SimSound.adaptiveWireFailure
#print axioms V2.SimSound.adaptiveWireFailure
#check @V2.SimSound.adaptiveByteOracle
#print axioms V2.SimSound.adaptiveByteOracle

-- SimCore.lean
#check @V2.SimSound.simulate_eq_bind_simCore
#print axioms V2.SimSound.simulate_eq_bind_simCore
#check @V2.SimSound.disclosedVerts_length_le
#print axioms V2.SimSound.disclosedVerts_length_le
#check @V2.SimSound.txParentsOf_length_le
#print axioms V2.SimSound.txParentsOf_length_le
#check @V2.SimSound.chance_not_FreshMerkleKeys_le
#print axioms V2.SimSound.chance_not_FreshMerkleKeys_le
#check @V2.SimSound.chance_txParents_hit_le
#print axioms V2.SimSound.chance_txParents_hit_le

-- SimOracle.lean
#check @V2.SimSound.Close_interact_coupled
#print axioms V2.SimSound.Close_interact_coupled
#check @V2.SimSound.prob_txDigestHit_le
#print axioms V2.SimSound.prob_txDigestHit_le

-- SimTape.lean
#check @V2.SimSound.coupledInteract_eq_simTape_exec
#print axioms V2.SimSound.coupledInteract_eq_simTape_exec
#check @V2.SimSound.execSim_tr_pure_eq_byteRun
#print axioms V2.SimSound.execSim_tr_pure_eq_byteRun
#check @V2.SimSound.execSim_invariants
#print axioms V2.SimSound.execSim_invariants
#check @V2.SimSound.prob_pureCollision_le
#print axioms V2.SimSound.prob_pureCollision_le

-- SimSound.lean
#check @V2.SimSound.simSoundBound
#print axioms V2.SimSound.simSoundBound
#check @V2.SimSound.acceptsOnTrace_transfer
#print axioms V2.SimSound.acceptsOnTrace_transfer
#check @V2.SimSound.simSoundExtractable
#print axioms V2.SimSound.simSoundExtractable
#check @V2.SimSound.simSoundUnforgeable
#print axioms V2.SimSound.simSoundUnforgeable
#check @V2.SimSound.redirect_resistance_of_fresh
#print axioms V2.SimSound.redirect_resistance_of_fresh
#check @V2.SimSound.redirect_recipient
#print axioms V2.SimSound.redirect_recipient
#check @V2.SimSound.redirect_destination
#print axioms V2.SimSound.redirect_destination
#check @V2.SimSound.redirect_delivery
#print axioms V2.SimSound.redirect_delivery
#check @V2.SimSound.redirect_amount
#print axioms V2.SimSound.redirect_amount
#check @V2.SimSound.redirect_fee
#print axioms V2.SimSound.redirect_fee
#check @V2.SimSound.redirect_nullifier
#print axioms V2.SimSound.redirect_nullifier
#check @V2.SimSound.redirect_payout
#print axioms V2.SimSound.redirect_payout
#check @V2.SimSound.redirect_asset
#print axioms V2.SimSound.redirect_asset
#check @V2.SimSound.redirect_transfer
#print axioms V2.SimSound.redirect_transfer

-- Numerics.lean
#check @V2.SimSound.simSoundBound_mono
#print axioms V2.SimSound.simSoundBound_mono
#check @V2.SimSound.owner_coupling_programming_lt
#print axioms V2.SimSound.owner_coupling_programming_lt
#check @V2.SimSound.owner_sim_overhead_lt
#print axioms V2.SimSound.owner_sim_overhead_lt
#check @V2.SimSound.owner_collision_J_lt
#print axioms V2.SimSound.owner_collision_J_lt
#check @V2.SimSound.owner_per_query_lt
#print axioms V2.SimSound.owner_per_query_lt
#check @V2.SimSound.owner_simSoundBound_lt
#print axioms V2.SimSound.owner_simSoundBound_lt
#check @V2.SimSound.owner_simSoundBound_raw_bits
#print axioms V2.SimSound.owner_simSoundBound_raw_bits
#check @V2.SimSound.owner_simSoundBound_work_normalised
#print axioms V2.SimSound.owner_simSoundBound_work_normalised
#check @V2.SimSound.p0_simSoundBound_lt
#print axioms V2.SimSound.p0_simSoundBound_lt
#check @V2.SimSound.simSoundExtractable_owner
#print axioms V2.SimSound.simSoundExtractable_owner
#check @V2.SimSound.simSoundUnforgeable_owner
#print axioms V2.SimSound.simSoundUnforgeable_owner

-- NonVacuity.lean
#check @V2.SimSound.NonVacuity.p16Layout_paths
#print axioms V2.SimSound.NonVacuity.p16Layout_paths
#check @V2.SimSound.NonVacuity.wRedirect_publicBytes_ne
#print axioms V2.SimSound.NonVacuity.wRedirect_publicBytes_ne
#check @V2.SimSound.NonVacuity.nonvacuous_simSoundExtractable_one
#print axioms V2.SimSound.NonVacuity.nonvacuous_simSoundExtractable_one
#check @V2.SimSound.NonVacuity.nonvacuous_simSoundExtractable_owner
#print axioms V2.SimSound.NonVacuity.nonvacuous_simSoundExtractable_owner
#check @V2.SimSound.NonVacuity.nonvacuous_simSoundUnforgeable_owner
#print axioms V2.SimSound.NonVacuity.nonvacuous_simSoundUnforgeable_owner
#check @V2.SimSound.NonVacuity.nonvacuous_redirect_destination
#print axioms V2.SimSound.NonVacuity.nonvacuous_redirect_destination
#check @V2.SimSound.NonVacuity.nonvacuous_redirect_delivery
#print axioms V2.SimSound.NonVacuity.nonvacuous_redirect_delivery
#check @V2.SimSound.NonVacuity.nonvacuous_redirect_amount
#print axioms V2.SimSound.NonVacuity.nonvacuous_redirect_amount
#check @V2.SimSound.NonVacuity.nonvacuous_redirect_fee
#print axioms V2.SimSound.NonVacuity.nonvacuous_redirect_fee
#check @V2.SimSound.NonVacuity.nonvacuous_redirect_nullifier
#print axioms V2.SimSound.NonVacuity.nonvacuous_redirect_nullifier
#check @V2.SimSound.NonVacuity.nonvacuous_redirect_payout
#print axioms V2.SimSound.NonVacuity.nonvacuous_redirect_payout
#check @V2.SimSound.NonVacuity.nonvacuous_p16_summary
#print axioms V2.SimSound.NonVacuity.nonvacuous_p16_summary
