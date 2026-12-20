import Priv.P14.Owner
import Priv.P15.FreeDisjoint
import Priv.P15.NonVacuity
import Priv.P16.Audit
import Priv.V2GeomLink

/-!
# Top-level axiom and type audit for the Lean 4.36.0-rc2 privacy and simulation-soundness port

Checks the exact types and axiom dependencies of `campaignPrivacy`, `ownerPrivacy130`,
`ownerPrivacy`, `ownerPrivacyMaxN`, the `P15` non-vacuity witnesses, every `P16` headline
simulation-soundness and redirect-resistance theorem, and the `V2GeomLink` instantiations on
`v2Geometry` and `v2Codes`.
-/

set_option format.width 110
set_option maxRecDepth 4096
set_option pp.proofs false

-- P14 headline privacy theorems
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignPrivacy
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignPrivacy
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy130
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy130
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacyMaxN
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacyMaxN
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_enclosure
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_enclosure

-- P15 free-disjointness and non-vacuity witnesses
#check @V2.ZK.P15.freeMap_eq_zero_of_constrained
#print axioms V2.ZK.P15.freeMap_eq_zero_of_constrained
#check @V2.ZK.P15.validPayment_of_valid
#print axioms V2.ZK.P15.validPayment_of_valid
#check @V2.ZK.P15.wData_validPublic
#print axioms V2.ZK.P15.wData_validPublic
#check @V2.ZK.P15.wTraceLog_valid
#print axioms V2.ZK.P15.wTraceLog_valid
#check @V2.ZK.P15.wTraceCoeff_normal
#print axioms V2.ZK.P15.wTraceCoeff_normal
#check @V2.ZK.P15.wRealWitnesses
#print axioms V2.ZK.P15.wRealWitnesses
#check @V2.ZK.P15.nonvacuous_campaignPrivacy_one
#print axioms V2.ZK.P15.nonvacuous_campaignPrivacy_one
#check @V2.ZK.P15.nonvacuous_ownerPrivacy130
#print axioms V2.ZK.P15.nonvacuous_ownerPrivacy130
#check @V2.ZK.P15.nonvacuous_ownerPrivacy
#print axioms V2.ZK.P15.nonvacuous_ownerPrivacy
#check @V2.ZK.P15.nonvacuous_ownerPrivacyMaxN
#print axioms V2.ZK.P15.nonvacuous_ownerPrivacyMaxN
#check @V2.ZK.P15.nonvacuous_summary
#print axioms V2.ZK.P15.nonvacuous_summary

-- P16 headline simulation-soundness, numerics, and non-vacuity
#check @V2.SimSound.simSoundExtractable
#print axioms V2.SimSound.simSoundExtractable
#check @V2.SimSound.simSoundUnforgeable
#print axioms V2.SimSound.simSoundUnforgeable
#check @V2.SimSound.simSoundExtractable_owner
#print axioms V2.SimSound.simSoundExtractable_owner
#check @V2.SimSound.simSoundUnforgeable_owner
#print axioms V2.SimSound.simSoundUnforgeable_owner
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
#check @V2.SimSound.owner_simSoundBound_lt
#print axioms V2.SimSound.owner_simSoundBound_lt
#check @V2.SimSound.owner_simSoundBound_work_normalised
#print axioms V2.SimSound.owner_simSoundBound_work_normalised
#check @V2.SimSound.NonVacuity.nonvacuous_simSoundExtractable_one
#print axioms V2.SimSound.NonVacuity.nonvacuous_simSoundExtractable_one
#check @V2.SimSound.NonVacuity.nonvacuous_simSoundExtractable_owner
#print axioms V2.SimSound.NonVacuity.nonvacuous_simSoundExtractable_owner
#check @V2.SimSound.NonVacuity.nonvacuous_simSoundUnforgeable_owner
#print axioms V2.SimSound.NonVacuity.nonvacuous_simSoundUnforgeable_owner
#check @V2.SimSound.NonVacuity.nonvacuous_p16_summary
#print axioms V2.SimSound.NonVacuity.nonvacuous_p16_summary

-- V2GeomLink (`v2Geometry`, `v2Codes`, `v2Layout`, `v2Paths`, `v2Scan`)
#check @V2.ZK.GeomLink.wTraceLog_valid_v2
#print axioms V2.ZK.GeomLink.wTraceLog_valid_v2
#check @V2.ZK.GeomLink.wRealWitnesses_v2
#print axioms V2.ZK.GeomLink.wRealWitnesses_v2
#check @V2.ZK.GeomLink.v2_campaignPrivacy_one
#print axioms V2.ZK.GeomLink.v2_campaignPrivacy_one
#check @V2.ZK.GeomLink.v2_ownerPrivacy130
#print axioms V2.ZK.GeomLink.v2_ownerPrivacy130
#check @V2.ZK.GeomLink.v2_ownerPrivacy
#print axioms V2.ZK.GeomLink.v2_ownerPrivacy
#check @V2.ZK.GeomLink.v2_ownerPrivacyMaxN
#print axioms V2.ZK.GeomLink.v2_ownerPrivacyMaxN
#check @V2.ZK.GeomLink.v2_simSoundExtractable
#print axioms V2.ZK.GeomLink.v2_simSoundExtractable
#check @V2.ZK.GeomLink.v2_simSoundUnforgeable
#print axioms V2.ZK.GeomLink.v2_simSoundUnforgeable
#check @V2.ZK.GeomLink.v2_nonvacuous_simSoundExtractable_one
#print axioms V2.ZK.GeomLink.v2_nonvacuous_simSoundExtractable_one
#check @V2.ZK.GeomLink.v2_nonvacuous_simSoundExtractable_owner
#print axioms V2.ZK.GeomLink.v2_nonvacuous_simSoundExtractable_owner
#check @V2.ZK.GeomLink.v2_nonvacuous_simSoundUnforgeable_owner
#print axioms V2.ZK.GeomLink.v2_nonvacuous_simSoundUnforgeable_owner
#check @V2.ZK.GeomLink.v2_nonvacuous_redirect_recipient
#print axioms V2.ZK.GeomLink.v2_nonvacuous_redirect_recipient
#check @V2.ZK.GeomLink.v2_nonvacuous_redirect_destination
#print axioms V2.ZK.GeomLink.v2_nonvacuous_redirect_destination
#check @V2.ZK.GeomLink.v2_nonvacuous_redirect_delivery
#print axioms V2.ZK.GeomLink.v2_nonvacuous_redirect_delivery
#check @V2.ZK.GeomLink.v2_nonvacuous_redirect_amount
#print axioms V2.ZK.GeomLink.v2_nonvacuous_redirect_amount
#check @V2.ZK.GeomLink.v2_nonvacuous_redirect_fee
#print axioms V2.ZK.GeomLink.v2_nonvacuous_redirect_fee
#check @V2.ZK.GeomLink.v2_nonvacuous_redirect_nullifier
#print axioms V2.ZK.GeomLink.v2_nonvacuous_redirect_nullifier
#check @V2.ZK.GeomLink.v2_nonvacuous_redirect_payout
#print axioms V2.ZK.GeomLink.v2_nonvacuous_redirect_payout
#check @V2.ZK.GeomLink.v2_nonvacuous_redirect_asset
#print axioms V2.ZK.GeomLink.v2_nonvacuous_redirect_asset
#check @V2.ZK.GeomLink.v2_nonvacuous_redirect_transfer
#print axioms V2.ZK.GeomLink.v2_nonvacuous_redirect_transfer
#check @V2.ZK.GeomLink.v2_geom_priv_summary
#print axioms V2.ZK.GeomLink.v2_geom_priv_summary
