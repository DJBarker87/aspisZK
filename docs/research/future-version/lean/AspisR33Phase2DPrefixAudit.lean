import AspisR33ChargedHitMass40
import AspisR33ChargedFinalDecoding
import AspisFailureBoundModel

/-! R33 phase 2d compiled-prefix statement audit. Model only: packed verify_hooked,
two-fold schedule; external-certificate and one-fold variants excluded.
OLD tops are printed as the before record only. No NEW top is claimed. -/
set_option pp.universes false
set_option pp.fullNames true
set_option pp.explicit true
set_option format.width 120

#check @AspisR33.RowStarts40.row_weight40
#print axioms AspisR33.RowStarts40.row_weight40
#check @AspisR33.RowStarts40.rows_weight40
#print axioms AspisR33.RowStarts40.rows_weight40
#check @AspisR33.RowStarts40.verifier_weight40
#print axioms AspisR33.RowStarts40.verifier_weight40
#check @AspisR33.ChargePrefix.prover
#print axioms AspisR33.ChargePrefix.prover
#check @AspisR33.ChargePrefix.pureDecision
#print axioms AspisR33.ChargePrefix.pureDecision
#check @AspisR33.ChargePrefix.base
#print axioms AspisR33.ChargePrefix.base
#check @AspisR33.ChargePrefix.charged
#print axioms AspisR33.ChargePrefix.charged
#check @AspisR33.ChargePrefix.base_eval
#print axioms AspisR33.ChargePrefix.base_eval
#check @AspisR33.ChargePrefix.charged_eval
#print axioms AspisR33.ChargePrefix.charged_eval
#check @AspisR33.ChargePrefix.base_trace
#print axioms AspisR33.ChargePrefix.base_trace
#check @AspisR33.ChargePrefix.starts
#print axioms AspisR33.ChargePrefix.starts
#check @AspisR33.ChargedWeight40.charged_weight40
#print axioms AspisR33.ChargedWeight40.charged_weight40
#check @AspisR33.HitMass.chronological_prefix
#print axioms AspisR33.HitMass.chronological_prefix
#check @AspisR33.HitMass.recovered
#print axioms AspisR33.HitMass.recovered
#check @AspisR33.HitMass.recovered_eval
#print axioms AspisR33.HitMass.recovered_eval
#check @AspisR33.HitMass.Classifier
#print axioms AspisR33.HitMass.Classifier
#check @AspisR33.HitMass.prefixHit
#print axioms AspisR33.HitMass.prefixHit
#check @AspisR33.HitMass.hit_mass
#print axioms AspisR33.HitMass.hit_mass
#check @AspisR33.HitMass.mass_of_recovered
#print axioms AspisR33.HitMass.mass_of_recovered
#check @AspisR33.ChargedHitMass40.restricted_union_bound_weighted40
#print axioms AspisR33.ChargedHitMass40.restricted_union_bound_weighted40
#check @AspisR33.ChargedFinalDecoding.base_words
#print axioms AspisR33.ChargedFinalDecoding.base_words
#check @AspisR33.ChargedFinalDecoding.final_decodes
#print axioms AspisR33.ChargedFinalDecoding.final_decodes

#check @AspisFailureBoundModel.failure_bound40P_model
#check @AspisFailureBoundModel.failure_le_per_query_model
