import AspisR33FailureBoundModel
import AspisFailureBoundModel

/-! Full OLD/NEW statement record and single top axioms audit. Model only:
packed verify_hooked, two-fold; external-certificate and one-fold excluded. -/
set_option pp.universes false
set_option pp.fullNames true
set_option pp.explicit true
set_option format.width 120

#check AspisR33.AcceptanceLink.transcript_take33
#check AspisR33.AcceptanceLink.aspis_relation
#check AspisR33.CleanRun.base
#check AspisR33.CleanRun.r1base
#check AspisR33.CleanRun.base_split
#check AspisR33.CleanRun.words_base_eq
#check AspisR33.CleanRun.charged_split
#check AspisR33.CleanRun.Decodes40
#check AspisR33.CleanRun.decodes_r1rows
#check AspisR33.CleanRun.decodes40_of_final
#check AspisR33.CleanRun.decodes40
#check AspisR33.CleanRun.hit_implies_chain
#check AspisR33.CleanRun.charged_reads
#check AspisR33.CleanRun.hit_in_prefix
#check AspisR33.CleanFacts.stored
#check AspisR33.CleanFacts.rounds40
#check AspisR33.CleanFacts.full_view
#check AspisR33.CleanFacts.accepts_eq
#check AspisR33.CleanFacts.same_transcript
#check AspisR33.CleanFacts.accepted_checks40
#check AspisR33.CleanFacts.format_congr
#check AspisR33.CleanFacts.format_of_checks
#check AspisR33.CleanFacts.erased_transcript_tag
#check AspisR33.CleanFacts.decision_tag
#check AspisR33.CleanFacts.verifier_tag
#check AspisR33.CleanFacts.accepted_tag
#check AspisR33.CleanFacts.words_recorded
#check AspisR33.CleanFacts.proof_idempotent
#check AspisR33.CleanFacts.word_alignment40
#check AspisR33.FailureBound.exp
#check AspisR33.FailureBound.expE
#check AspisR33.FailureBound.Run
#check AspisR33.FailureBound.rounds40
#check AspisR33.FailureBound.bad40
#check AspisR33.FailureBound.AcceptedChecks40
#check AspisR33.FailureBound.WordAlignment40
#check AspisR33.FailureBound.HitInPrefix40
#check AspisR33.FailureBound.clean_core
#check AspisR33.FailureBound.clean40_at
#check AspisR33.FailureBound.clean40
#check AspisR33.FailureBound.failure_bound40
#check AspisR33.FailureBound.failure_bound40P
#check AspisR33.CleanJoin.accepted_checks40
#check AspisR33.CleanJoin.word_alignment40
#check AspisR33.CleanJoin.hit_in_prefix40
#check AspisR33.CleanJoin.read_owners
#check AspisR33.CleanJoin.no_third_route
#check AspisR33.FailureBound.Joined.FinalDecoding40
#check AspisR33.FailureBound.Joined.failure_bound40P_of_final
#check AspisR33.Numeric.Bound.failure_le_per_query
#check AspisR33.FailureBoundModel.final_decoding40
#check AspisR33.FailureBoundModel.failure_bound40P_model
#check AspisR33.FailureBoundModel.failure_le_per_query_model
#check AspisR33.FailureBoundModel.hq_of_done
#check AspisFailureBoundModel.failure_bound40P_model
#check AspisFailureBoundModel.failure_le_per_query_model
#print axioms AspisR33.FailureBoundModel.failure_bound40P_model
#print axioms AspisR33.FailureBoundModel.failure_le_per_query_model
