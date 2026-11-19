import AspisRR175Reference

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round175
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Even a reference selected from the entire public reply pair cannot
match these pointwise stopped executions for every installed vector.
The salt vector and both hidden-label vectors are injective. No assertion
that the remaining complete background is collision-free is made. -/
theorem public_reference_transport_counterexample :
    ¬ ∃ reference : (Reply × Reply) → View Bytes State (Option State),
      ∀ tag : Fin 256,
        let H : Bytes → State := fun _ => 0
        let K := complete (Round174.stagedTable coins saltVector (labels tag)) H
        eval (complete (retained tag H) H)
          (Round167.stopBefore
            (Round167.boundaryDanger (labels tag) seeds Round168.seedCandidate) suffix) =
          reference (eval K
            (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))).2 := by
  rintro ⟨reference,same⟩
  have one := same 1
  have two := same 2
  dsimp only at one two
  have pub1 := public_replies_equal 1
  have pub2 := public_replies_equal 2
  dsimp only at pub1 pub2
  rw [pub1] at one
  rw [pub2] at two
  have eq := one.trans two.symm
  rw [retained_safe_read,retained_safe_read] at eq
  exact labels_different (Option.some.inj (congrArg Prod.snd eq))

#print axioms public_reference_transport_counterexample
#print axioms salts_injective
#print axioms target_salt
#print axioms labels_injective
#print axioms labels_different
#print axioms target_address
#print axioms no_label_window
#print axioms no_seed_match
#print axioms query_safe
#print axioms retained_target
#print axioms retained_safe_read
#print axioms reference_transport_counterexample
#print axioms staged_parent_zero
#print axioms staged_root_zero
#print axioms public_replies_equal
#print axioms guard_must_cover_target
#print axioms safe_oracle_agreement_iff
#print axioms safe_tables_coverage
#print axioms guarded_cache_coverage
#print axioms tree_reference_coverage
#print axioms Round174.hiddenCoord_parts
#print axioms Round174.hiddenCoord_injective
#print axioms Round174.hiddenIndex_parts
#print axioms Round174.eligible_iff_unopened
#print axioms Round174.hiddenAddress_injective
#print axioms Round174.eligible_presampling
#print axioms Round174.staged_values
#print axioms Round174.actual_hidden_address
#print axioms Round174.campaign_phase_log
#print axioms Round174.campaign_phase_law
#print axioms Round174.continuation_phase_law
#print axioms Round174.charged_terminal_law
#print axioms Round174.hiddenIndex_inverse
#print axioms Round174.actual_hidden_label
#print axioms Round174.terminal_first_bad_iff
#print axioms Round174.charged_terminal_first_bad
#print axioms Round174.charged_terminal_domination
#print axioms Round174.honest_pair_eval
#print axioms Round174.two_call_eval
#print axioms Round174.honest_pair_phases
#print axioms Round174.two_call_phase_law
end AspisRR.Round175
end
