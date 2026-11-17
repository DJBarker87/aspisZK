import AspisCampaignChains

/-! Actual submission positions in the complete log. No first-consumer
partition or disjointness assertion occurs in these statements. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

theorem submission_position (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (pre : Log) (item : Submission)
    (mem : item ∈ (eval H (run D s pre)).2.2) :
    ∃ tail, erase (eval H (run D s pre)).2.1 = erase item.before ++ item.reads ++ tail ∧
      (item.reads, item.verdict) =
        eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 item.input) := by
  induction s generalizing pre with
  | done => simp [run, eval] at mem
  | ask a next ih => exact ih (H a) _ mem
  | submit input next ih =>
      simp only [run, eval_bind, OracleProgramRecording.eval_record, eval,
        List.append_nil] at mem ⊢
      rcases List.mem_cons.mp mem with head | later
      · subst item
        refine ⟨(eval H (run D
          (next (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).2)
          (pre ++ label .verifier
            (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1))).1, ?_, rfl⟩
        rw [run_log]
        simp only [erase, label, List.map_append, List.map_map, Function.comp_apply,
          List.append_assoc]
      · exact ih _ _ later

/-- Every locally completed charged chain is the SAME global event. A read
may occur in the prefixes of many accepted or rejected verifications. -/
theorem item_hit_is_global {X M C Y : Type}
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (D : LiteralByteProtocol.Decoder) (s : Strategy) (H : Bytes → State)
    (item : Submission) (mem : item ∈ (eval H (run D s [])).2.2)
    (hit : hitsChain3 dec bad emptyTable (erase item.before ++ item.reads)) :
    hitsChain3 dec bad emptyTable (eval H (run D s [])).1 := by
  obtain ⟨tail, position, _⟩ := submission_position D s H [] item mem
  have log_eq : erase (eval H (run D s [])).2.1 = (eval H (run D s [])).1 := by
    simpa using run_log D s H []
  rw [log_eq] at position
  rw [position]
  exact hitsChain3_append dec bad emptyTable (erase item.before ++ item.reads) tail hit

#print axioms submission_position
#print axioms item_hit_is_global
end AspisCampaign
end
