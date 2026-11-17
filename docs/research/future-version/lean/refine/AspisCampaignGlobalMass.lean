import AspisCampaignExecution
import AspisR33RowStarts40

/-! One weighted bound for the complete campaign log. The existing FULL
verifier lemma has a terminal surcharge; this file retains it explicitly.
It is a bound on a global decoded event, not on extraction failure. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.dV_aspisR33 AspisRowStarts40.verifierCharge40
  AspisPerStep.RowStarts.capMax

def verifierFullCharge : ℚ := AspisRowStarts40.verifierCharge40 +
  975 * AspisPerStep.RowStarts.capMax

theorem verifier_full_weight (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 ≤
      verifierFullCharge := by
  let row := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
    ⟨input.statement,[]⟩)
  let tail := (eval H (AspisR33.dV_aspisR33 input.stored
    (LiteralTranscript.erasePrefix row.2) (LiteralTranscript.erase (input.proof 40)))).1
  have rows : decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      row.1 ≤ AspisRowStarts40.verifierCharge40 := by
    simpa only [AspisR33.Starts.verifier, eval_bind, eval, List.append_nil] using
      AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true) H
        input.statement input.proof T
  have tailCount := DecoderQueryAccounting.starts_le_queries AspisRows40.FinalStarts.decFinal
    (applyTrace T row.1) tail
  have tailLength : tail.length ≤ 975 := AspisR33.decision_budgetSR33 input.stored H
    (LiteralTranscript.erasePrefix row.2) (LiteralTranscript.erase (input.proof 40))
  have tailWeight := decoderFirstWeight_le_count_mul AspisRows40.FinalStarts.decFinal
    AspisCharge40.charge40 AspisPerStep.RowStarts.capMax
    AspisRowStarts40.charge40_le_capMax (applyTrace T row.1) tail
  have count : (DecodedFirstReadUnionBound.decoderFirstReads AspisRows40.FinalStarts.decFinal
      (applyTrace T row.1) tail : ℚ) ≤ 975 := by exact_mod_cast tailCount.trans tailLength
  rw [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  change decoderFirstWeight _ _ T (row.1 ++ tail) ≤ _
  rw [decoderFirstWeight_append]
  unfold verifierFullCharge
  exact add_le_add rows (tailWeight.trans
    (mul_le_mul_of_nonneg_right count AspisPerStep.RowStarts.capMax_nonneg))


theorem full_weight (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (pre : Log) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (eval H (run D s pre)).1 ≤
      ((counts D H s).1 : ℚ) * capMax +
        ((counts D H s).2 : ℚ) * verifierFullCharge := by
  induction s generalizing pre T with
  | done => simp [run, eval, counts, decoderFirstWeight]
  | ask a next ih =>
      simp only [run, eval, counts, decoderFirstWeight]
      have h := ih (H a) (pre ++ [(.attacker,(a,H a))]) (put T a (H a))
      have hc := charge40_le_capMax a T
      split_ifs <;> push_cast <;> nlinarith [capMax_nonneg]
  | submit input next ih =>
      simp only [run, counts, eval_bind, OracleProgramRecording.eval_record, eval,
        List.append_nil, decoderFirstWeight_append]
      have hv := verifier_full_weight D input H T
      have h := ih (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).2
        (pre ++ label .verifier
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1)
        (applyTrace T (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1)
      push_cast
      nlinarith

theorem fullCharge_nonneg : 0 ≤ verifierFullCharge := by
  unfold verifierFullCharge
  have rows : 0 ≤ AspisRowStarts40.verifierCharge40 := by
    unfold AspisRowStarts40.verifierCharge40
    apply List.sum_nonneg
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    unfold AspisRowStarts40.rowCharge40 AspisPerStep.RowStarts.rowCharge
    split_ifs <;> first
      | exact add_nonneg (classCap_nonneg _) capMax_nonneg
      | simpa using classCap_nonneg n
      | exact AspisRowStarts40.finalCap_nonneg n
  exact add_nonneg rows (mul_nonneg (by norm_num) capMax_nonneg)

theorem global_decoded_mass (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    lazyMean (bind (run D s []) (fun _ => .done ((),true))) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
          (Q : ℚ)*capMax + (k : ℚ)*verifierFullCharge := by
  apply weighted_decoded_first_read_bound _ _ charge40
  · exact decFinal_le_charge40 AspisOneTx.decodePairS
  · apply weightedReadsBound_of_traces
    intro H
    simp only [eval_bind, eval, List.append_nil]
    have hw := full_weight D s H [] emptyTable
    have hq : ((counts D H s).1 : ℚ) ≤ Q := by exact_mod_cast (budget H).1
    have hk : ((counts D H s).2 : ℚ) ≤ k := by exact_mod_cast (budget H).2
    exact hw.trans (add_le_add
      (mul_le_mul_of_nonneg_right hq capMax_nonneg)
      (mul_le_mul_of_nonneg_right hk fullCharge_nonneg))

#print axioms verifier_full_weight
#print axioms full_weight
#print axioms fullCharge_nonneg
#print axioms global_decoded_mass
end AspisCampaign
end
