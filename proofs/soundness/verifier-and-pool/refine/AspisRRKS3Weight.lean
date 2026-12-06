import AspisRRKS2Campaign
import AspisR33ChargedHitMass40
import AspisR33RowStarts40
import AspisLib_QueryAccounting

/-! RR-KS round 3, step 1 of the white-box campaign: the decoded first-read WEIGHT of the one
campaign log.  Every read of the log is charged at most `capMax`; the verifier-row reads of each
pass are charged at most `verifierCharge40` TOGETHER (once per submission), not per read.  So
the weight of the whole log is at most `(log length) * capMax + k * verifierCharge40`: the
shared term is paid once at the total length, the per-verification term once per submission. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS3
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisR33
open AspisRR.RoundKS2
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.dV_aspisR33 AspisRowStarts40.verifierCharge40
  AspisPerStep.RowStarts.capMax

/-- The weight of any trace is at most its length times `capMax`. -/
theorem trace_weight_le_length (T : Table Bytes State) (tr : List (Bytes × State)) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T tr ≤
      (tr.length : ℚ) * capMax := by
  refine (decoderFirstWeight_le_count_mul AspisRows40.FinalStarts.decFinal
    AspisCharge40.charge40 AspisPerStep.RowStarts.capMax
    AspisRowStarts40.charge40_le_capMax T tr).trans ?_
  have h := DecoderQueryAccounting.starts_le_queries AspisRows40.FinalStarts.decFinal T tr
  have hc : (decoderFirstReads AspisRows40.FinalStarts.decFinal T tr : ℚ) ≤ tr.length := by
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_right hc AspisPerStep.RowStarts.capMax_nonneg

/-- One verifier pass: its row reads cost at most `verifierCharge40` in all, plus `capMax` per
read of the pass. -/
theorem pass_weight (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 ≤
      AspisRowStarts40.verifierCharge40 +
        ((eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1.length : ℚ) *
          AspisPerStep.RowStarts.capMax := by
  let row := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
    ⟨input.statement,[]⟩)
  let tail := (eval H (AspisR33.dV_aspisR33 input.stored
    (LiteralTranscript.erasePrefix row.2) (LiteralTranscript.erase (input.proof 40)))).1
  have rows : decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      row.1 ≤ AspisRowStarts40.verifierCharge40 := by
    simpa only [AspisR33.Starts.verifier, eval_bind, eval, List.append_nil] using
      AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true) H
        input.statement input.proof T
  have tailW := trace_weight_le_length (applyTrace T row.1) tail
  rw [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  change decoderFirstWeight _ _ T (row.1 ++ tail) ≤ _
  rw [decoderFirstWeight_append]
  have hl : (((row.1 ++ tail).length : Nat) : ℚ) = (row.1.length : ℚ) + (tail.length : ℚ) := by
    rw [List.length_append]; push_cast; ring
  rw [hl]
  have hr : (0 : ℚ) ≤ (row.1.length : ℚ) * AspisPerStep.RowStarts.capMax :=
    mul_nonneg (Nat.cast_nonneg _) AspisPerStep.RowStarts.capMax_nonneg
  nlinarith

/-- One submission (the adversary's reads, then one verifier pass). -/
theorem original_weight (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 ≤
      AspisRowStarts40.verifierCharge40 +
        ((eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1.length : ℚ) *
          AspisPerStep.RowStarts.capMax := by
  rw [AspisR33.HitMass.original_eval]
  rw [decoderFirstWeight_append]
  have h1 := trace_weight_le_length T (eval H P).1
  have h2 := pass_weight D (eval H P).2 H (applyTrace T (eval H P).1)
  have hl : ((((eval H P).1 ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).1).length : Nat) : ℚ)
      = ((eval H P).1.length : ℚ) +
        ((eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).1.length : ℚ) := by
    rw [List.length_append]; push_cast; ring
  simp only [hl]
  nlinarith

theorem camp_log_succ (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv)
    (H : Bytes → State) (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) :
    (eval H (camp D d A (n+1) L h)).1 =
      (eval H (AspisR33.HitMass.original D d (A L h))).1 ++
        (eval H (camp D d A n (L ++ (eval H (AspisR33.HitMass.original D d (A L h))).1)
          (h ++ [(eval H (AspisR33.HitMass.original D d (A L h))).2]))).1 := by
  simp only [camp, eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil]

/-- The weight of the whole campaign log: `capMax` per read of the log, and the verifier-row
charge once per submission. -/
theorem camp_weight (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool))
      (T : Table Bytes State),
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (eval H (camp D AspisR33.dV_aspisR33 A n L h)).1 ≤
      ((eval H (camp D AspisR33.dV_aspisR33 A n L h)).1.length : ℚ) *
          AspisPerStep.RowStarts.capMax +
        (n : ℚ) * AspisRowStarts40.verifierCharge40 := by
  intro n
  induction n with
  | zero =>
      intro L h T
      simp [camp, eval, decoderFirstWeight]
  | succ n ih =>
      intro L h T
      rw [camp_log_succ, decoderFirstWeight_append]
      have h1 := original_weight D (A L h) H T
      have h2 := ih (L ++ (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (A L h))).1)
        (h ++ [(eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (A L h))).2])
        (applyTrace T (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (A L h))).1)
      have hl : ((((eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (A L h))).1 ++
          (eval H (camp D AspisR33.dV_aspisR33 A n
            (L ++ (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (A L h))).1)
            (h ++ [(eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (A L h))).2]))).1
          ).length : Nat) : ℚ) =
          ((eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (A L h))).1.length : ℚ) +
          ((eval H (camp D AspisR33.dV_aspisR33 A n
            (L ++ (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (A L h))).1)
            (h ++ [(eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 (A L h))).2]))).1.length
            : ℚ) := by
        rw [List.length_append]; push_cast; ring
      rw [hl]
      push_cast
      nlinarith

#print axioms trace_weight_le_length
#print axioms pass_weight
#print axioms original_weight
#print axioms camp_log_succ
#print axioms camp_weight
end AspisRR.RoundKS3
end
