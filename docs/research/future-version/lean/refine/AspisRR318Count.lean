import AspisRR318Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round318
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




open AspisRR.Round317 (campOriginsAt campOriginsAt_separated)
/-- Campaign-wide telescoping for the decision actually used by originSegmentAt. -/
theorem segmentAsks_matched_leAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D d
      (originProdNKAt tape C D d fallback) k [] [])).2.2 ≤
      askReadsAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial := by
  cases k with
  | zero => simp [campOriginsAt, eval, segmentAsks]
  | succ m =>
      obtain ⟨inp, hi⟩ := originSegmentAt_present tape C D d 0 H (by omega)
      have hb := campaign_tail_asks_leAt tape C D d fallback H m 0
        [(inp, (eval H (AspisR33.HitMass.verifier D d inp)).2)] inp
        (by simp) hi (by omega)
      have hf := first_ask_fuelAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial H
      simp only [campOriginsAt, eval_bind, recordOrigin_eval, originProdNKAt, replayOrigin,
        originEval_bind, originEval, eval, List.length_nil, List.append_nil, List.nil_append, hi,
        Option.getD_some, OracleProgramRecording.eval_record, segmentAsks]
      omega

/-- Only the original read-count budget is required for the matched count. -/
theorem segmentAsks_matched_budgetAt {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNKAt C D d Q_H) (t : Fin n → State) (ht : Function.Injective t)
    (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D d
      (originProdNKAt (Round196.extTape t) C D d fallback) k [] [])).2.2 ≤ Q_H :=
  (segmentAsks_matched_leAt (Round196.extTape t) C D d fallback H).trans (budget t ht H)


#print axioms segmentAsks_matched_leAt

#print axioms segmentAsks_matched_budgetAt

end AspisRR.Round318
end
