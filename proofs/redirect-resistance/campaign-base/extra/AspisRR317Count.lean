import AspisRR317Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round317
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316



/-- Campaign-wide telescoping for the decision actually used by originSegment. -/
theorem segmentAsks_matched_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D AspisR33.dV_aspisR33
      (originProdNK tape C D fallback) k [] [])).2.2 ≤
      askReads (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D H C 0 Round168.Fixed.initial := by
  cases k with
  | zero => simp [campOriginsAt, eval, segmentAsks]
  | succ m =>
      obtain ⟨inp, hi⟩ := originSegment_present tape C D 0 H (by omega)
      have hb := campaign_tail_asks_le tape C D fallback H m 0
        [(inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2)] inp
        (by simp) hi (by omega)
      have hf := first_ask_fuel (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial H
      simp only [campOriginsAt, eval_bind, recordOrigin_eval, originProdNK, replayOrigin,
        originEval_bind, originEval, eval, List.length_nil, List.append_nil, List.nil_append, hi,
        Option.getD_some, OracleProgramRecording.eval_record, segmentAsks]
      omega

/-- Only the original read-count budget is required for the matched count. -/
theorem segmentAsks_matched_budget {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK C D Q_H) (t : Fin n → State) (ht : Function.Injective t)
    (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D AspisR33.dV_aspisR33
      (originProdNK (Round196.extTape t) C D fallback) k [] [])).2.2 ≤ Q_H :=
  (segmentAsks_matched_le (Round196.extTape t) C D fallback H).trans (budget t ht H)

/-- The parameterised recorder agrees exactly with the existing separated recorder. -/
theorem campOriginsAt_separated (D : LiteralByteProtocol.Decoder) (A : OriginAdv) :
    ∀ m L h, campOriginsAt D (RoundKS14.decision RoundKS14.separatedNode) A m L h =
      campOrigins D A m L h := by
  intro m
  induction m with
  | zero => intro L h; rfl
  | succ m ih => intro L h; simp only [campOriginsAt, campOrigins, ih]

#print axioms segmentAsks_matched_le
#print axioms segmentAsks_matched_budget
#print axioms campOriginsAt_separated
end AspisRR.Round317
end
