import AspisRR316One

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round316
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314

theorem segmentAsks_one_budget {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK C D Q_H) (t : Fin n → State) (ht : Function.Injective t)
    (H : Bytes → State) :
    segmentAsks (AspisV8R19.MemoizedProgramLaw.eval H
      (campOrigins D (originProdNK (Round196.extTape t) C D fallback) 1 [] [])).2.2 ≤ Q_H := by
  exact (segmentAsks_one_le (Round196.extTape t) C D fallback H).trans (budget t ht H)

#print axioms segmentAsks_one_budget
end AspisRR.Round316
end
