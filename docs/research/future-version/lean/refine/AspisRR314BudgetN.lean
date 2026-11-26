import AspisRR314Budget
import AspisRR196_191Run

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round314
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228

/-- For the one-submission embedding, the new count is the old game count. -/
theorem askReads_ofCampN {n : Nat} (tape : Nat → State) (C : Round196.CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    askReads (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape Round155.tape
      D H (ofCampN C) 0 Round168.Fixed.initial =
      ((run H (VisitTrace.game (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.adversary)).length := by
  rw [askReads_eq_origins]
  change ((run H (genNK tape (ofCampN C) D)).2.2.1.filter _).length = _
  rw [run_genNK_ofCampN]
  change ((run H (VisitTrace.experiment D AspisR33.dV_aspisR33 _)).2.2.1.filter _).length = _
  rw [Round196.experiment_origins]
  simp [List.filter_append, List.filter_replicate]

/-- The budgets coincide on the old one-submission campaign embedding. -/
theorem advBudgetNK_ofCampN_iff {n : Nat} (C : Round196.CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) :
    AdvBudgetNK (ofCampN C) D Q_H ↔ Round203.AdvBudgetN C Q_H := by
  simp only [AdvBudgetNK, Round203.AdvBudgetN, Round203.AdvReads, askReads_ofCampN]

#print axioms askReads_ofCampN
#print axioms advBudgetNK_ofCampN_iff
end AspisRR.Round314
end
