import AspisRR338Law

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round338
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round320
attribute [local instance] Classical.propDecidable

/-- Attempted K2 source attachment, with exactly the permitted budget. -/
theorem item29_prestart_bound {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H) :
    mean (fun t : Fin n → State => item29PrestartMass (Round196.extTape t) C D) ≤
      candidatePrestartCharge Q_H k n := by
  have part := average_with_seed_collisions
    (fun t : Fin n → State => item29PrestartMass (Round196.extTape t) C D)
    (fun t => item29_prestart_mass_cap _ C D)
  apply le_trans part
  unfold candidatePrestartCharge
  refine add_le_add ?_ (le_refl _)
  rw [item29_prestart_presampling]
  apply Round195.lazyMean_family_bound
  intro H
  simp only [blockProgram_eval]

#print axioms item29_prestart_bound
end AspisRR.Round338
end
