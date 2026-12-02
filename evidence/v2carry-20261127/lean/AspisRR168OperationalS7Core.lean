import AspisRR163CampaignS7Core

/-! Pure constant-tape specialization of the two-call campaign.
The coin cardinality, sampler and call programs stay variables. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168OperationalS7Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

theorem constant_tape (n : Nat) (coins : Fin n)
    (sampleN : Nat → Fin n → Program Bytes State Public)
    (codeN : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (sampleOne : Nat → Fin 1 → Program Bytes State Public)
    (codeOne : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (hs : ∀ a, sampleN a coins = sampleOne a 0) (hc : codeN coins = codeOne 0)
    (V : Input → Program Bytes State Bool) (initial : History) (probe : Bytes)
    (fallback f : Input) :
    seq (VisitTrace.game sampleN codeN (fun _ => coins) (fun _ => coins)
      (Round163CampaignS7Core.adv f fallback probe) 0 [] [] 0 initial)
      (fun o => Round154.Toy.finish o (V o.forgery)) =
    Round163CampaignS7Core.twoCallTrace sampleOne codeOne V initial probe fallback f := by
  simp only [Round163CampaignS7Core.twoCallTrace,VisitTrace.game,
    Round163CampaignS7Core.adv,Round155.tape,invoke,Round155.seq_assoc,
    Round154.Toy.finish_eq,seq,hs,hc]

#print axioms constant_tape
end AspisRR.Round168OperationalS7Core
end
