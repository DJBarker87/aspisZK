import AspisRR163CampaignS7Core

/-! Probe membership over variable call programs; no indexed tree reduction. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163ProbeS7Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

theorem probe_read
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (V : Input → Program Bytes State Bool)
    (initial : History) (probe : Bytes) (fallback f : Input)
    (H : Bytes → State) (X : Public)
    (sampleLog : Nat → List (Bytes × State)) (sampled : Nat → History → History)
    (sampled_eval : ∀ a h, eval H (track (sample a 0) h) =
      (sampleLog a,(X,sampled a h))) :
    probe ∈ (eval H (erase
      (Round163CampaignS7Core.twoCallTrace sample callCode V initial probe fallback f))).1.map Prod.fst := by
  rw [← run_projection,(Round163CampaignS7Core.actual sample callCode V initial probe
    fallback f H X sampleLog sampled sampled_eval).1]
  apply List.mem_map.mpr
  refine ⟨(probe,H probe),?_,rfl⟩
  simp only [List.append_assoc]
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_cons_self

#print axioms probe_read
end AspisRR.Round163ProbeS7Core
end
