import AspisRR163CampaignS7Core
import AspisRR158Events

/-! Decision projection of the two-call trace, over variable programs.
No concrete indexed call or generated tree is normalized. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163WitnessDecisionS7Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

theorem decision
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (V : Input → Program Bytes State Bool)
    (initial : History) (probe : Bytes) (fallback f : Input)
    (H : Bytes → State) (X : Public)
    (sampleLog : Nat → List (Bytes × State)) (sampled : Nat → History → History)
    (sampled_eval : ∀ a h, eval H (track (sample a 0) h) =
      (sampleLog a,(X,sampled a h))) :
    let firstHistory := sampled 0 initial
    let firstTrack := eval H (track (callCode 0 X firstHistory) firstHistory)
    let afterFirst : History :=
      ⟨firstTrack.2.2.table,firstTrack.2.2.log,firstTrack.2.2.replies ++ [firstTrack.2.1.reply]⟩
    let nextHistory := sampled 1 afterFirst
    let secondTrack := eval H (track (callCode 0 X nextHistory) nextHistory)
    let outcome : Outcome :=
      ⟨if H probe = 0 then f else secondTrack.2.1.reply.getD fallback,[X,X],[X,X],1,2⟩
    (run H (Round163CampaignS7Core.twoCallTrace sample callCode V initial probe fallback f)).2.1.2 =
      (eval H (V outcome.forgery)).2 := by
  dsimp only
  rw [Round163CampaignS7Core.shape]
  simp only [run,Round97.run_seq,Round155.run_lift,sampled_eval,Round158.finish_decision]

#print axioms decision
end AspisRR.Round163WitnessDecisionS7Core
end
