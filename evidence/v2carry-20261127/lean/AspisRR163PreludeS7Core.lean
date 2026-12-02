import AspisRR163CampaignS7Core

/-! Prelude projection over variable call programs; no concrete call reduction. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163PreludeS7Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

def prelude
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (initial : History) (probe : Bytes) (fallback f : Input) :=
  VisitTrace.game sample callCode Round155.tape Round155.tape
    (Round163CampaignS7Core.adv f fallback probe) 0 [] [] 0 initial

theorem actual
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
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
    (run H (prelude sample callCode initial probe fallback f)).1 =
      sampleLog 0 ++ firstTrack.1 ++ sampleLog 1 ++ secondTrack.1 ++ [(probe,H probe)] ∧
    (run H (prelude sample callCode initial probe fallback f)).2.1 =
      ⟨if H probe=0 then f else secondTrack.2.1.reply.getD fallback,[X,X],[X,X],1,2⟩ := by
  dsimp only
  simp only [prelude,VisitTrace.game,Round163CampaignS7Core.adv,Round155.tape,
    invoke,Round97.run_seq,Round155.run_lift,sampled_eval,run,List.append_nil,List.map_nil,
    List.append_assoc,List.singleton_append,and_self]

#print axioms actual
end AspisRR.Round163PreludeS7Core
end
