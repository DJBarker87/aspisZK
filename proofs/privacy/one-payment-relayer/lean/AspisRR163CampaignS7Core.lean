import AspisRR155Campaign
import AspisRR163Projection

/-! Symbolic two-call campaign. The sampler, call and verifier remain variables:
kernel checking never needs the concrete height-18 indexed call program. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163CampaignS7Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

def adv (f fallback : Input) (probe : Bytes) : Adversary :=
  .prove_h 0 fun _ => .prove_h 1 fun reply =>
    .hash probe fun v => .output (if v = 0 then f else reply.getD fallback)

def twoCallTrace
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (V : Input → Program Bytes State Bool)
    (initial : History) (probe : Bytes) (fallback f : Input) :=
  seq (VisitTrace.game sample callCode Round155.tape Round155.tape
    (adv f fallback probe) 0 [] [] 0 initial)
    (fun o => Round154.Toy.finish o (V o.forgery))

theorem shape
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (V : Input → Program Bytes State Bool)
    (initial : History) (probe : Bytes) (fallback f : Input) :
    twoCallTrace sample callCode V initial probe fallback f =
      seq (lift .sampler (track (sample 0 0) initial)) fun xh =>
        seq (lift .simulator (track (callCode 0 xh.1 xh.2) xh.2)) fun rh =>
          .visit xh.1 xh.2 rh.1
            (seq (lift .sampler (track (sample 1 0)
              ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩)) fun yh =>
              seq (lift .simulator (track (callCode 0 yh.1 yh.2) yh.2)) fun sh =>
                .visit yh.1 yh.2 sh.1
                  (.ask .adversary probe fun v =>
                    Round154.Toy.finish
                      ⟨if v = 0 then f else sh.1.reply.getD fallback,
                        [yh.1,xh.1],[yh.1,xh.1],1,2⟩
                      (V (if v = 0 then f else sh.1.reply.getD fallback)))) := by
  simp only [twoCallTrace,VisitTrace.game,adv,Round155.tape,
    invoke,Round155.seq_assoc,Round154.Toy.finish_eq,seq]

theorem actual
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
    (run H (twoCallTrace sample callCode V initial probe fallback f)).1 =
      sampleLog 0 ++ firstTrack.1 ++ sampleLog 1 ++ secondTrack.1 ++
        (probe,H probe) :: (eval H (V outcome.forgery)).1 ∧
    (run H (twoCallTrace sample callCode V initial probe fallback f)).2.1.1 = outcome ∧
    (run H (twoCallTrace sample callCode V initial probe fallback f)).2.2.2 =
      [⟨X,firstHistory,firstTrack.2.1,
        sampleLog 1 ++ secondTrack.1 ++ (probe,H probe) :: (eval H (V outcome.forgery)).1⟩,
       ⟨X,nextHistory,secondTrack.2.1,
        (probe,H probe) :: (eval H (V outcome.forgery)).1⟩] := by
  dsimp only
  rw [shape]
  simp only [Round97.run_seq,Round155.run_lift,sampled_eval,run,
    Round154.Toy.finish_properties,List.map_nil,List.nil_append,
    List.append_assoc,List.cons_append,and_self]

#check shape
#print axioms shape
#check actual
#print axioms actual
end AspisRR.Round163CampaignS7Core
end
