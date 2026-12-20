import E2EPortHG1MorningGhostReplay
import E2EPortHNightReplayReduction
set_option autoImplicit false
noncomputable section
namespace AspisE2E.DriverReplay
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay

abbrev Model := EntryContext → Program Bytes State Bool
abbrev Tape := List (Submission Bytes State EntryContext Bool)

/-- One pass over the saved submission list. The physical and model
queries are both issued, but only the latter extend the extractor log. -/
def rounds (model : Model) (cs : List EntryContext) (padding : EntryContext) :
    Nat → Nat → ShaHistory → Program Bytes State Tape
  | 0, _, _ => .done []
  | n+1, i, full =>
    let c := cs[i]?.getD padding
    bind (stage2Reads c) fun observed =>
      bind (OracleProgramRecording.record (model c)) fun v =>
        let next := full ++ v.1
        bind (rounds model cs padding n (i+1) next) fun tail =>
          .done (⟨c,stage2Bit observed,next⟩ :: tail)

theorem subsequent (p : Program Bytes State (List EntryContext)) (pad : EntryContext)
    (model : Model) (H : Bytes → State) (n : Nat) (full : ShaHistory)
    (hist : List (EntryContext × Bool)) (ne : hist ≠ []) :
    eval H (replay model (replayAdversary p pad) n (eval H p).1 full hist) =
      eval H (rounds model (eval H p).2 pad n hist.length full) := by
  induction n generalizing full hist with
  | zero => rfl
  | succ n ih =>
    have first : eval H (replayAdversary p pad (eval H p).1 hist) =
        ([], (eval H p).2[hist.length]?.getD pad) := by
      cases hist with
      | nil => contradiction
      | cons => simp only [replayAdversary, replayTape_eval, Option.getD_some, eval]
    have later (f : ShaHistory) (c : EntryContext) (b : Bool) := ih f (hist ++ [(c,b)]) (by simp)
    simp only [replay, rounds, eval_bind, OracleProgramRecording.eval_record, first,
      List.append_nil, List.nil_append, later, List.length_append, List.length_singleton]

#print axioms subsequent

theorem first_round (p : Program Bytes State (List EntryContext)) (pad : EntryContext)
    (model : Model) (H : Bytes → State) (n : Nat) :
    let r := eval H p
    let v := eval H (rounds model r.2 pad (n+1) 0 r.1)
    eval H (replay model (replayAdversary p pad) (n+1) [] [] []) =
      (r.1 ++ v.1, v.2) := by
  have first : eval H (replayAdversary p pad [] []) =
      ((eval H p).1, (eval H p).2[0]?.getD pad) := by
    simp only [replayAdversary, eval_bind, eval, List.append_nil]
  have later (f : ShaHistory) (c : EntryContext) (b : Bool) :=
    subsequent p pad model H n f [(c,b)] (by simp)
  simp only [replay, rounds, eval_bind, OracleProgramRecording.eval_record, first,
    List.append_nil, List.nil_append, later, List.length_singleton]

#print axioms first_round
end AspisE2E.DriverReplay
