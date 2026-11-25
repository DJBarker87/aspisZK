import AspisRRSalt150Step

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt149

def cutView (base : Input) (q : Nat) (z : View Bytes State Input) : View Bytes State Input :=
  (z.1.take q, {base with stored := (z.1[q]?).map Prod.fst |>.getD []})

def cutObservation (base : Input) (q : Nat) (d : Observation) : Observation :=
  (d.1,d.2.1,cutView base q d.2.2)

private def observe (build : Program Bytes State Built)
    (trace : Program Bytes State CallTrace) (plain : Program Bytes State RoundSalt143.Exit)
    (publish : View Bytes State RoundSalt143.Exit → Reply)
    (post : Reply → Program Bytes State Input) : Program Bytes State Observation :=
  bind build fun b =>
  bind (Round87.capture trace) fun c =>
  bind (Round87.capture plain) fun p =>
  bind (Round87.capture (post (publish p))) fun z =>
  .done (b,c.2.exit,z)

private theorem observe_before_read (build : Program Bytes State Built)
    (trace : Program Bytes State CallTrace) (plain : Program Bytes State RoundSalt143.Exit)
    (publish : View Bytes State RoundSalt143.Exit → Reply)
    (post : Reply → Program Bytes State Input) (base : Input) (q : Nat) (H : Bytes → State) :
    (eval H (observe build trace plain publish (fun r => beforeRead base q (post r)))).2 =
      cutObservation base q (eval H (observe build trace plain publish post)).2 := by
  simp only [observe, eval_bind, Round87.capture_eval, eval,
    before_read_eval, cutObservation, cutView]

/-- The event diagnostics are unchanged by cutting the adversary program.
The resulting read log contains just the preceding adversary reads, and its
output is the next unasked input. This is an equality on every complete oracle. -/
theorem observation_before_read {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (base : Input) (q : Nat) :
    (eval H (observationProgram D s m k
      (fun reply => beforeRead base q (post reply)))).2 =
      cutObservation base q (eval H (observationProgram D s m k post)).2 := by
  exact observe_before_read (forcedBuild D m.val (tapeOf s m.val) k.val)
    (enrichedCall D m.val (tapeOf s m.val)) (call D m.val (tapeOf s m.val))
    (reply D m.val (tapeOf s m.val)) post base q H

#print axioms observation_before_read
end AspisRR.RoundSalt150
end
