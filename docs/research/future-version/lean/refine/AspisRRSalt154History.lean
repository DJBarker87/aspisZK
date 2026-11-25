import AspisRRSalt154Executed

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt154
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt143
open AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt149
open AspisRR.RoundSalt152

/-- Retain the executed call trace, without running a forced diagnostic. -/
def historyBody (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool)) :
    Program Bytes State (CallTrace × Run) :=
  bind (Round87.capture enriched) fun p =>
  bind (Round87.capture (post (projectCallView p))) fun z =>
  bind (Round87.capture (terminal z.2)) fun t =>
  .done (p.2,(p.1 ++ z.1 ++ t.1,t.2))

theorem history_trace (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool)) (H : Bytes → State) :
    (eval H (historyBody enriched post terminal)).2.1 = (eval H enriched).2 := by
  simp only [historyBody, eval_bind, Round87.capture_eval, eval]

theorem history_run (honest : Program Bytes State Exit)
    (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool)) (H : Bytes → State)
    (projection : projectCallView (eval H enriched) = eval H honest) :
    (eval H (historyBody enriched post terminal)).2.2 =
      eval H (localBody honest post terminal) := by
  have logs := congrArg Prod.fst projection
  dsimp only [projectCallView] at logs
  simp only [historyBody, localBody, eval_bind, Round87.capture_eval, eval,
    projection, logs, List.append_nil, List.append_assoc]

theorem history_log (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool)) (H : Bytes → State) :
    (eval H (historyBody enriched post terminal)).1 =
      (eval H (historyBody enriched post terminal)).2.2.1 := by
  simp only [historyBody, eval_bind, Round87.capture_eval, eval,
    List.append_nil, List.append_assoc]

def historyEnd {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    Program Bytes State (CallTrace × Run) :=
  historyBody (enrichedCall D m.val (tapeOf s m.val))
    (fun p => post (reply D m.val (tapeOf s m.val) p))
    (fun f => AspisRR.experiment dec (RoundSalt68.terminal RoundSalt46.nodeC)
      (.done (localOutcome D m.val f)))

theorem history_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    historyEnd D s m post dec = historyBody (enrichedCall D m.val (tapeOf s m.val))
      (fun p => post (reply D m.val (tapeOf s m.val) p))
      (fun f => AspisRR.experiment dec (RoundSalt68.terminal RoundSalt46.nodeC)
        (.done (localOutcome D m.val f))) := by
  delta historyEnd
  rfl

theorem history_call_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s m post dec)).2.1 =
      (eval H (enrichedCall D m.val (tapeOf s m.val))).2 :=
  Eq.trans (congrArg (fun p => (eval H p).2.1) (history_equation D s m post dec))
    (history_trace (enriched := enrichedCall D m.val (tapeOf s m.val))
      (post := fun p => post (reply D m.val (tapeOf s m.val) p))
      (terminal := fun f => AspisRR.experiment dec (RoundSalt68.terminal RoundSalt46.nodeC)
        (.done (localOutcome D m.val f))) (H := H))

theorem history_retained_run {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s m post dec)).2.2 = eval H (localEnd D s m post dec) :=
  Eq.trans (congrArg (fun p => (eval H p).2.2) (history_equation D s m post dec))
    (Eq.trans (history_run (honest := call D m.val (tapeOf s m.val))
      (enriched := enrichedCall D m.val (tapeOf s m.val))
      (post := fun p => post (reply D m.val (tapeOf s m.val) p))
      (terminal := fun f => AspisRR.experiment dec (RoundSalt68.terminal RoundSalt46.nodeC)
        (.done (localOutcome D m.val f))) (H := H)
      (projection := call_projection D m.val (tapeOf s m.val) H))
      (congrArg (eval H) (Eq.symm (local_program D s m post dec))))

/-- All issued reads, including repeats and terminal work, are unchanged. -/
theorem history_reads_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s m post dec)).1 = (eval H (localEnd D s m post dec)).1 :=
  Eq.trans (congrArg (fun p => (eval H p).1) (history_equation D s m post dec))
    (Eq.trans (history_log (enriched := enrichedCall D m.val (tapeOf s m.val))
      (post := fun p => post (reply D m.val (tapeOf s m.val) p))
      (terminal := fun f => AspisRR.experiment dec (RoundSalt68.terminal RoundSalt46.nodeC)
        (.done (localOutcome D m.val f))) (H := H))
      (Eq.trans (congrArg (fun p => (eval H p).2.2.1)
        (Eq.symm (history_equation D s m post dec)))
        (congrArg Prod.fst (history_retained_run D s m H post dec))))

theorem history_one_call {Private : Type} (D : OrderedData Private)
    (s : Fin (8*1) → NZ) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s (0 : Fin 1) post dec)).2.2 =
      eval H (orderedEnd D s (.call (fun r => .submit (post r))) dec) :=
  Eq.trans (history_retained_run D s (0 : Fin 1) H post dec)
    (local_end_one D s post dec H)

/-- Retained attempt membership is now data returned by an actual END program. -/
theorem history_attempts_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (historyEnd D s m post dec)).2.1.attempts =
      (eval H (enrichedCall D m.val (tapeOf s m.val))).2.attempts :=
  congrArg CallTrace.attempts (history_call_at D s m H post dec)

theorem executed_history_end_build {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built)
    (entered : (k.val,t) ∈ (eval H (historyEnd D s m post dec)).2.1.attempts)
    (completed : t.built = some b) :
    b = (eval H (endObservation D s m k post dec)).2.1.1 :=
  executed_end_build D s m k H post dec t b
    (Eq.mp (congrArg (fun attempts => (k.val,t) ∈ attempts)
      (history_attempts_at D s m H post dec)) entered) completed

/-- Exact publication factorisation through this retained actual history.
This does not assert that the serialiser preserves every replay opening. -/
theorem history_publication_factorisation {Private : Type} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) :
    ∃ g : Nat → Option AttemptReplay → Input, ∀ {n : Nat}
      (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
      (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder),
      D.publish m.val (tapeOf s m.val) (eval H (call D m.val (tapeOf s m.val))) =
        g m.val (publicReplay shown m.val (eval H (historyEnd D s m post dec)).2.1) := by
  obtain ⟨g,hg⟩ := publication_factorisation D shown factors
  refine ⟨g,fun s m H post dec => ?_⟩
  exact Eq.trans (hg m.val (tapeOf s m.val) H)
    (congrArg (fun t => g m.val (publicReplay shown m.val t))
      (Eq.symm (history_call_at D s m H post dec)))

#print axioms history_trace
#print axioms history_run
#print axioms history_log
#print axioms history_equation
#print axioms history_call_at
#print axioms history_retained_run
#print axioms history_reads_at
#print axioms history_one_call
#print axioms history_attempts_at
#print axioms executed_history_end_build
#print axioms history_publication_factorisation
end AspisRR.RoundSalt154
end
