import AspisRR36AttachedOrigins
import AspisRR37DrawnRoot
import AspisRR35SnapshotOrigins

/-! A named produced-root observer for a fixed instrumented execution.
Replay runs the SAME deterministic code and fixed seed schedule on the
recorded oracle answers; it does not choose a representative private tape.
All actual calls, including rejected calls, contribute their source draws.
This is an analysis observer, not a claim about emitted instrumentation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round37
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace AspisRR.KSSelectedScan
open AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4
variable {Tape O : Type}
attribute [local instance] Classical.propDecidable

/-- Oracle agreement on the actual reads preserves private invocation data,
origins, and complete suffixes, as well as public output. -/
theorem run_agrees (T : Trace Tape O) (H G : Bytes → State)
    (agree : ∀ av ∈ (run H T).1, G av.1 = av.2) : run G T = run H T := by
  induction T with
  | done o => rfl
  | ask origin a next ih =>
    have atHead : G a = H a := agree (a,H a) (by simp only [run, List.mem_cons, true_or])
    have tail := ih (H a) (fun av mem => agree av (List.mem_cons_of_mem _ mem))
    simp only [run, atHead, tail]
  | visit x h call next ih =>
    have tail := ih agree
    simp only [run, tail]

/-- The complete public read log uniquely replays this fixed trace. -/
theorem replay_run (T : Trace Tape O) (H : Bytes → State) :
    run (OracleProgramReplay.oracleOf (run H T).1) T = run H T := by
  apply run_agrees
  intro av mem
  have consistent : ∀ q ∈ (run H T).1, q.2 = H q.1 := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact FS.eval_consistent H (erase T)
  have replay := OracleProgramReplay.eval_oracleOf H
    (Program.ask av.1 (fun v => Program.done v)) (run H T).1 consistent
    (by simpa only [eval, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] using fun a (eq : a = av.1) => eq ▸ List.mem_map.mpr ⟨av,mem,rfl⟩)
  have eq : OracleProgramReplay.oracleOf (run H T).1 av.1 = H av.1 := congrArg Prod.snd replay
  exact eq.trans (consistent av mem).symm

/-- Every source-drawn/received root in every actual invocation. The observer
is fixed once T and the independently supplied source draws are fixed. -/
def produced (T : Trace Tape (Outcome × Bool)) (drawn : DrawsObserver Tape)
    (r : AspisRR.Run) : List State :=
  ((run (OracleProgramReplay.oracleOf r.1) T).2.2.2).flatMap
    (fun v => (drawn v.publicInput v.history v.call).roots)

/-- Exact equality, not an inclusion premise on the observer. -/
theorem produced_at (T : Trace Tape (Outcome × Bool)) (drawn : DrawsObserver Tape)
    (H : Bytes → State) :
    produced T drawn (eval H (erase T)) =
      ((run H T).2.2.2).flatMap (fun v => (drawn v.publicInput v.history v.call).roots) := by
  unfold produced
  rw [← congrArg Prod.fst (run_projection H T), replay_run]

/-- Original RootSplit freshness for this named observer is EXACTLY freshness
against all actual invocation draws, including rejected and cached work. -/
theorem fresh_roots_iff (T : Trace Tape (Outcome × Bool)) (drawn : DrawsObserver Tape)
    (H : Bytes → State) :
    ¬ RootSplit.Reused (produced T drawn) (eval H (erase T)) ↔
      ∀ v ∈ (run H T).2.2.2,
        ∀ root ∈ ParsedAttachment.parsedRoots (run H T).2.1.1.forgery.stored,
          root ∉ (drawn v.publicInput v.history v.call).roots := by
  rw [ParsedClassifierAttachment.fresh_iff, produced_at]
  have output := congrArg Prod.snd (run_projection H T)
  change (run H T).2.1 = (eval H (erase T)).2 at output
  rw [← output]
  simp only [List.mem_flatMap]
  constructor
  · intro fresh v member root parsed drawnRoot
    exact fresh root parsed ⟨v,member,drawnRoot⟩
  · rintro fresh root parsed ⟨v,member,drawnRoot⟩
    exact fresh v member root parsed drawnRoot

#print axioms run_agrees
#print axioms replay_run
#print axioms produced_at
#print axioms fresh_roots_iff
#check @fresh_roots_iff
end AspisRR.Round37
end
