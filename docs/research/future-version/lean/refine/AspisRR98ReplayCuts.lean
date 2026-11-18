import AspisRR98UnmatchedQuery
import AspisRR97PaidTransport

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round98
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Repaired AspisRR.VisitTrace
variable {O : Type}

theorem cuts_run_eq (H K : Bytes → State) (T : Trace SRun O)
    (same : run H T = run K T) (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    Round72.cuts H T log calls = Round72.cuts K T log calls := by
  induction T generalizing log calls with
  | done o => rfl
  | ask origin a next ih =>
    have answer : H a = K a := by
      have heads := congrArg (fun z => z.1.head?) same
      have pair : (a,H a) = (a,K a) := by simpa only [run,List.head?_cons,Option.some.injEq] using heads
      exact congrArg Prod.snd pair
    have rest : run H (next (K a)) = run K (next (K a)) := by
      apply Prod.ext
      · have logs := congrArg (fun z => z.1.tail) same
        simpa only [run,List.tail_cons,answer] using logs
      · apply Prod.ext
        · simpa only [run,answer] using congrArg (fun z => z.2.1) same
        · apply Prod.ext
          · simpa only [run,List.tail_cons,answer] using congrArg (fun z => z.2.2.1.tail) same
          · simpa only [run,answer] using congrArg (fun z => z.2.2.2) same
    simp only [Round72.cuts,answer]
    rw [ih (K a) rest]
  | visit x h c next ih =>
    have rest : run H next = run K next := by
      apply Prod.ext
      · simpa only [run] using congrArg Prod.fst same
      · apply Prod.ext
        · simpa only [run] using congrArg (fun z => z.2.1) same
        · apply Prod.ext
          · simpa only [run] using congrArg (fun z => z.2.2.1) same
          · simpa only [run,List.tail_cons] using congrArg (fun z => z.2.2.2.tail) same
    have logs := congrArg Prod.fst rest
    simp only [Round72.cuts,logs]
    exact ih rest log _

#print axioms cuts_run_eq
end AspisRR.Round98
end
