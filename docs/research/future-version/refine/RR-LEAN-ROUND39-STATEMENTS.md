# Round 39 full statements and proofs

Model/interface witnesses only; no independently source-fixed RR observer is instantiated. See the Round 39 append to RR-LEAN-ROUND21.md for the full hypothesis audit and limits.

```lean
import AspisRR38ObserverComparison

/-! Interface underdetermination witness, not a source instrumenter.
No fixed client observer is selected by the current game definitions.
These data examples must never be used as instances of client conformance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round39
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Data witnesses for the free source interface, with no source claim. -/
def sourceData (roots : List State) : SourceCall :=
  ⟨[], ⟨[], roots, ⟨[], []⟩⟩, [], [], [], [], ∅, ∅, ∅, none, ∅, fun _ => none⟩

def sourceChoice {Tape : Type} (roots : List State) : SourceObserver Tape :=
  fun _ _ _ => sourceData roots

def drawsChoice {Tape : Type} (roots : List State) : DrawsObserver Tape :=
  fun _ _ _ => (sourceData roots).draws

/-- Equality-based admissibility accepts every root list when source is free.
This diagnoses the interface; it does not discharge source admissibility. -/
theorem choices_pass {Tape : Type} (roots : List State) :
    DrawsAdmissible (sourceChoice (Tape := Tape) roots) (drawsChoice roots) := rfl

/-- For ONE fixed nonempty source, the erasing observer is rejected.
Thus the defect is the absent source instance, not equality itself. -/
theorem erasing_choice_fails {Tape : Type} (root : State)
    (x : Public) (h : AspisRR.History) (call : JointCall Tape) :
    ¬ DrawsAdmissible (sourceChoice [root]) (drawsChoice (Tape := Tape) []) := by
  intro eq
  have same := congrArg (fun d : AspisRR.ReadScope.Draws => d.roots)
    (congrFun (congrFun (congrFun eq x) h) call)
  change [] = [root] at same
  have lengths := congrArg List.length same
  simp only [List.length_nil, List.length_cons] at lengths
  omega

/-- Same erased execution, different root lists, even with both draw
observers passing the current admissibility definition for their source data. -/
theorem same_execution_different_observers {Tape : Type}
    (root : State) (x : Public) (h : AspisRR.History) (call : JointCall Tape)
    (out : Outcome × Bool) (H : Bytes → State) :
    let bare : Trace Tape (Outcome × Bool) := .done out
    let visited : Trace Tape (Outcome × Bool) := .visit x h call bare
    erase visited = erase bare ∧
      Round37.produced visited (drawsChoice [root]) (eval H (erase visited)) = [root] ∧
      Round37.produced visited (drawsChoice []) (eval H (erase visited)) = [] := by
  intro bare visited
  refine ⟨rfl, ?_, ?_⟩ <;>
    rw [Round37.produced_at] <;>
    simp only [visited, bare, run, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, drawsChoice, sourceData]

/-- Whole parsed/unparsed domain: the gap for these two admissible DATA
choices is exactly reuse of the selected root. No parsing premise. -/
theorem gap_exact {Tape : Type} (root : State)
    (x : Public) (h : AspisRR.History) (call : JointCall Tape)
    (out : Outcome × Bool) (H : Bytes → State) :
    let T : Trace Tape (Outcome × Bool) := .visit x h call (.done out)
    Round38.ObserverGap (Round37.produced T (drawsChoice [root]))
      (Round37.produced T (drawsChoice [])) (eval H (erase T)) ↔
      ∃ p, AspisOneTx.parseSummed out.1.forgery.stored = some p ∧
        ∃ k < 3, OraclePortBatchDraft.committedRoot p k = root := by
  intro T
  have values := same_execution_different_observers root x h call out H
  unfold Round38.ObserverGap RootSplit.Reused
  rw [values.2.1, values.2.2]
  simp only [T, erase, eval, List.mem_singleton, List.not_mem_nil, and_false,
    exists_false, not_false_eq_true, and_true]

/-- Explicit nonempty gap on the model's parsed domain. This is a witness
family to insufficiency of the interface, not a reachable source-game claim. -/
theorem parsed_gap_witness {Tape : Type}
    (x : Public) (h : AspisRR.History) (call : JointCall Tape)
    (out : Outcome × Bool) (H : Bytes → State) (p : OraclePortCompactDraft.Parsed)
    (parsed : AspisOneTx.parseSummed out.1.forgery.stored = some p) :
    let root := OraclePortBatchDraft.committedRoot p 0
    let T : Trace Tape (Outcome × Bool) := .visit x h call (.done out)
    Round38.ObserverGap (Round37.produced T (drawsChoice [root]))
      (Round37.produced T (drawsChoice [])) (eval H (erase T)) := by
  exact (gap_exact _ x h call out H).mpr ⟨p, parsed, 0, by omega, rfl⟩

#print axioms choices_pass
#print axioms erasing_choice_fails
#print axioms same_execution_different_observers
#print axioms gap_exact
#print axioms parsed_gap_witness
#check @choices_pass
#check @erasing_choice_fails
#check @same_execution_different_observers
#check @gap_exact
#check @parsed_gap_witness
end AspisRR.Round39
end
```
