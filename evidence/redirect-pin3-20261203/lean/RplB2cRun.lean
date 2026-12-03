import RplGrammar

/-! Exact execution receipts for the existing readTasks, with occurrences kept.
K is the effective oracle during the read-only part of this call. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.Rpl.B2c
open HonestCall ManySpend.TraceFold
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

abbrev Receipt := Task × Bytes × State

def execute (K : Bytes → State) : List Task → TreeReader → TreeReader × List Receipt
  | [], tr => (tr, [])
  | task :: rest, tr =>
    let a := task.address tr
    let z := execute K rest (setLabel tr task.target (K a))
    (z.1, (task,a,K a) :: z.2)

theorem execute_reader (K : Bytes → State) (tasks : List Task) (tr : TreeReader) :
    evalProgram K (readTasks tasks tr) = (execute K tasks tr).1 := by
  induction tasks generalizing tr with
  | nil => rfl
  | cons task rest ih => exact ih _

theorem execute_consistent (K : Bytes → State) (tasks : List Task) (tr : TreeReader) :
    ∀ e ∈ (execute K tasks tr).2, e.2.2 = K e.2.1 := by
  induction tasks generalizing tr with
  | nil => intro e he; cases he
  | cons task rest ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact ih _ e he

theorem execute_task_mem (K : Bytes → State) (tasks : List Task) (tr : TreeReader) :
    ∀ e ∈ (execute K tasks tr).2, e.1 ∈ tasks := by
  induction tasks generalizing tr with
  | nil => intro e he; cases he
  | cons task rest ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ e he)

theorem execute_untouched (K : Bytes → State) (tasks : List Task) (tr : TreeReader)
    (s : Slot) (unused : ∀ task ∈ tasks, task.target ≠ s) :
    (execute K tasks tr).1 s.1 s.2 = tr s.1 s.2 := by
  induction tasks generalizing tr with
  | nil => rfl
  | cons task rest ih =>
    change (execute K rest (setLabel tr task.target (K (task.address tr)))).1 s.1 s.2 = _
    rw [ih _ (fun t ht => unused t (List.mem_cons_of_mem _ ht))]
    exact if_neg (Ne.symm (unused task List.mem_cons_self))

/-- The last write to a slot has an actual receipt, even with duplicate tasks. -/
theorem execute_written (K : Bytes → State) (tasks : List Task) (tr : TreeReader)
    (s : Slot) (used : ∃ task ∈ tasks, task.target = s) :
    ∃ e ∈ (execute K tasks tr).2,
      e.1.target = s ∧ e.2.2 = (execute K tasks tr).1 s.1 s.2 := by
  induction tasks generalizing tr with
  | nil => obtain ⟨t,ht,_⟩ := used; cases ht
  | cons task rest ih =>
    by_cases later : ∃ t ∈ rest, t.target = s
    · obtain ⟨e,he,hs,hv⟩ := ih _ later
      exact ⟨e,List.mem_cons_of_mem _ he,hs,hv⟩
    · have target : task.target = s := by
        obtain ⟨t,ht,hs⟩ := used
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hs
        · exact False.elim (later ⟨t,ht,hs⟩)
      refine ⟨(task,task.address tr,K (task.address tr)),List.mem_cons_self,target,?_⟩
      dsimp only [execute]
      rw [execute_untouched K rest _ s (by
        intro t ht eq; exact later ⟨t,ht,eq⟩)]
      simp only [setLabel, target, Prod.eta, ite_true]

/-- Actual reads of one chosen task class, without deduplication or recomputation. -/
def logFor (belongs : Task → Bool) (K : Bytes → State) (tasks : List Task)
    (tr : TreeReader) : List (Bytes × State) :=
  ((execute K tasks tr).2.filter (fun e => belongs e.1)).map Prod.snd

theorem logFor_consistent (belongs : Task → Bool) (K : Bytes → State)
    (tasks : List Task) (tr : TreeReader) :
    ∀ av ∈ logFor belongs K tasks tr, av.2 = K av.1 := by
  intro av hav
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hav
  exact execute_consistent K tasks tr e (List.mem_filter.mp he).1

end ManySpend.Rpl.B2c
#print axioms ManySpend.Rpl.B2c.execute_reader
#print axioms ManySpend.Rpl.B2c.execute_consistent
#print axioms ManySpend.Rpl.B2c.execute_task_mem
#print axioms ManySpend.Rpl.B2c.execute_untouched
#print axioms ManySpend.Rpl.B2c.execute_written
#print axioms ManySpend.Rpl.B2c.logFor_consistent
