import RplTree
import RplOrderedSwap
import ProgrammedTraceFold
import Mathlib.Data.List.Dedup

/-! Concrete task dependencies and exact readback for the RP_L tree program.
The coupling processes each distinct task once and the program retains its
original repeated reads. Target coherence, triangular order and freshness
are explicit hypotheses until instantiated at a generated publication. -/
namespace ManySpend.Rpl
open HonestCall ManySpend.TraceFold ManySpend.RplOrdered ManySpend.RplCoupling
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
noncomputable section
open Classical
local instance : DecidableEq Slot := Classical.decEq Slot

abbrev flatReader (tr : TreeReader) : Slot → State := fun s => tr s.1 s.2
abbrev curryReader (tr : Slot → State) : TreeReader := fun b n => tr (b,n)
abbrev taskAddress (a : Task) (tr : Slot → State) : Bytes := a.address (curryReader tr)

def Task.dependencies : Task → List Slot
  | .leaf _ _ _ _ => []
  | .node _ left right => [left, right]

theorem Task.address_agree (a : Task) (tr tr' : Slot → State)
    (agree : ∀ c ∈ a.dependencies, tr c = tr' c) :
    taskAddress a tr = taskAddress a tr' := by
  cases a with
  | leaf s tag payload salt => rfl
  | node s left right =>
    have hl := agree left (by simp [Task.dependencies])
    have hr := agree right (by simp [Task.dependencies])
    simp only [taskAddress, Task.address, curryReader, hl, hr]

/-- No child used in an address is still awaiting restoration. -/
def OrderedTasks : List Task → Prop
  | [] => True
  | a :: rest =>
      (∀ c ∈ a.dependencies, c ∉ (a :: rest).map Task.target) ∧ OrderedTasks rest

theorem orderedTasks_triangular (tasks : List Task) (ordered : OrderedTasks tasks) :
    Triangular Task.target taskAddress tasks := by
  induction tasks with
  | nil => trivial
  | cons a rest ih =>
    refine ⟨?_, ih ordered.2⟩
    intro current original outside
    exact a.address_agree current original (fun c hc => outside c (ordered.1 c hc))

/-- A task's address ignores its own target when its child slots differ. -/
theorem Task.address_setLabel (a : Task) (tr : TreeReader) (answer : State)
    (separate : a.target ∉ a.dependencies) :
    a.address (setLabel tr a.target answer) = a.address tr := by
  change taskAddress a (flatReader (setLabel tr a.target answer)) = taskAddress a (flatReader tr)
  apply Task.address_agree a (flatReader (setLabel tr a.target answer)) (flatReader tr)
  intro c hc
  have hne : c ≠ a.target := fun heq => separate (heq ▸ hc)
  simp [flatReader, setLabel, hne]

theorem setLabel_curry (tr : Slot → State) (slot : Slot) (answer : State) :
    setLabel (curryReader tr) slot answer = curryReader (Function.update tr slot answer) := by
  funext b n
  simp [setLabel, Function.update_apply]

theorem eval_readTasks (H : Bytes → State) (tasks : List Task) (tr : Slot → State) :
    evalProgram H (readTasks tasks (curryReader tr)) =
      curryReader (readback Task.target taskAddress H tasks tr) := by
  induction tasks generalizing tr with
  | nil => rfl
  | cons a rest ih =>
    simp only [readTasks, evalProgram, setLabel_curry, readback]
    exact ih (Function.update tr a.target (H (taskAddress a tr)))

theorem readTasks_reconstruct (H : Bytes → State) (tasks : List Task)
    (original current : Slot → State)
    (ordered : Triangular Task.target taskAddress tasks)
    (outside : AgreesOutside Task.target tasks current original)
    (installed : ∀ a ∈ tasks, H (taskAddress a original) = original a.target) :
    evalProgram H (readTasks tasks (curryReader current)) = curryReader original := by
  rw [eval_readTasks, readback_reconstruct Task.target taskAddress H tasks original current
    ordered outside installed]

/-- Shared slots must represent the same complete task. This is deliberately
not asserted for arbitrary malformed publication records. -/
def TargetCoherent (tasks : List Task) : Prop :=
  ∀ a ∈ tasks, ∀ b ∈ tasks, a.target = b.target → a = b

def taskSwap (blocked : Finset Bytes) (tasks : List Task) :
    (Bytes ⊕ Slot → State) → (Bytes ⊕ Slot → State) :=
  orderedSwap blocked Task.target taskAddress tasks.dedup

theorem taskSwap_preserves_reads (blocked : Finset Bytes) (tasks : List Task)
    (t : Bytes ⊕ Slot → State) (q : Bytes) (hq : q ∈ blocked) :
    oraclePart (taskSwap blocked tasks t) q = oraclePart t q :=
  orderedSwap_preserves_reads blocked Task.target taskAddress tasks.dedup t q hq

/-- Deduplication is only in the coupling. The original program, including
all repeated shared-slot reads, reconstructs the original tree reader. -/
theorem taskSwap_readTasks (blocked : Finset Bytes) (tasks : List Task)
    (t : Bytes ⊕ Slot → State)
    (ordered : Triangular Task.target taskAddress tasks)
    (coherent : TargetCoherent tasks)
    (distinct : (tasks.dedup.map (fun a => taskAddress a (seedPart t))).Nodup)
    (fresh : ∀ a ∈ tasks, taskAddress a (seedPart t) ∉ blocked) :
    evalProgram (oraclePart (taskSwap blocked tasks t))
      (readTasks tasks (curryReader (seedPart (taskSwap blocked tasks t)))) =
        curryReader (seedPart t) := by
  have unique : (tasks.dedup.map Task.target).Nodup := by
    apply (List.nodup_map_iff_inj_on (List.nodup_dedup tasks)).2
    intro a ha b hb h
    exact coherent a (List.mem_dedup.mp ha) b (List.mem_dedup.mp hb) h
  have installed := orderedSwap_install blocked Task.target taskAddress tasks.dedup t
    (ordered.sublist (List.dedup_sublist tasks)) unique distinct
    (fun a ha => fresh a (List.mem_dedup.mp ha))
  apply readTasks_reconstruct _ tasks _ _ ordered
  · intro c hc
    apply reverseApply_outside _ _ _ (orderedStep_seed_other blocked Task.target taskAddress)
      tasks.dedup t c
    intro hm
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
    exact hc (List.mem_map.mpr ⟨a, List.mem_dedup.mp ha, heq⟩)
  · intro a ha
    exact installed a (List.mem_dedup.mpr ha)

/-- Every post-read computation sees the reconstructed reader, including
replacePublication, head frames and topPatches in adapterProgram. -/
theorem taskSwap_readTasks_bind {R : Type} (blocked : Finset Bytes) (tasks : List Task)
    (t : Bytes ⊕ Slot → State)
    (ordered : Triangular Task.target taskAddress tasks)
    (coherent : TargetCoherent tasks)
    (distinct : (tasks.dedup.map (fun a => taskAddress a (seedPart t))).Nodup)
    (fresh : ∀ a ∈ tasks, taskAddress a (seedPart t) ∉ blocked)
    (next : TreeReader → Program Bytes State R) :
    evalProgram (oraclePart (taskSwap blocked tasks t))
      ((readTasks tasks (curryReader (seedPart (taskSwap blocked tasks t)))).bind next) =
    evalProgram (oraclePart (taskSwap blocked tasks t)) (next (curryReader (seedPart t))) := by
  rw [evalProgram_bind, taskSwap_readTasks blocked tasks t ordered coherent distinct fresh]

end
end ManySpend.Rpl
#print axioms ManySpend.Rpl.Task.address_agree
#print axioms ManySpend.Rpl.orderedTasks_triangular
#print axioms ManySpend.Rpl.Task.address_setLabel
#print axioms ManySpend.Rpl.setLabel_curry
#print axioms ManySpend.Rpl.eval_readTasks
#print axioms ManySpend.Rpl.readTasks_reconstruct
#print axioms ManySpend.Rpl.taskSwap_preserves_reads
#print axioms ManySpend.Rpl.taskSwap_readTasks
#print axioms ManySpend.Rpl.taskSwap_readTasks_bind
