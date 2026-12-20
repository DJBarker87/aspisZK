import AspisBlitzRustFinalCoupling
import E2EPortHG1MorningFeedbackAlphabet

set_option autoImplicit false

namespace AspisE2E.PortH.G1.Labelled

open AspisBlitzRustCampW2 AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

abbrev Driver (I A C F : Type) := Log I A → List (C × F) → Program I A C

/-- The model keeps its Boolean verdict in each record. The auxiliary
feedback is a function of the same cumulative charged log. -/
abbrev Decorate (I A C F : Type) := C → Log I A → Bool → F
abbrev Record (I A C F : Type) := Submission I A C (Bool × F)

def Record.verdict {I A C F : Type} (r : Record I A C F) : Submission I A C Bool :=
  ⟨r.context, r.reply.1, r.log⟩

structure History (I A C F : Type) where
  own : Log I A
  full : Log I A
  feedback : List (C × F)

def History.empty {I A C F : Type} : History I A C F := ⟨[], [], []⟩

def History.append {I A C F : Type} (h : History I A C F)
    (own : Log I A) (r : Record I A C F) : History I A C F :=
  ⟨h.own ++ own, r.log, h.feedback ++ [(r.context, r.reply.2)]⟩

variable {I A C F : Type} [DecidableEq I]

/-- Same oracle program for each adversary segment and model verifier.
Decorating replies adds no query, and only the label goes to the driver. -/
def modelStep (V : C → Program I A Bool) (label : Decorate I A C F)
    (adv : Driver I A C F) (h : History I A C F) :
    Program I A (Record I A C F × History I A C F) :=
  bind (OracleProgramRecording.record (adv h.own h.feedback)) fun a =>
  bind (OracleProgramRecording.record (V a.2)) fun v =>
    let log := h.full ++ a.1 ++ v.1
    let row : Record I A C F := ⟨a.2, (v.2, label a.2 log v.2), log⟩
    .done (row, h.append a.1 row)

def simulate (V : C → Program I A Bool) (label : Decorate I A C F)
    (adv : Driver I A C F) : Nat → History I A C F → Program I A (List (Record I A C F))
  | 0, _ => .done []
  | n+1, h =>
    bind (modelStep V label adv h) fun (row, next) =>
    bind (simulate V label adv n next) fun tail => .done (row :: tail)

def shadow (V : C → Program I A Bool) (source : C → F) (bit : F → Bool)
    (adv : Driver I A C F) (H : I → A) : Nat → History I A C F → List (Record I A C F)
  | 0, _ => []
  | n+1, h =>
    let a := eval H (adv h.own h.feedback)
    let v := eval H (V a.2)
    let row : Record I A C F := ⟨a.2, (bit (source a.2), source a.2), h.full ++ a.1 ++ v.1⟩
    row :: shadow V source bit adv H n (h.append a.1 row)

theorem eval_modelStep (V : C → Program I A Bool) (label : Decorate I A C F)
    (adv : Driver I A C F) (H : I → A) (h : History I A C F) :
    let a := eval H (adv h.own h.feedback)
    let v := eval H (V a.2)
    let log := h.full ++ a.1 ++ v.1
    let row : Record I A C F := ⟨a.2, (v.2, label a.2 log v.2), log⟩
    eval H (modelStep V label adv h) = (a.1 ++ v.1, (row, h.append a.1 row)) := by
  simp only [modelStep, eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil]

/-- First divergence is still on the charged model path. The second
case is exactly the case the verdict-only coverage theorem cannot see. -/
theorem first_fork (V : C → Program I A Bool) (label : Decorate I A C F)
    (source : C → F) (bit : F → Bool) (adv : Driver I A C F)
    (H : I → A) (n : Nat) (h : History I A C F) :
    let model := (eval H (simulate V label adv n h)).2
    shadow V source bit adv H n h = model ∨
      ∃ r ∈ model,
        bit (source r.context) ≠ r.reply.1 ∨
        (bit (source r.context) = r.reply.1 ∧ source r.context ≠ r.reply.2) := by
  induction n generalizing h with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [simulate, eval_bind, eval_modelStep]
    dsimp only
    simp only [eval_bind, eval, List.append_nil, shadow]
    let a := eval H (adv h.own h.feedback)
    let v := eval H (V a.2)
    let log := h.full ++ a.1 ++ v.1
    let row : Record I A C F := ⟨a.2, (v.2, label a.2 log v.2), log⟩
    by_cases verdict : bit (source a.2) = v.2
    · by_cases feedback : source a.2 = label a.2 log v.2
      · change _ :: _ = row :: _ ∨ _
        have same : (⟨a.2, (bit (source a.2), source a.2), log⟩ : Record I A C F) = row := by
          rw [verdict, feedback]
        rw [same]
        rcases ih (h.append a.1 row) with equal | ⟨found, mem, gap⟩
        · exact Or.inl (congrArg (List.cons row) equal)
        · exact Or.inr ⟨found, List.mem_cons_of_mem _ mem, gap⟩
      · exact Or.inr ⟨row, List.mem_cons_self, Or.inr ⟨verdict, feedback⟩⟩
    · exact Or.inr ⟨row, List.mem_cons_self, Or.inl verdict⟩

/-- The local condition that lets an existing verdict disagreement bound
transport a rich-history event, with identical verdict-labelled logs. -/
theorem verdict_event_or_fork (V : C → Program I A Bool) (label : Decorate I A C F)
    (source : C → F) (bit : F → Bool) (adv : Driver I A C F)
    (H : I → A) (n : Nat) (h : History I A C F)
    (localLabel : ∀ r ∈ (eval H (simulate V label adv n h)).2,
      bit (source r.context) = r.reply.1 → source r.context = r.reply.2)
    (event : List (Submission I A C Bool) → Prop)
    (hit : event ((shadow V source bit adv H n h).map Record.verdict)) :
    event ((eval H (simulate V label adv n h)).2.map Record.verdict) ∨
      ∃ r ∈ (eval H (simulate V label adv n h)).2, bit (source r.context) ≠ r.reply.1 := by
  rcases first_fork V label source bit adv H n h with same | ⟨row, mem, different⟩
  · rw [same] at hit
    exact Or.inl hit
  · rcases different with verdict | ⟨verdict, reply⟩
    · exact Or.inr ⟨row, mem, verdict⟩
    · exact False.elim (reply (localLabel row mem verdict))

section NegativeExample

open AspisE2E.PortH.G1.ReplyCut

private def negativeSource (c : Fin 3) : FeedbackSymbol :=
  if c = 0 then 2 else 0

private def negativeModel (_ : Fin 3) : Program Unit Unit Bool := .done false

private def negativeLabel (_ : Fin 3) (_ : Log Unit Unit) (_ : Bool) : FeedbackSymbol := 0

private def negativeDriver : Driver Unit Unit (Fin 3) FeedbackSymbol := fun _ history =>
  .done (match history with | [] => 0 | (_, label) :: _ => if label = 2 then 1 else 2)

/-- Same false verdicts can select different second submissions with
no oracle query. This is an experiment counterexample, with no claim
that this abstract pair is reachable in the frozen verifier. -/
theorem negative_labels_change_context_without_verdict_fork :
    let bit := fun f : FeedbackSymbol => decide (f = 1)
    let model := (eval id (simulate negativeModel negativeLabel negativeDriver 2 History.empty))
    let actual := shadow negativeModel negativeSource bit negativeDriver id 2 History.empty
    model.1 = [] ∧ model.2.map (·.context) = [0, 2] ∧ actual.map (·.context) = [0, 1] ∧
      ∀ r ∈ model.2, bit (negativeSource r.context) = r.reply.1 := by
  simp [simulate, modelStep, shadow, negativeModel, negativeSource, negativeLabel,
    negativeDriver, History.empty, History.append, eval_bind, OracleProgramRecording.eval_record, eval]

end NegativeExample

#print axioms eval_modelStep
#print axioms first_fork
#print axioms verdict_event_or_fork
#print axioms negative_labels_change_context_without_verdict_fork
end AspisE2E.PortH.G1.Labelled
