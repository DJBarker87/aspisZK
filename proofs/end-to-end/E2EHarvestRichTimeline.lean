import E2EHarvestRichDriver
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)

namespace Rich
open AspisE2E.PortH.G1.ReplyCut AspisE2E.HarvestLimit
open AspisE2E.PortH.G1

abbrev Flow (S : Type) := S → Program Bytes State (S ⊕ (EntryContext × (FeedbackSymbol → S)))
variable {S : Type} (flow : Flow S) (pad : EntryContext)

/-- Run through all pre-verifier exits before handing control back to
the campaign verifier. At exhaustion submit only the designated padding. -/
def seek : Nat → S → Program Bytes State (EntryContext × (FeedbackSymbol → Nat × S))
  | 0, s => .done (pad, fun _ => (0,s))
  | n+1, s => bind (flow s) fun a => match a with
    | .inl t => seek n t
    | .inr (c,k) => .done (c, fun b => (n,k b))

def strategy : Next (Nat × S) := fun s => seek flow pad s.1 s.2

def timeline (H : Bytes → State) (reply : EntryContext → FeedbackSymbol) : Nat → S → List Tick
  | 0, _ => []
  | n+1, s =>
    let a := eval H (flow s)
    match a.2 with
    | .inl t => (a.1, none) :: timeline H reply n t
    | .inr (c,k) => (a.1, some c) :: timeline H reply n (k (reply c))

theorem packet_exact (H : Bytes → State) (reply : EntryContext → FeedbackSymbol) (n : Nat) (s : S) :
    let a := eval H (seek flow pad n s)
    let tail := a.2.2 (reply a.2.1)
    packet pad (timeline flow H reply n s) =
      (a.1,a.2.1,timeline flow H reply tail.1 tail.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [seek, eval_bind, timeline]
    generalize eval H (flow s) = q
    rcases q with ⟨log, t | ⟨c,k⟩⟩
    · simp only [packet, ih]
    · simp only [packet, eval, List.append_nil]


def live (n : Nat) (s : S) (w : Nat) := limited (strategy flow pad) (n,s) pad w

theorem live_budget (n : Nat) (s : S) (w : Nat) (H : Bytes → State) (V : Model)
    (label : Labelled.Decorate Bytes State EntryContext FeedbackSymbol) (k : Nat) :
    Labelled.ownReads V label (live flow pad n s w) H k Labelled.History.empty ≤ w :=
  limited_budget _ _ _ _ _ _ _ _ _

theorem shadow_render (start : Nat × S) (w : Nat) (H : Bytes → State)
    (V : Model) (reply : EntryContext → FeedbackSymbol) (bit : FeedbackSymbol → Bool)
    (k n : Nat) (s : S) (h : Labelled.History Bytes State EntryContext FeedbackSymbol)
    (ok : eval H (past (strategy flow pad) start h.feedback) = (h.own,(n,s)))
    (cap : ticksCost (timeline flow H reply n s) ≤ w - h.own.length) :
    (Labelled.shadow V reply bit (limited (strategy flow pad) start pad w) H k h).map
      Labelled.Record.verdict =
      (render pad H (fun c => bit (reply c)) V k (timeline flow H reply n s) h.full).1 := by
  induction k generalizing n s h with
  | zero => rfl
  | succ k ih =>
    let a := eval H (seek flow pad n s)
    let tail := a.2.2 (reply a.2.1)
    have debit := packet_cost pad (timeline flow H reply n s)
    rw [packet_exact] at debit
    change a.1.length + ticksCost (timeline flow H reply tail.1 tail.2) = _ at debit
    have budget : a.1.length ≤ w - h.own.length := (Nat.le_add_right _ _).trans (debit.le.trans cap)
    have got := limited_exact (strategy flow pad) start pad w H (n,s) h.own h.feedback ok budget
    let row : Labelled.Record Bytes State EntryContext FeedbackSymbol :=
      ⟨a.2.1,(bit (reply a.2.1),reply a.2.1),h.full ++ a.1 ++ (eval H (V a.2.1)).1⟩
    let h' := h.append a.1 row
    have past' : eval H (past (strategy flow pad) start h'.feedback) = (h'.own,tail) := by
      have step := snoc (strategy flow pad) H start h.feedback a.2.1 (reply a.2.1)
      rw [ok] at step
      exact step
    have paid : ticksCost (timeline flow H reply tail.1 tail.2) ≤ w - h'.own.length := by
      change _ ≤ w - (h.own ++ a.1).length
      rw [List.length_append]
      omega
    rw [Labelled.shadow,got,render,packet_exact,List.map_cons]
    exact congrArg (List.cons row.verdict) (ih tail.1 tail.2 h' past' paid)

#print axioms live_budget
#print axioms shadow_render
end Rich
end AspisE2E.Interactive
