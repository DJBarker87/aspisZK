import E2EHarvestInteractiveReceipt
import E2EPortHG1MorningLabelledEmbedding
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

abbrev Next (S : Type) := S → Program Bytes State (EntryContext × (FeedbackSymbol → S))
variable {S : Type} (next : Next S)

/-- Reconstruct the state from past *own* queries and feedback only. -/
def past (start : S) : List (EntryContext × FeedbackSymbol) → Program Bytes State S
  | [] => .done start
  | (_,b) :: tail => bind (next start) fun a => past (a.2 b) tail

def adversary (start : S) : Labelled.Driver Bytes State EntryContext FeedbackSymbol :=
  fun own hist =>
    let s := (replayTape (past next start hist) own).getD start
    bind (next s) fun a => .done a.1

theorem snoc (H : Bytes → State) (start : S)
    (hist : List (EntryContext × FeedbackSymbol)) (c : EntryContext) (b : FeedbackSymbol) :
    let s := eval H (past next start hist)
    let a := eval H (next s.2)
    eval H (past next start (hist ++ [(c,b)])) = (s.1 ++ a.1, a.2.2 b) := by
  induction hist generalizing start with
  | nil => simp only [List.nil_append, past, eval_bind, eval, List.append_nil]
  | cons h hs ih =>
    cases h
    simp only [List.cons_append, past, eval_bind, ih, List.append_assoc]

theorem now (H : Bytes → State) (start s : S) (own : ShaHistory)
    (hist : List (EntryContext × FeedbackSymbol)) (ok : eval H (past next start hist) = (own,s)) :
    eval H (adversary next start own hist) =
      ((eval H (next s)).1, (eval H (next s)).2.1) := by
  have tape := replayTape_eval (past next start hist) H
  rw [ok] at tape
  simp only [adversary, tape, Option.getD_some, eval_bind, eval, List.append_nil]


def limited (start : S) (pad : EntryContext) (w : Nat) :
    Labelled.Driver Bytes State EntryContext FeedbackSymbol := fun own hist =>
  bind (limit (w - own.length) (adversary next start own hist)) fun r => .done (r.getD pad)

theorem limited_budget (start : S) (pad : EntryContext) (w : Nat)
    (H : Bytes → State) (V : Model) (label : Labelled.Decorate Bytes State EntryContext FeedbackSymbol)
    (n : Nat) (h : Labelled.History Bytes State EntryContext FeedbackSymbol) :
    Labelled.ownReads V label (limited next start pad w) H n h ≤ w - h.own.length := by
  induction n generalizing h with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let adv := limited next start pad w
    have cap : (eval H (adv h.own h.feedback)).1.length ≤ w - h.own.length := by
      simp only [adv,limited,eval_bind,eval,List.append_nil]
      exact bounded _ _ _
    rw [Labelled.ownReads]
    apply (Nat.add_le_add_left (ih _) _).trans
    rw [Labelled.eval_modelStep]
    simp only [Labelled.History.append,List.length_append]
    unfold adv at cap
    omega

theorem limited_exact (start : S) (pad : EntryContext) (w : Nat)
    (H : Bytes → State) (s : S) (own : ShaHistory) (hist : List (EntryContext × FeedbackSymbol))
    (ok : eval H (past next start hist) = (own,s))
    (cap : (eval H (next s)).1.length ≤ w - own.length) :
    eval H (limited next start pad w own hist) =
      ((eval H (next s)).1, (eval H (next s)).2.1) := by
  simp only [limited,eval_bind,exact_view,now next H start s own hist ok,
    List.take_of_length_le cap,ite_eq_left cap,Option.getD_some,eval,List.append_nil]

#print axioms limited_budget
#print axioms limited_exact
end Rich
end AspisE2E.Interactive
