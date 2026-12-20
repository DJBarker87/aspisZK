import E2EHarvestRounds

set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)

abbrev Next (S : Type) := S → Program Bytes State (EntryContext × (Bool → S))
variable {S : Type} (next : Next S)

/-- Reconstruct the state from past *own* queries and feedback only. -/
def past (start : S) : List (EntryContext × Bool) → Program Bytes State S
  | [] => .done start
  | (_,b) :: tail => bind (next start) fun a => past (a.2 b) tail

def adversary (start : S) : Adversary Bytes State EntryContext :=
  fun own hist =>
    let s := (replayTape (past next start hist) own).getD start
    bind (next s) fun a => .done a.1

private theorem snoc (H : Bytes → State) (start : S)
    (hist : List (EntryContext × Bool)) (c : EntryContext) (b : Bool) :
    let s := eval H (past next start hist)
    let a := eval H (next s.2)
    eval H (past next start (hist ++ [(c,b)])) = (s.1 ++ a.1, a.2.2 b) := by
  induction hist generalizing start with
  | nil => simp only [List.nil_append, past, eval_bind, eval, List.append_nil]
  | cons h hs ih =>
    cases h
    simp only [List.cons_append, past, eval_bind, ih, List.append_assoc]

private theorem now (H : Bytes → State) (start s : S) (own : ShaHistory)
    (hist : List (EntryContext × Bool)) (ok : eval H (past next start hist) = (own,s)) :
    eval H (adversary next start own hist) =
      ((eval H (next s)).1, (eval H (next s)).2.1) := by
  have tape := replayTape_eval (past next start hist) H
  rw [ok] at tape
  simp only [adversary, tape, Option.getD_some, eval_bind, eval, List.append_nil]

def play (H : Bytes → State) (reply : EntryContext → Bool) (model : Model) :
    Nat → S → ShaHistory → Tape × Nat
  | 0, _, _ => ([],0)
  | n+1, s, full =>
    let a := eval H (next s)
    let b := reply a.2.1
    let log := full ++ a.1 ++ (eval H (model a.2.1)).1
    let tail := play H reply model n (a.2.2 b) log
    (⟨a.2.1,b,log⟩ :: tail.1, a.1.length + tail.2)

theorem play_exact (H : Bytes → State) (model : Model) (reply : EntryContext → Bool)
    (start : S) (n : Nat) (s : S) (own full : ShaHistory)
    (hist : List (EntryContext × Bool)) (ok : eval H (past next start hist) = (own,s)) :
    shadow model reply (adversary next start) H n own full hist =
      (play next H reply model n s full).1 := by
  induction n generalizing s own full hist with
  | zero => rfl
  | succ n ih =>
    rw [shadow, now next H start s own hist ok, play]
    congr 1
    apply ih
    have h := snoc next H start hist (eval H (next s)).2.1 (reply (eval H (next s)).2.1)
    rw [ok] at h
    exact h

theorem cost_exact (H : Bytes → State) (V : Model) (start : S) (n : Nat)
    (s : S) (own full : ShaHistory) (hist : List (EntryContext × Bool))
    (ok : eval H (past next start hist) = (own,s)) :
    ownReads V id (adversary next start) H n own hist =
      (play next H (fun c => (eval H (V c)).2) V n s full).2 := by
  induction n generalizing s own full hist with
  | zero => rfl
  | succ n ih =>
    rw [ownReads, now next H start s own hist ok, play]
    congr 1
    apply ih
    have h := snoc next H start hist (eval H (next s)).2.1 (eval H (V (eval H (next s)).2.1)).2
    rw [ok] at h
    exact h

#print axioms play_exact
#print axioms cost_exact
end AspisE2E.Interactive
