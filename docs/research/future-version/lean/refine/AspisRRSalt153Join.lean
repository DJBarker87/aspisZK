import AspisRRSalt152Fields

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt153
open AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Finite proof diagnostics on one shared oracle, after a retained prefix. -/
def collect {A : Type} : {r : Nat} →
    (Fin r → Program Bytes State A) → Program Bytes State (Fin r → A)
  | 0, _ => .done Fin.elim0
  | r+1, p => bind (p 0) fun a =>
      bind (collect (fun j : Fin r => p j.succ)) fun rest => .done (Fin.cons a rest)

theorem collect_at {A : Type} (r : Nat) (p : Fin r → Program Bytes State A)
    (H : Bytes → State) :
    (eval H (collect p)).2 = fun j => (eval H (p j)).2 := by
  induction r with
  | zero => funext j; exact Fin.elim0 j
  | succ r ih =>
    simp only [collect,eval_bind,eval,ih]
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

def joined {A B : Type} {r : Nat} (prefix : Program Bytes State B)
    (diagnostics : Fin r → Program Bytes State A) :
    Program Bytes State ((Fin r → A) × B) :=
  bind prefix fun b => bind (collect diagnostics) fun a => .done (a,b)

theorem joined_at {A B : Type} {r : Nat} (prefix : Program Bytes State B)
    (diagnostics : Fin r → Program Bytes State A) (H : Bytes → State) :
    (eval H (joined prefix diagnostics)).2 =
      ((fun k => (eval H (diagnostics k)).2),(eval H prefix).2) := by
  simp only [joined,eval_bind,collect_at,eval]

theorem selected_core {A B : Type} {r : Nat} (prefix : Program Bytes State B)
    (diagnostics : Fin r → Program Bytes State A) (k : Fin r) (H : Bytes → State) :
    ((eval H (joined prefix diagnostics)).2.1 k,
      (eval H (joined prefix diagnostics)).2.2) =
    ((eval H (diagnostics k)).2,(eval H prefix).2) := by
  rw [joined_at]

theorem joined_log {A B : Type} {r : Nat} (prefix : Program Bytes State B)
    (diagnostics : Fin r → Program Bytes State A) (H : Bytes → State) :
    (eval H (joined prefix diagnostics)).1 =
      (eval H prefix).1 ++ (eval H (collect diagnostics)).1 := by
  simp only [joined,eval_bind,eval,List.append_nil]

#print axioms collect_at
#print axioms joined_at
#print axioms selected_core
#print axioms joined_log
end AspisRR.RoundSalt153
end
