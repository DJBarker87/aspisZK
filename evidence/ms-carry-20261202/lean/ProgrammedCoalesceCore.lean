import HonestCallProgrammedComposition

/-! Coalescing exact pairs changes auxiliary refusal diagnostics only.
The state proof is independent of replay faithfulness or public points. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Q A : Type} [DecidableEq Q]

def step (owner : Nat) (z : Q × A) (s : OracleState Q A) : OracleState Q A :=
  match classify s z.1 with
  | .installed => {s with patches := (z.1,z.2,owner) :: s.patches}
  | _ => s

def Blocked (s : OracleState Q A) (q : Q) : Prop :=
  findReader s.reads q ≠ none ∨ findPatch s.patches q ≠ none

theorem install_cons_state (owner : Nat) (z : Q × A) (zs : Patch Q A) (s : OracleState Q A) :
    (install owner (z :: zs) s).1 = (install owner zs (step owner z s)).1 := by
  cases z; rfl

theorem step_blocked (owner : Nat) (z : Q × A) (s : OracleState Q A)
    (q : Q) (h : Blocked s q) : Blocked (step owner z s) q := by
  unfold step
  cases classify s z.1 with
  | readBefore _ => exact h
  | patchedBefore _ => exact h
  | installed =>
    rcases h with h | h
    · exact Or.inl h
    · apply Or.inr
      by_cases hz : z.1 = q
      · simp only [findPatch,if_pos hz,ne_eq,reduceCtorEq,not_false_eq_true]
      · simpa only [findPatch,if_neg hz] using h

theorem step_self_blocked (owner : Nat) (z : Q × A) (s : OracleState Q A) :
    Blocked (step owner z s) z.1 := by
  unfold step classify
  cases hr : findReader s.reads z.1 with
  | some o => exact Or.inl (by rw [hr]; simp)
  | none =>
    cases hp : findPatch s.patches z.1 with
    | some p => exact Or.inr (by rw [hp]; simp)
    | none => exact Or.inr (by simp [findPatch])

theorem step_of_blocked (owner : Nat) (z : Q × A) (s : OracleState Q A)
    (h : Blocked s z.1) : step owner z s = s := by
  unfold step classify
  cases hr : findReader s.reads z.1 with
  | some o => rfl
  | none =>
    cases hp : findPatch s.patches z.1 with
    | some p => rfl
    | none => exact False.elim (h.elim (fun h => h hr) (fun h => h hp))

variable [DecidableEq A]
/-- Removing a repeated pair later in the list cannot change the installed
state, even when it was already blocked before this programming operation. -/
theorem install_filter_blocked (owner : Nat) (z : Q × A) (zs : Patch Q A)
    (s : OracleState Q A) (h : Blocked s z.1) :
    (install owner (zs.filter (fun w => !w == z)) s).1 = (install owner zs s).1 := by
  induction zs generalizing s with
  | nil => rfl
  | cons w ws ih =>
    by_cases eq : w = z
    · subst w
      simp only [List.filter_cons,beq_self_eq_true,Bool.not_true,cond_false,
        install_cons_state,step_of_blocked owner z s h]
      exact ih s h
    · have ne : (w == z) = false := beq_eq_false_iff_ne.mpr eq
      simp only [List.filter_cons,ne,Bool.not_false,cond_true,install_cons_state]
      exact ih _ (step_blocked owner w s z.1 h)

/-- Exact final oracle state, for arbitrary lists including conflicting
answers. eraseDups retains first occurrence order. -/
theorem install_eraseDups (owner : Nat) (zs : Patch Q A) (s : OracleState Q A) :
    (install owner zs.eraseDups s).1 = (install owner zs s).1 := by
  cases zs with
  | nil => rfl
  | cons z zs =>
    rw [List.eraseDups_cons,install_cons_state,install_cons_state]
    rw [install_eraseDups owner (zs.filter (fun w => !w == z))]
    exact install_filter_blocked owner z zs _ (step_self_blocked owner z s)
termination_by zs.length
decreasing_by
  have h := List.length_filter_le (fun w => !w == z) zs
  simp only [List.length_cons]
  omega

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.install_cons_state
#print axioms HonestCall.RevPublic.step_blocked
#print axioms HonestCall.RevPublic.step_self_blocked
#print axioms HonestCall.RevPublic.step_of_blocked
#print axioms HonestCall.RevPublic.install_filter_blocked
#print axioms HonestCall.RevPublic.install_eraseDups
