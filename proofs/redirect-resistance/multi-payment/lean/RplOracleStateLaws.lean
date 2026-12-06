import RplSwapInterface
import ProgrammedInstallFootprint

/-! State laws needed when replacing tree patches by reads. These apply to
arbitrary starting states and do not assume successful patch installation. -/
namespace ManySpend.Rpl
open HonestCall HonestCall.Rev2 HonestCall.RevPublic AspisRR.RealSwap
set_option autoImplicit false
variable {Q A : Type} [DecidableEq Q]

theorem free_step (owner : Nat) (e : Q × A) (s : OracleState Q A) (q : Q) :
    Free (step owner e s) q ↔ Free s q ∧ q ≠ e.1 := by
  by_cases he : q = e.1
  · subst q
    cases hr : findReader s.reads e.1 with
    | some o => simp [step, classify, hr, Free]
    | none =>
      cases hp : findPatch s.patches e.1 with
      | some p => simp [step, classify, hr, hp, Free]
      | none => simp [step, classify, hr, hp, Free, findPatch]
  · cases hc : classify s e.1 <;>
      simp [step, hc, Free, findPatch, Ne.symm he, he]

theorem free_install (owner : Nat) (points : Patch Q A) (s : OracleState Q A) (q : Q) :
    Free (install owner points s).1 q ↔ Free s q ∧ q ∉ points.map Prod.fst := by
  induction points generalizing s with
  | nil => simp [install]
  | cons e rest ih =>
    rw [install_cons_state, ih, free_step]
    simp only [List.map_cons, List.mem_cons, not_or]
    tauto

theorem free_after_read (s : OracleState Q A) (p q : Q) (o : Origin) :
    Free {s with reads := (p,o)::s.reads} q ↔ Free s q ∧ q ≠ p := by
  by_cases h : p = q
  · subst q
    simp [Free,findReader]
  · simp [Free,findReader,h,Ne.symm h]

theorem effective_step_noop (owner : Nat) (e : Q × A) (s : OracleState Q A)
    (H : Q → A) (agrees : e.2 = effective s.patches H e.1) :
    effective (step owner e s).patches H = effective s.patches H := by
  cases hc : classify s e.1 with
  | installed =>
    funext q
    change effective (step owner e s).patches H q = _
    simp only [step,hc]
    by_cases he : e.1 = q
    · subst q
      simp only [effective,findPatch,if_pos rfl]
      exact agrees
    · simp only [effective,findPatch,if_neg he]
  | readBefore o => simp only [step,hc]
  | patchedBefore k => simp only [step,hc]

/-- Programming answers already supplied by the effective oracle changes no
answer, including when a proposed entry is refused or duplicated. -/
theorem effective_install_noop (owner : Nat) (points : Patch Q A) (s : OracleState Q A)
    (H : Q → A) (agrees : ∀ e ∈ points, e.2 = effective s.patches H e.1) :
    effective (install owner points s).1.patches H = effective s.patches H := by
  induction points generalizing s with
  | nil => rfl
  | cons e rest ih =>
    have hs := effective_step_noop owner e s H (agrees e List.mem_cons_self)
    rw [install_cons_state]
    exact (ih (step owner e s) (fun z hz => by
      rw [hs]
      exact agrees z (List.mem_cons_of_mem _ hz))).trans hs

end ManySpend.Rpl
#print axioms ManySpend.Rpl.free_step
#print axioms ManySpend.Rpl.free_install
#print axioms ManySpend.Rpl.free_after_read
#print axioms ManySpend.Rpl.effective_step_noop
#print axioms ManySpend.Rpl.effective_install_noop
