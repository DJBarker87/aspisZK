import AspisRR150Stable
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round150.SelectionEvidence
open AspisV8R19.OracleResampling StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 4
abbrev Sample := Fin 3 → A
/-- Coordinates: t, s0, s1. Stop at t=0. Otherwise publish t; q=0 when
t=1 and q=1 otherwise. Only s(1-q) remains hidden in the continuing class. -/
def stopSelect (_ : Sample) : Finset (Fin 3) := {0}
def continueSelect (u : Sample) : Finset (Fin 3) := if u 0 = 1 then {2} else {1}
def actualSelect (u : Sample) : Finset (Fin 3) :=
  if u 0 = 0 then stopSelect u else continueSelect u

/-- The requested hidden/revealed switch cannot satisfy strict one-step
stability, even though each class has just ONE hidden coordinate. -/
theorem switch_not_stable : ¬Stable actualSelect := by
  intro h
  have eq := h (fun _ => 0) 0 (by simp [actualSelect,stopSelect]) 1
  have mem : (0 : Fin 3) ∈ actualSelect (Function.update (fun _ => 0) 0 1) := by
    rw [eq]; simp [actualSelect,stopSelect]
  norm_num [actualSelect,continueSelect] at mem

theorem stop_stable : Stable stopSelect := by intro u j hj a; rfl
theorem continue_stable : Stable continueSelect := by
  intro u j hj a
  have ne : (0 : Fin 3) ≠ j := by
    intro eq; subst j
    by_cases h : u 0 = 1 <;> simp [continueSelect,h] at hj
  simp [continueSelect,Function.update_of_ne ne]

/-- Corrected two-tier structural interface: a stable selector EXTENSION
for each named class, then restrict by the class event. The class restriction
is a submeasure, not a new product law. This supports the revealed candidate. -/
theorem class_extensions :
    Stable stopSelect ∧ Stable continueSelect ∧
    (∀ u, actualSelect u = if u 0 = 0 then stopSelect u else continueSelect u) ∧
    (∀ u, (actualSelect u).card = 1) := by
  refine ⟨stop_stable,continue_stable,fun _ => rfl,?_⟩
  intro u
  by_cases h : u 0 = 0 <;> by_cases q : u 0 = 1 <;>
    simp [actualSelect,stopSelect,continueSelect,h,q]

/-- Exact guard masses and an update from a stopping to a continuing run.
This is sampling evidence, not the full program acceptance fixture (v). -/
theorem switch_masses :
    mean (fun u : Sample => if u 0 = 0 then (1:ℚ) else 0) = 1/4 ∧
    mean (fun u : Sample => if u 0 ≠ 0 then (1:ℚ) else 0) = 3/4 ∧
    actualSelect (fun _ => 0) = {0} ∧
    actualSelect (Function.update (fun _ => 0) 0 1) = {2} := by
  refine ⟨?_,?_,by simp [actualSelect,stopSelect],by norm_num [actualSelect,continueSelect]⟩
  all_goals
    rw [AspisGeneric.mean_vector_succ]
    simp only [Fin.cons_zero,mean_const]
    norm_num [mean,Fin.sum_univ_succ]

#print axioms switch_not_stable
#print axioms stop_stable
#print axioms continue_stable
#print axioms class_extensions
#print axioms switch_masses
end AspisRR.Round150.SelectionEvidence
