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

theorem stopping_cell (v : Sample) :
    Cell actualSelect (fun _ => 0) v ↔ v = fun _ => 0 := by
  constructor
  · intro h
    have h0 : v 0 = 0 := by
      by_contra ne
      have mem : (0 : Fin 3) ∈ actualSelect v := by
        rw [h.1]; simp [actualSelect,stopSelect]
      by_cases q : v 0 = 1 <;> simp [actualSelect,continueSelect,ne,q] at mem
    funext j; fin_cases j
    · exact h0
    · exact h.2 1 (by simp [actualSelect,stopSelect])
    · exact h.2 2 (by simp [actualSelect,stopSelect])
  · intro h; subst v; exact (cell_equivalence actualSelect).refl _

/-- A concrete refutation of the full-product law for the actual selector.
Its stopping cell has mass 1/64. The selected t equals 1 with conditional
mass zero, whereas a uniform selected coordinate would give 1/4. -/
theorem stopping_cell_masses :
    mean (fun v : Sample => if Cell actualSelect (fun _ => 0) v then (1:ℚ) else 0) = 1/64 ∧
    mean (fun v : Sample => if Cell actualSelect (fun _ => 0) v ∧ v 0 = 1 then (1:ℚ) else 0) = 0 ∧
    ¬((0:ℚ)/(1/64) = 1/4) := by
  have eq (v : Sample) : (v = fun _ => 0) ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    constructor
    · intro h; simp [h]
    · intro h; funext j; fin_cases j
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  refine ⟨?_,?_,by norm_num⟩
  · simp only [stopping_cell,eq]
    rw [AspisGeneric.mean_vector_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    conv_lhs => arg 1; ext a; rw [AspisGeneric.mean_vector_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    conv_lhs => arg 1; ext a; arg 1; ext b; rw [AspisGeneric.mean_vector_succ]
    simp only [Fin.cons_zero,mean_const]
    norm_num [mean,Fin.sum_univ_succ]
  · have off (v : Sample) : ¬(Cell actualSelect (fun _ => 0) v ∧ v 0 = 1) := by
      rintro ⟨h,eq⟩
      have hz := congrFun ((stopping_cell v).mp h) 0
      rw [hz] at eq
      norm_num at eq
    simp only [off,ite_false,mean_const]

#print axioms switch_not_stable
#print axioms stop_stable
#print axioms continue_stable
#print axioms class_extensions
#print axioms switch_masses
#print axioms stopping_cell
#print axioms stopping_cell_masses
end AspisRR.Round150.SelectionEvidence
