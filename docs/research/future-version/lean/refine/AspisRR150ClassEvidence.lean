import AspisRR150Guessing
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round150.ClassEvidence
open AspisV8R19.OracleResampling AspisGeneric
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 4
def g (v : Fin 1 → A) : Bool := decide (v 0 < 2)
def choose (l : Bool) (_ : List A) : Option A := some (if l then 0 else 2)

theorem count : (classes g).card = 2 := by
  have eq : classes g = {true,false} := by
    ext l; cases l
    · simp only [classes,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,
        Finset.mem_singleton,Bool.false_eq_true,false_or]
      exact ⟨fun _ => trivial,fun _ => ⟨fun _ => 2,by norm_num [g]⟩⟩
    · simp only [classes,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,
        Finset.mem_singleton,true_or]
      exact ⟨fun _ => trivial,fun _ => ⟨fun _ => 0,by norm_num [g]⟩⟩
  rw [eq]; decide

theorem hit_mass : mean (fun v : Fin 1 → A =>
    if hits (choose (g v)) v 1 = true then (1:ℚ) else 0) = 1/2 := by
  rw [mean_vector_succ]
  change mean (fun a : A => mean (fun _ : Fin 0 → A =>
    if a = (if a < 2 then 0 else 2) then (1:ℚ) else 0)) = 1/2
  simp only [mean_const]
  rw [mean]
  simp only [Fin.sum_univ_succ]
  norm_num

/-- The same mass exceeds the P=1 formula, while the P=2 formula holds.
This is a quantitative counterexample to dropping the class factor. -/
theorem factor_needed :
    (classes g).card = 2 ∧
    mean (fun v : Fin 1 → A => if hits (choose (g v)) v 1 = true then (1:ℚ) else 0) = 1/2 ∧
    ¬((1/2:ℚ) ≤ 1*1/(4-1)) ∧ (1/2:ℚ) ≤ 2*(1*1/(4-1)) ∧
    ¬((classes g).card ≤ 1) := by
  rw [count,hit_mass]
  norm_num

/-- A singleton class has unconditional contribution 1/4 and conditional
hit probability 1. Rare conditioning does affect the posterior. -/
theorem rare_class :
    mean (fun v : Fin 1 → A => if v 0 = 0 then (1:ℚ) else 0) = 1/4 ∧
    mean (fun v : Fin 1 → A => if v 0 = 0 ∧
      hits (fun _ => some (0:A)) v 1 = true then (1:ℚ) else 0) = 1/4 ∧
    (1/4:ℚ)/(1/4) = 1 := by
  have atom : mean (fun v : Fin 1 → A => if v 0 = 0 then (1:ℚ) else 0) = 1/4 := by
    rw [mean_vector_succ]
    norm_num [mean,Fin.sum_univ_succ,mean_const]
  refine ⟨atom,?_,by norm_num⟩
  convert atom using 1
  apply mean_congr; intro v
  simp [hits,past,Fin.exists_fin_succ]

/-- Neither rest-only nor block-only: the guard compares them. -/
def jointClass (x : A) (v : Fin 1 → A) : Bool := decide (v 0 = x)
theorem joint_dependence :
    jointClass 0 (fun _ => 0) ≠ jointClass 1 (fun _ => 0) ∧
    jointClass 0 (fun _ => 0) ≠ jointClass 0 (fun _ => 1) ∧
    (∀ x, (classes (jointClass x)).card ≤ 2) := by
  refine ⟨by norm_num [jointClass],by norm_num [jointClass],?_⟩
  intro x
  exact (Finset.card_le_univ _).trans (by decide)

#print axioms count
#print axioms hit_mass
#print axioms factor_needed
#print axioms rare_class
#print axioms joint_dependence
end AspisRR.Round150.ClassEvidence
