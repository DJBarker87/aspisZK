import AspisRR149Addressing
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round149.Violators
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 8
def S (_ : Unit) : Prop := False
def twice (_ : Unit → A) : Round146.Code Unit A Unit :=
  .ask .renew () (fun _ => .ask .renew () (fun _ => .done ()))
def once (_ : Unit → A) : Round146.Code Unit A Unit :=
  .ask .renew () (fun _ => .done ())
def noPre : Program Unit A Unit := .done ()
def certainPre : Program Unit A Unit := .ask () (fun _ => .done ())

theorem alias_certain (c : Unit → A) (H : Unit → A) (u : Fin 2 → A) :
    Round146.Alias S H (Round141.extend 0 u) (twice c) := by
  simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,Round146.lower,twice,S,put]

theorem pre_certain (c : Unit → A) (H : Unit → A) (u : Fin 1 → A) :
    Round146.PreAny (Round139.cache (eval H certainPre).1) S H
      (Round141.extend 0 u) (once c) := by
  simp [Round146.PreAny,Round146.Core.PreAny,Round146.Core.event,Round146.lower,
    once,certainPre,eval,Round139.cache,S,put]

theorem alias_mass : mass (fun x : Space Unit A Unit A 2 =>
    Round146.Alias S x.2.1 (Round141.extend 0 x.2.2) (twice x.1)) = 1 := by
  simp only [mass,alias_certain,ite_true,mean_const]
theorem pre_mass : mass (fun x : Space Unit A Unit A 1 =>
    Round146.PreAny (Round139.cache (eval x.2.1 certainPre).1) S x.2.1
      (Round141.extend 0 x.2.2) (once x.1)) = 1 := by
  simp only [mass,pre_certain,ite_true,mean_const]

/-- No single collidable-pair certificate exists, regardless of its target. -/
theorem alias_rejected (g : Unit → AnswerGraph Unit A Unit A 2) :
    ¬Addressing S (0:A) noPre twice g (Fin.elim0 : Fin 0 → _)
      (Fin.elim0 : Fin 0 → _) (Fin.elim0 : Fin 0 → _) := by
  intro h
  have b := bad_bound S (0:A) noPre twice g (Fin.elim0 : Fin 0 → _)
    (Fin.elim0 : Fin 0 → _) (Fin.elim0 : Fin 0 → _) h
  have all (x : Space Unit A Unit A 2) : Round146.Bad S x.2.1
      (Round141.extend 0 x.2.2) noPre (twice x.1) := Or.inl (alias_certain _ _ _)
  have all' (c : Unit → A) (H : Unit → A) (u) := all (c,H,u)
  norm_num [mass,all',mean_const] at b

/-- No single prefix-incidence certificate exists for the certain hit. -/
theorem pre_rejected (g : Unit → AnswerGraph Unit A Unit A 1) :
    ¬Addressing S (0:A) certainPre once (Fin.elim0 : Fin 0 → _) g
      (Fin.elim0 : Fin 0 → _) (Fin.elim0 : Fin 0 → _) := by
  intro h
  have b := bad_bound S (0:A) certainPre once (Fin.elim0 : Fin 0 → _) g
    (Fin.elim0 : Fin 0 → _) (Fin.elim0 : Fin 0 → _) h
  have all (x : Space Unit A Unit A 1) : Round146.Bad S x.2.1
      (Round141.extend 0 x.2.2) certainPre (once x.1) := Or.inr (pre_certain _ _ _)
  have all' (c : Unit → A) (H : Unit → A) (u) := all (c,H,u)
  norm_num [mass,all',mean_const] at b

/-- A previously read value can determine both sides of an address equality.
The naive equation a=a has mass one and fails the erased-target check. -/
theorem feedback_target_rejected : ¬Erased (0 : Fin 1) (fun u : Fin 1 → A => u 0) := by
  intro h
  have e := h (fun _ => 0) 1
  norm_num at e

def diagonal (z : A) : Fin 2 → A := fun _ => z
def dependentProgram (c : Fin 2 → A) : Round146.Code A A Unit :=
  .ask .renew (c 0) (fun _ => .ask .renew (c 1) (fun _ => .done ()))

theorem diagonal_alias (z : A) (H : A → A) (u : Nat → A) :
    Round146.Alias (fun _ => False) H u (dependentProgram (diagonal z)) := by
  simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,Round146.lower,
    dependentProgram,diagonal,put]

/-- Each diagonal coordinate is marginally uniform, but the designated one is
fully determined by the other. Replacing product sampling by this law fails. -/
theorem dependence_masses :
    (∀ j : Fin 2, ∀ a : A, mean (fun z : A => if diagonal z j = a then (1:ℚ) else 0) = 1/8) ∧
    mean (fun z : A => if Round146.Alias (fun _ : A => False) (fun _ => (0:A))
      (fun _ => (0:A)) (dependentProgram (diagonal z)) then (1:ℚ) else 0) = 1 ∧
    ¬((1:ℚ) ≤ 1/8) := by
  refine ⟨?_,?_,by norm_num⟩
  · intro j a; fin_cases a <;> norm_num [diagonal,mean,Fin.sum_univ_succ]
  · simp only [diagonal_alias,ite_true,mean_const]

theorem feedback_mass :
    mean (fun u : Fin 1 → A => if u 0 = u 0 then (1:ℚ) else 0) = 1 ∧
    ¬((1:ℚ) ≤ 1/8) := by
  simp only [ite_true,mean_const]
  norm_num

theorem other_coordinate_erased : Erased (0 : Fin 2) (fun c : Fin 2 → A => c 1) := by
  intro u a
  simp [Function.update_of_ne]

#print axioms feedback_mass
#print axioms other_coordinate_erased

#print axioms alias_certain
#print axioms pre_certain
#print axioms alias_mass
#print axioms pre_mass
#print axioms alias_rejected
#print axioms pre_rejected
#print axioms feedback_target_rejected
#print axioms diagonal_alias
#print axioms dependence_masses
end AspisRR.Round149.Violators
