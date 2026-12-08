import R2LAttemptCWeightWrite

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Pull Result.ok out of a small source conditional before composing binds. -/
theorem eligible_if_ok {A : Type} (p : Prop) [Decidable p] (a b : A) :
    (if p then (ok a : Result A) else ok b) = ok (if p then a else b) := by
  split <;> rfl

def eligibleTail (t l : Nat) : Bool :=
  let valueUsed := if t<6 then decide (l≤10) else if t=8 then decide (l≤10)
    else if t=12 then decide (l≤10) else if t=14 then decide (l≤10) else false
  let sumUsed := if t=6 then if l<3 then true else if t=7 then decide (l<2) else false
    else if t=7 then decide (l<2) else false
  let occupancyUsed := if t=9 then if l≤10 then true else if t=10 then decide (l<10) else false
    else if t=10 then decide (l<10) else false
  !(if valueUsed then true else if sumUsed then true else occupancyUsed)

def eligibleTailModel (t l : Nat) : Prop :=
  ¬ (((t<6 ∨ t=8 ∨ t=12 ∨ t=14) ∧ l≤10) ∨
    (t=6 ∧ l<3) ∨ (t=7 ∧ l<2) ∨ (t=9 ∧ l≤10) ∨ (t=10 ∧ l<10))

/-- Split the sparse row classes first, keeping lane decisions local. -/
theorem eligible_tail_model (t l : Nat) : eligibleTail t l = decide (eligibleTailModel t l) := by
  by_cases small : t<6
  · have e6 : t≠6 := by omega
    have e7 : t≠7 := by omega
    have e9 : t≠9 := by omega
    have e10 : t≠10 := by omega
    by_cases lane : l≤10 <;> simp [eligibleTail,eligibleTailModel,small,e6,e7,e9,e10,lane]
  · by_cases e6 : t=6
    · subst t;by_cases lane : l<3 <;> simp [eligibleTail,eligibleTailModel,lane]
    · by_cases e7 : t=7
      · subst t;by_cases lane : l<2 <;> simp [eligibleTail,eligibleTailModel,lane]
      · by_cases e8 : t=8
        · subst t;by_cases lane : l≤10 <;> simp [eligibleTail,eligibleTailModel,lane]
        · by_cases e9 : t=9
          · subst t;by_cases lane : l≤10 <;> simp [eligibleTail,eligibleTailModel,lane]
          · by_cases e10 : t=10
            · subst t;by_cases lane : l<10 <;> simp [eligibleTail,eligibleTailModel,lane]
            · by_cases e12 : t=12
              · subst t;by_cases lane : l≤10 <;> simp [eligibleTail,eligibleTailModel,lane]
              · by_cases e14 : t=14
                · subst t;by_cases lane : l≤10 <;> simp [eligibleTail,eligibleTailModel,lane]
                · simp [eligibleTail,eligibleTailModel,small,e6,e7,e8,e9,e10,e12,e14]

/-- Literal monadic tail shape, before any branch distribution. -/
def eligibleTailResult (t l : Nat) : Result Bool := do
  let valueUsed ← if t<6 then ok (decide (l≤10)) else if t=8 then ok (decide (l≤10))
    else if t=12 then ok (decide (l≤10)) else if t=14 then ok (decide (l≤10)) else ok false
  let sumUsed ← if t=6 then if l<3 then ok true else if t=7 then ok (decide (l<2)) else ok false
    else if t=7 then ok (decide (l<2)) else ok false
  let occupancyUsed ← if t=9 then if l≤10 then ok true else if t=10 then ok (decide (l<10)) else ok false
    else if t=10 then ok (decide (l<10)) else ok false
  let used ← if valueUsed then ok true else if sumUsed then ok true else ok occupancyUsed
  ok (!used)

theorem eligible_tail_result (t l : Nat) :
    eligibleTailResult t l = ok (decide (eligibleTailModel t l)) := by
  rw [← eligible_tail_model]
  by_cases small : t<6
  · have e6 : t≠6 := by omega
    have e7 : t≠7 := by omega
    have e9 : t≠9 := by omega
    have e10 : t≠10 := by omega
    by_cases lane : l≤10 <;> simp [eligibleTailResult,eligibleTail,small,e6,e7,e9,e10,lane]
  · by_cases e6 : t=6
    · subst t;by_cases lane : l<3 <;> simp [eligibleTailResult,eligibleTail,lane]
    · by_cases e7 : t=7
      · subst t;by_cases lane : l<2 <;> simp [eligibleTailResult,eligibleTail,lane]
      · by_cases e8 : t=8
        · subst t;by_cases lane : l≤10 <;> simp [eligibleTailResult,eligibleTail,lane]
        · by_cases e9 : t=9
          · subst t;by_cases lane : l≤10 <;> simp [eligibleTailResult,eligibleTail,lane]
          · by_cases e10 : t=10
            · subst t;by_cases lane : l<10 <;> simp [eligibleTailResult,eligibleTail,lane]
            · by_cases e12 : t=12
              · subst t;by_cases lane : l≤10 <;> simp [eligibleTailResult,eligibleTail,lane]
              · by_cases e14 : t=14
                · subst t;by_cases lane : l≤10 <;> simp [eligibleTailResult,eligibleTail,lane]
                · simp [eligibleTailResult,eligibleTail,small,e6,e7,e8,e9,e10,e12,e14]

#print axioms eligible_tail_result
#print axioms eligible_if_ok
#print axioms eligible_tail_model
end PTOP.R2L.C
end
