import AspisAbsField

/-! Named accumulator interfaces requested from P0-ABS and discharged by
AspisFinalPublicDots.lean. These Prop definitions are not axioms or theorem
hypotheses. No result in this round assumes them. The bounded raw-state predicates contain inequalities,
not the source-to-model conclusions. -/
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

noncomputable def finalAbsDot (d : canonical.Dot) : QM31Exact :=
  ⟨⟨((d.sums.val[0]'(by simp)).val : M31Exact),
      ((d.sums.val[1]'(by simp)).val : M31Exact)⟩,
   ⟨((d.sums.val[2]'(by simp)).val : M31Exact),
      ((d.sums.val[3]'(by simp)).val : M31Exact)⟩⟩

noncomputable def finalAbsEDot (d : EbyKDot) : AspisWideTower.WideExact :=
  ⟨finalAbsDot d.c0,finalAbsDot d.c1⟩

def finalDotBound (d : canonical.Dot) (n : Nat) : Prop :=
  ∀ j : Fin 4, (d.sums.val[j.val]'(by simp)).val ≤ n*2^34

def finalEDotBound (d : EbyKDot) : Prop :=
  d.count.val ≤ 4096 ∧ finalDotBound d.c0 d.count.val ∧ finalDotBound d.c1 d.count.val

def finalKDotBound (d : KbyKDot) : Prop :=
  d.count.val ≤ 4096 ∧ finalDotBound d.dot d.count.val

/-- At most 64 pushes are needed by final_message_at; 22 by second_fold.
This generic request permits all states satisfying the explicit raw bounds. -/
def P0ABSFact_EbyKDot_push : Prop :=
  ∀ (d : EbyKDot) (x : aspis_core.field.wide_exact.WideExact)
    (k : aspis_core.field.QM31),
    finalEDotBound d → d.count.val < 4096 → CanonE x → CanonQM31 k →
    ∃ d', EbyKDot.push d x k = Result.ok (.Ok (),d') ∧
      d'.count.val = d.count.val+1 ∧ finalEDotBound d' ∧
      finalAbsEDot d' = finalAbsEDot d + absE x *
        algebraMap QM31Exact AspisWideTower.WideExact (absQM31 k)

def P0ABSFact_EbyKDot_finish : Prop :=
  ∀ d : EbyKDot, finalEDotBound d →
    ∃ z, EbyKDot.finish d = Result.ok z ∧ CanonE z ∧ absE z = finalAbsEDot d

def P0ABSFact_KbyKDot_push : Prop :=
  ∀ (d : KbyKDot) (x y : aspis_core.field.QM31),
    finalKDotBound d → d.count.val < 4096 → CanonQM31 x → CanonQM31 y →
    ∃ d', KbyKDot.push d x y = Result.ok (.Ok (),d') ∧
      d'.count.val = d.count.val+1 ∧ finalKDotBound d' ∧
      finalAbsDot d'.dot = finalAbsDot d.dot + absQM31 x*absQM31 y

def P0ABSFact_KbyKDot_finish : Prop :=
  ∀ d : KbyKDot, finalKDotBound d →
    ∃ z, KbyKDot.finish d = Result.ok z ∧ CanonQM31 z ∧ absQM31 z = finalAbsDot d.dot

end AspisRefine
