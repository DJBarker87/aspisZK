import AspisCanonicalDotRefine

noncomputable section
namespace AspisRefine
attribute [local instance] Classical.propDecidable
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

/-- The checked boundary rejects exactly a noncanonical field representation. -/
theorem pairing_checked_q (x : aspis_core.field.QM31) :
    checked_q x = Result.ok (if CanonQM31 x then core.result.Result.Ok (qLimbs x)
      else core.result.Result.Err ()) := by
  by_cases ha : x.c0.a.val < P <;> by_cases hb : x.c0.b.val < P <;>
    by_cases hc : x.c1.a.val < P <;> by_cases hd : x.c1.b.val < P <;>
    simp [checked_q, limbs_of, canonical.Q.from_limbs, pairing_P_eq,
      qLimbs, CanonQM31, CanonCM31, CanonM31, UScalar.lt_equiv,
      emitted_P_val, P, ha,hb,hc,hd] at *

theorem pairing_qm31_of (x : aspis_core.field.QM31) :
    qm31_of (qLimbs x) = Result.ok x := by
  cases x with | mk c0 c1 =>
    cases c0; cases c1
    simp [qm31_of, canonical.Q.limbs,qLimbs]

/-- Full accumulators reject before reading either operand, leaving state intact. -/
theorem pairing_kdot_full (s : KbyKDot) (x y : aspis_core.field.QM31)
    (h : 4096 ≤ s.count.val) :
    KbyKDot.push s x y = Result.ok (core.result.Result.Err (),s) := by
  simp [KbyKDot.push,MAX_TERMS,UScalar.le_equiv,h]

theorem pairing_edot_full (s : EbyKDot) (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.QM31) (h : 4096 ≤ s.count.val) :
    EbyKDot.push s x y = Result.ok (core.result.Result.Err (),s) := by
  simp [EbyKDot.push,MAX_TERMS,UScalar.le_equiv,h]

#print axioms pairing_checked_q
#print axioms pairing_qm31_of
#print axioms pairing_kdot_full
#print axioms pairing_edot_full
end AspisRefine
