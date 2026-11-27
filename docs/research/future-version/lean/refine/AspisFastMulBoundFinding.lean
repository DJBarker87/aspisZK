import AspisReduceRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- S1 :630 witness: a=e=c=g=P-1, b=f=d=h=0. All eight limbs are canonical. -/
theorem s1_fast_mul_witness_canonical :
    CanonQM31 (⟨⟨2147483646#u32, 0#u32⟩, ⟨2147483646#u32, 0#u32⟩⟩ :
      aspis_core.field.QM31) := by
  unfold CanonQM31 CanonCM31 CanonM31 P
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- The partial fold of cg+PP for this witness is 2^32-1.
Only fixed-width 64-bit arithmetic is evaluated, never an inverse chain. -/
theorem s1_fast_mul_witness_partial :
    mersenneFold ((P-1)*(P-1)+P*P) = 4294967295 := by
  unfold mersenneFold P
  decide

/-- S1 verifier:630/631 (also the shared text on :623--628) incorrectly
claims every c0.a partial sum is below 2^63. This witness refutes that
intermediate bound, not u64 no-wrap or multiplication refinement. -/
theorem s1_verifier_630_lt_two63_false :
    ¬ ((P-1)*(P-1)+P*P+2*mersenneFold ((P-1)*(P-1)+P*P)+3*P < 2^63) := by
  rw [s1_fast_mul_witness_partial]
  unfold P
  omega

/-- The same intermediate is 2^63+2^31 and still fits u64. -/
theorem s1_verifier_630_witness_value :
    (P-1)*(P-1)+P*P+2*mersenneFold ((P-1)*(P-1)+P*P)+3*P =
      9223372039002259456 := by
  rw [s1_fast_mul_witness_partial]
  unfold P
  omega

/-- The same shared S1 text bounds u as though its input were at most
2(P-1)^2. Its actual input includes PP. With c=g=P-1,d=1,h=6,
the claimed upper bound is missed by one. -/
theorem s1_fast_mul_partial_upper_bound_false :
    ¬ (mersenneFold ((P-1)*(P-1)+P*P-6) ≤
      P + (2*(P-1)*(P-1))/2147483648) := by
  unfold mersenneFold P
  decide

/-- Exact small-width arithmetic for the second S1 witness. -/
theorem s1_fast_mul_partial_second_witness :
    mersenneFold ((P-1)*(P-1)+P*P-6) = 6442450936 ∧
      P + (2*(P-1)*(P-1))/2147483648 = 6442450935 := by
  unfold mersenneFold P
  constructor <;> decide

/-- S1 :633--638's displayed numerical upper bound is itself above 2^63.
This does not assert that the actual c0.b accumulator attains that bound. -/
theorem s1_fast_mul_c0b_displayed_bound_false :
    ¬ (2*(P-1)*(P-1)+3*(2^32+P) < 2^63) := by
  unfold P
  omega

/-- Exact value of the displayed c0.b bound, independently of attainability. -/
theorem s1_fast_mul_c0b_displayed_bound_value :
    2*(P-1)*(P-1)+3*(2^32+P) = 9223372039002259461 := by
  unfold P
  omega

#print axioms s1_fast_mul_witness_canonical
#print axioms s1_fast_mul_witness_partial
#print axioms s1_verifier_630_lt_two63_false
#print axioms s1_verifier_630_witness_value
#print axioms s1_fast_mul_partial_upper_bound_false
#print axioms s1_fast_mul_partial_second_witness
#print axioms s1_fast_mul_c0b_displayed_bound_false
#print axioms s1_fast_mul_c0b_displayed_bound_value
end AspisRefine
