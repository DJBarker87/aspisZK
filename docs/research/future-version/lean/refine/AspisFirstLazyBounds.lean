import AspisReduceRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- The four nonnegative expressions of base_query, before its single fold. -/
def firstSignedNat (a b c d : Nat) (k : Fin 4) : Nat :=
  let u := a+b
  let w := c+d
  let x := a+2147483647-b
  let y := d+2147483647-c
  match k.val with
  | 0 => u+w | 1 => x+y | 2 => u+2*2147483647-w | _ => x+2*2147483647-y

/-- S1 :7697--:7727. Every subtraction is nonnegative and every raw signed
sum is below 2^33, before any wrapping semantics may be discarded. -/
theorem first_signed_bounds (a b c d : Nat)
    (ha : a < P) (hb : b < P) (hc : c < P) (hd : d < P) :
    b ≤ a+2147483647 ∧ c ≤ d+2147483647 ∧
    c+d ≤ a+b+2*2147483647 ∧
    d+2147483647-c ≤ a+2147483647-b+2*2147483647 ∧
    ∀ k : Fin 4, firstSignedNat a b c d k < 8589934592 := by
  unfold P at ha hb hc hd
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rintro ⟨k,hk⟩
  interval_cases k <;> simp only [firstSignedNat] <;> omega

/-- The source's single fold of a signed sum needs no second reduction:
its value can be as large as P+3, exactly the tight kernel's domain. -/
theorem first_signed_fold_bound (a b c d : Nat)
    (ha : a < P) (hb : b < P) (hc : c < P) (hd : d < P) (k : Fin 4) :
    mersenneFold (firstSignedNat a b c d k) ≤ 2147483650 := by
  have h := (first_signed_bounds a b c d ha hb hc hd).2.2.2.2 k
  have hm := Nat.mod_lt (firstSignedNat a b c d k) (by decide : 0 < 2147483648)
  unfold mersenneFold
  omega

/-- S1 :7600 and :7605. Three products plus even the general u64 folded
residue fit u64. Four such unreduced products are not used by this kernel. -/
theorem first_lazy_three_bound (limb signed acc count : Nat)
    (hl : limb < P) (hs : signed ≤ 2147483650) (hn : count < 3)
    (ha : acc ≤ 10737418238 + count*4611686018427387900) :
    limb*signed ≤ 4611686018427387900 ∧
    acc+limb*signed < 18446744073709551616 ∧
    acc+limb*signed ≤ 10737418238+(count+1)*4611686018427387900 := by
  have hb : limb ≤ 2147483646 := by unfold P at hl; omega
  have hp := Nat.mul_le_mul hb hs
  refine ⟨hp,?_,?_⟩
  · have hc : count ≤ 2 := by omega
    have ht := Nat.mul_le_mul_right 4611686018427387900 hc
    omega
  · rw [Nat.add_mul]
    omega

/-- The exact emitted single-fold closure, all-u64 domain and no-wrap bound.
This is the operation repeated by base_fold at each of its 416 entries. -/
theorem first_base_fold_scalar (x : U64) :
    ∃ y,
      aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure_1.Insts.CoreOpsFunctionFnTupleU64U64.call () x =
        Result.ok y ∧ y.val = mersenneFold x.val ∧ y.val ≤ 10737418238 ∧
        (y.val : M31Exact) = (x.val : M31Exact) := by
  have hp : aspis_r1_cost_probe.verifier.candidate.one_tx.P64 = UScalar.cast .U64 aspis_core.field.P := by
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.P64
    apply UScalar.val_eq_imp
    rw [U32.cast_U64_val_eq,emitted_P_val]
    rfl
  let y := U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr x 31#u32)
  have hy : y.val = mersenneFold x.val := reduce_first_no_wrap x
  refine ⟨y,?_,hy,?_,?_⟩
  · simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure_1.Insts.CoreOpsFunctionFnTupleU64U64.call,
      hp,bind_lift]
    rfl
  · rw [hy]
    exact mersenneFold_u64_bound x.val (by have := U64.le_max x; omega)
  · rw [hy,mersenneFold_residue]

#print axioms first_signed_bounds
#print axioms first_signed_fold_bound
#print axioms first_lazy_three_bound
#print axioms first_base_fold_scalar
end AspisRefine
