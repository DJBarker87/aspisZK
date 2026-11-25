import I3ConstantLimbWords
import I3PoseidonMatrixCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem constant_limb_refines (a b c u v w : U32)
    (ha : CanonM31 a) (hb : CanonM31 b) (hc : CanonM31 c)
    (hu : CanonM31 u) (hv : CanonM31 v) (hw : CanonM31 w) :
    ∃ out, aspis_statement.state_only_poseidon.interpolate_three_constant_limb a b c u v w=ok out ∧
      CanonM31 out ∧ absM31 out=absM31 a*absM31 u+absM31 b*absM31 v+absM31 c*absM31 w := by
  have bound := constant_limb_sum_bound a.val b.val c.val u.val v.val w.val ha hb hc hu hv hw
  let raw := U64.wrapping_add
    (U64.wrapping_add (U64.wrapping_mul (core.convert.num.FromU64U32.from a) (core.convert.num.FromU64U32.from u))
      (U64.wrapping_mul (core.convert.num.FromU64U32.from b) (core.convert.num.FromU64U32.from v)))
    (U64.wrapping_mul (core.convert.num.FromU64U32.from c) (core.convert.num.FromU64U32.from w))
  have eraw : raw.val=a.val*u.val+b.val*v.val+c.val*w.val := by
    simp only [raw,U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,wide_word,UScalar.size_def,UScalarTy.numBits]
    omega
  obtain ⟨out,he,co,eo⟩ := m31_reduce_u64_refines raw
  refine ⟨out,?_,co,?_⟩
  · simpa only [aspis_statement.state_only_poseidon.interpolate_three_constant_limb,
      lift,bind_ok] using he
  · rw [eo,eraw]
    simp only [Nat.cast_add,Nat.cast_mul]
    rfl

#print axioms constant_limb_refines
end I3
