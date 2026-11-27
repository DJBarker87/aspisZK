import AspisReduceRefine
import AspisCM31MulRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- The private dot reducer subtracts in u64 before narrowing. The second
fold bound proves that this different order is canonical and residue exact. -/
theorem first_canonical_reduce (x : U64) :
    ∃ y, aspis_r1_cost_probe.fast_pairing.canonical.reduce x = Result.ok y ∧
      CanonM31 y ∧ absM31 y = (x.val : M31Exact) := by
  have hp : aspis_r1_cost_probe.fast_pairing.canonical.P = aspis_core.field.P := by
    unfold aspis_r1_cost_probe.fast_pairing.canonical.P aspis_core.field.P
    rfl
  let p := UScalar.cast .U64 aspis_core.field.P
  have vp : p.val = P := by simp only [p,U32.cast_U64_val_eq,emitted_P_val]
  let x1 := U64.wrapping_add (x &&& p) (U64.wrapping_shr x 31#u32)
  let x2 := U64.wrapping_add (x1 &&& p) (U64.wrapping_shr x1 31#u32)
  have hv : x2.val = mersenneFold (mersenneFold x.val) := reduce_second_no_wrap x
  have hb : x2.val ≤ P+3 := by
    rw [hv]
    exact mersenneFold_second_bound _ (mersenneFold_u64_bound _ (by have := U64.le_max x; omega))
  let z := if x2 ≥ p then UScalar.cast .U32 (U64.wrapping_sub x2 p) else UScalar.cast .U32 x2
  have hz : aspis_r1_cost_probe.fast_pairing.canonical.reduce x = Result.ok z := by
    simp only [aspis_r1_cost_probe.fast_pairing.canonical.reduce,hp,
      core.convert.num.FromU64U32.from,bind_lift]
    change (if x2 ≥ p then Result.ok (UScalar.cast .U32 (U64.wrapping_sub x2 p))
      else Result.ok (UScalar.cast .U32 x2)) = Result.ok z
    unfold z
    split_ifs <;> rfl
  refine ⟨z,hz,?_,?_⟩
  · by_cases h : x2 ≥ p
    · have hs : p.val ≤ x2.val := h
      have vs := u64_sub_no_wrap x2 p hs
      have vn : (U64.wrapping_sub x2 p).val < 2^UScalarTy.U32.numBits := by
        rw [vs,vp]
        change x2.val-P < 4294967296
        unfold P at hb ⊢
        omega
      simp only [z,h,ite_true,CanonM31,
        UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ vn,vs,vp]
      unfold P at hb ⊢
      omega
    · have hn : x2.val < P := by change ¬p.val ≤ x2.val at h; rw [vp] at h; omega
      have vn : x2.val < 2^UScalarTy.U32.numBits := by change x2.val < 4294967296; unfold P at hn; omega
      simpa only [z,h,ite_false,CanonM31,
        UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ vn] using hn
  · by_cases h : x2 ≥ p
    · have hs : p.val ≤ x2.val := h
      have vs := u64_sub_no_wrap x2 p hs
      have vn : (U64.wrapping_sub x2 p).val < 2^UScalarTy.U32.numBits := by
        rw [vs,vp]
        change x2.val-P < 4294967296
        unfold P at hb ⊢
        omega
      simp only [z,h,ite_true]
      unfold absM31
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ vn,vs,Nat.cast_sub hs,vp,
        ZMod.natCast_self,sub_zero,hv,mersenneFold_residue,mersenneFold_residue]
    · have hn : x2.val < P := by change ¬p.val ≤ x2.val at h; rw [vp] at h; omega
      have vn : x2.val < 2^UScalarTy.U32.numBits := by change x2.val < 4294967296; unfold P at hn; omega
      simp only [z,h,ite_false]
      unfold absM31
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ vn,hv,mersenneFold_residue,mersenneFold_residue]

#print axioms first_canonical_reduce
end AspisRefine
