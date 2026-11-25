import SourceConstructorValue
import SourceBinaryContraction
import SourceValueDigits
import Mathlib.Algebra.BigOperators.Fin

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

noncomputable def nativeBinaryFactor {Q : Type} (D : K → Q)
    (point : Array K 10#usize) (i b : Nat) : Q :=
  D (if b = 0 then nativeComplement point.val[i]! else point.val[i]!)

theorem point_pair_raw_digit {Q : Type} [Mul Q] (D : K → Q)
    (point : Array K 10#usize) (t d j : Nat) :
    pointPairValue D point t (j/4^d%4) =
      nativeBinaryFactor D point (9-2*t) (j/2^(2*d)%2) *
        nativeBinaryFactor D point (8-2*t) (j/2^(2*d+1)%2) := by
  unfold pointPairValue nativeBinaryFactor
  rw [(two_bit_split _).1,(two_bit_split _).2]
  have hpow : 4^d = 2^(2*d) := (Nat.pow_mul 2 2 d).symm
  rw [hpow,Nat.div_div_eq_div_mul,← Nat.pow_succ]

theorem semantic_factor_product {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (points : Array (Array K 10#usize) 3#usize) (factors : ValueFactors)
    (k : Fin 3) (j : Usize) (hj : j.val < 1024)
    (hf : ∀ d b, SemanticFactorLaw D points factors k.val d b)
    (hOne : D aspis_core.field.QM31.ONE = 1) :
    ∃ out, weights.raw_factor_product factors.val[k.val]! j = ok out ∧ ValueCanonical out ∧
      D out = binaryEvaluationWeight 10 (nativeBinaryFactor D points.val[k.val]!) (rowPerm j.val) := by
  have hvalid : ∀ d b, d < 5 → b < 4 → ValueCanonical factors.val[k.val]!.val[d]!.val[b]! := by
    intro d b hd hb
    exact (hf ⟨d,hd⟩ ⟨b,hb⟩).1
  obtain ⟨out,he,hout,hprod⟩ := raw_factor_product_evaluation word64 ValueCanonical D mulRef
    factors.val[k.val]! j value_one_canonical hOne hvalid
  refine ⟨out,he,hout,?_⟩
  rw [hprod]
  have hreindex :
      (∏ d ∈ Finset.range 5, D factors.val[k.val]!.val[d]!.val[j.val/4^d%4]!) =
        ∏ d : Fin 5, D factors.val[k.val]!.val[d.val]!.val[j.val/4^d.val%4]! := by
    simp only [_root_.Fin.prod_univ_succ,_root_.Fin.prod_univ_zero,Finset.prod_range_succ,
      Finset.prod_range_zero,Fin.val_zero,Fin.val_succ,mul_one,one_mul]
    ac_rfl
  rw [hreindex]
  have hpairs :
      (∏ d : Fin 5, D factors.val[k.val]!.val[d.val]!.val[j.val/4^d.val%4]!) =
        pairedBooleanProduct (nativeBinaryFactor D points.val[k.val]!) j.val := by
    apply Finset.prod_congr rfl
    intro d _
    rw [(hf d ⟨j.val/4^d.val%4,Nat.mod_lt _ (by omega)⟩).2]
    exact point_pair_raw_digit D points.val[k.val]! (PVSim.Guard.tau d) d.val j.val
  rw [hpairs,paired_boolean_product _ _ hj]
  rfl

/-- Raw semantic dispatch on the actual constructor's S2 variant. -/
theorem raw_semantic_dispatch (word64 : PlatformWord64) (w : weights.Weights)
    (kind j : Usize) (hk : 1 ≤ kind.val ∧ kind.val ≤ 3)
    (hvar : w.variant = transport.Variant.S2) :
    weights.Weights.raw w kind j =
      weights.raw_factor_product w.factors.val[kind.val-1]! j := by
  let k := Usize.wrapping_sub kind 1#usize
  have hkv : k.val = kind.val-1 := by
    simpa only [k,show (1#usize).val = 1 by scalar_tac] using
      usize_sub_value word64 kind 1#usize (by scalar_tac)
  have hindex := index_bang w.factors k (by simp; omega)
  dsimp only [k] at hindex
  have hge : 1#usize ≤ kind := by scalar_tac
  have hle : kind ≤ 3#usize := by scalar_tac
  have hlt : kind < 4#usize := by scalar_tac
  have hvariant : transport.Variant.Insts.CoreCmpPartialEqVariant.eq w.variant transport.Variant.D = ok false := by
    simp [hvar,transport.Variant.Insts.CoreCmpPartialEqVariant.eq,transport.Variant.read_discriminant]
  unfold weights.Weights.raw
  split
  · omega
  · omega
  · simp only [hge,hle,hlt,ite_true,hvariant,bind_ok,hindex]
    change weights.raw_factor_product w.factors.val[k.val]! j = _
    rw [hkv]

#print axioms point_pair_raw_digit
#print axioms semantic_factor_product
#print axioms raw_semantic_dispatch
end PVSim.SourceGuard
