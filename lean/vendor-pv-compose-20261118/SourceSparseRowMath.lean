import SourceRawSemantic
import SourceSparseGenerated
import Mathlib.Tactic.IntervalCases

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem source_zero_ne_one : aspis_core.field.QM31.ZERO ≠ aspis_core.field.QM31.ONE := by
  intro h
  have hh := congrArg (fun q : K => q.c0.a.val) h
  simp [aspis_core.field.QM31.ZERO,aspis_core.field.QM31.ONE] at hh

/-- The native Boolean suffix supplies exactly a Kronecker factor. -/
theorem native_suffix_factor {Q : Type} [Semiring Q]
    (word64 : PlatformWord64) (D : K → Q) (point : Array K 10#usize)
    (n t : Nat) (hn : n+t = 10) (htail : BooleanTail point t)
    (idx : Usize) (hidx : idx.val = n)
    (hZero : D aspis_core.field.QM31.ZERO = 0)
    (hOne : D aspis_core.field.QM31.ONE = 1) :
    ∀ i, i < t → ∀ b, b < 2 →
      nativeBinaryFactor D point (n+i) b =
        if b = sparseSuffixNat ((Array.to_slice point).drop idx) t / 2^(t-1-i)%2 then 1 else 0 := by
  intro i hi b hb
  rw [sparse_suffix_nat_bit _ t i hi]
  have hlookup : ((Array.to_slice point).drop idx).val[i]! = point.val[n+i]! := by
    simp [Slice.drop,Array.to_slice,List.getElem!_eq_getElem?_getD,List.getElem?_drop,hidx]
  have hq : NativeBoolean point.val[n+i]! := by
    have h := htail (t-1-i) (by omega)
    simpa only [show 9-(t-1-i) = n+i by omega] using h
  rcases hq with hz | ho
  · unfold nativeBinaryFactor suffixBit
    rw [hlookup,hz]
    interval_cases b <;> simp [native_complement_zero word64,hZero,hOne,source_zero_ne_one]
  · unfold nativeBinaryFactor suffixBit
    rw [hlookup,ho]
    interval_cases b <;> simp [native_complement_one word64,hZero,hOne]

theorem packed_sparse_row_bound (n t p s : Nat) (hn : n+t = 10)
    (hp : p < 2^n) (hs : s < 2^t) : 2^t*p+s < 1024 := by
  have hpow : 2^t*2^n = 1024 := by rw [← Nat.pow_add,show t+n = 10 by omega]
  calc
    2^t*p+s < 2^t*(p+1) := by nlinarith
    _ ≤ 2^t*2^n := Nat.mul_le_mul_left _ (by omega)
    _ = 1024 := hpow

/-- Source row packing is arithmetic packing, without word wrap. -/
theorem sparse_native_row_value (word64 : PlatformWord64)
    (n : Nat) (trailing : U32) (p suffix : Usize)
    (hn : n+trailing.val = 10) (hp : p.val < 2^n) (hs : suffix.val < 2^trailing.val) :
    (sparseNativeRow p trailing suffix).val = 2^trailing.val*p.val+suffix.val := by
  have hb := packed_sparse_row_bound n trailing.val p.val suffix.val hn hp hs
  have hshift : (Usize.wrapping_shl p trailing).val = 2^trailing.val*p.val := by
    unfold Usize.wrapping_shl
    rw [PVSourcePort.wrapping_shl_nat]
    have hbits : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits,word64]
    rw [hbits,Nat.mod_eq_of_lt (show trailing.val < 64 by omega),
      Nat.mod_eq_of_lt (show p.val*2^trailing.val < 2^64 by nlinarith)]
    exact Nat.mul_comm _ _
  have hor : ∀ a b : Usize, (a ||| b).val = a.val ||| b.val := fun a b => BitVec.toNat_or _ _
  rw [sparseNativeRow,hor,hshift]
  exact (Nat.two_pow_add_eq_or_of_lt hs p.val).symm

#print axioms source_zero_ne_one
#print axioms native_suffix_factor
#print axioms packed_sparse_row_bound
#print axioms sparse_native_row_value
end PVSim.SourceGuard
