import AspisRRKS31Body
import AspisParserRecordAt

set_option autoImplicit false
namespace AspisRR.RoundKS32
open Aeneas Aeneas.Std AspisX1

theorem sibling_width (slot : Slice U8) («at» : Usize) (sibling : Slice U8)
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok (some sibling)) :
    sibling.val.length = 32 := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
    UScalar.le_equiv] at h
  split at h
  next bounds =>
    simp only [Result.ok.injEq, Option.some.injEq] at h
    have ha : «at».val < UScalar.size .Usize := by
      simpa only [UScalar.size_def, UScalarTy.USize.numBits_eq, UScalar.val] using «at».bv.isLt
    have hs : 32 < UScalar.size .Usize := by
      cases System.Platform.numBits_eq <;> simp_all [UScalar.size_def, UScalarTy.numBits]
    have hw : (Usize.wrapping_add «at» 32#usize).val =
        («at».val + 32) % UScalar.size .Usize := by simp
    have hm : «at».val + 32 < UScalar.size .Usize := by
      by_contra hn
      have hn' : UScalar.size .Usize ≤ «at».val + 32 := by omega
      have hd : «at».val + 32 - UScalar.size .Usize < UScalar.size .Usize := by omega
      have hm := Nat.mod_eq_sub_mod hn'
      rw [Nat.mod_eq_of_lt hd] at hm
      rw [hw, hm] at bounds
      omega
    have he : (Usize.wrapping_add «at» 32#usize).val = «at».val + 32 := by
      rw [hw, Nat.mod_eq_of_lt hm]
    subst sibling
    simp only [Slice.from_val, List.slice_length]
    change min (slot.val.length - «at».val)
      ((Usize.wrapping_add «at» 32#usize).val - «at».val) = 32
    have hb : (Usize.wrapping_add «at» 32#usize).val ≤ slot.val.length := by
      simpa [Slice.length] using bounds.2
    omega
  next _ => simp at h

#print axioms sibling_width
end AspisRR.RoundKS32
