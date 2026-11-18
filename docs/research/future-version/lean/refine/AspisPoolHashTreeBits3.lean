import AspisPoolHashLaneDecode3

/-! Width-generic tree bit arithmetic and implemented field-array equality. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
attribute [local instance] Classical.propDecidable

 theorem tree_bit3 (n : U64) (level : Usize) (bound : level.val < 20) :
    (U64.wrapping_shr n (UScalar.cast .U32 level) &&& (1#u64)).val =
      (n.val / 2^level.val) % 2 := by
  have castval : (UScalar.cast .U32 level).val = level.val := by
    simp only [UScalar.cast_val_eq,UScalarTy.U32_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have shifted : (U64.wrapping_shr n (UScalar.cast .U32 level)).val = n.val >>> level.val := by
    change (U64.wrapping_shr n (UScalar.cast .U32 level)).bv.toNat = _
    rw [U64.wrapping_shr_bv_eq,BitVec.toNat_ushiftRight,castval,Nat.mod_eq_of_lt (by omega)]
  simp only [UScalar.val_and,shifted,UScalar.ofNatCore_val_eq,Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow]

 theorem field_array_eq3 {N : Usize} (a b : Array U32 N) :
    core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    (Array.to_slice a) (Array.to_slice b) (by
      intro x y
      simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq])
  obtain ⟨out,he,hp⟩ := spec_result hs
  have eq : (Array.to_slice a = Array.to_slice b) ↔ a = b := by
    simp [Slice.eq_iff,Array.eq_iff]
  unfold core.array.equality.PartialEqArray.eq core.slice.cmp.PartialEqSlice.eq at *
  rw [he]
  cases out <;> simp_all

 theorem field_array_ne_self3 {N : Usize} (a : Array U32 N) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = .ok false := by
  simp [core.array.equality.PartialEqArray.ne,field_array_eq3,bind_tc_eq]

#print axioms tree_bit3
#print axioms field_array_eq3
#print axioms field_array_ne_self3
end AspisRefine.PoolHash3
end
