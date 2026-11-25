import TranslateMap12
import TupleRead12
import RegistryTupleReturn10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def shiftedRow12 (row : Usize) : Usize := if 864 ≤ row.val then row.wrapping_add 48#usize else row

theorem shifted_row_val12 (platform : I1.PlatformWord64) row (hr : row.val < 976) :
    (shiftedRow12 row).val = if 864 ≤ row.val then row.val+48 else row.val := by
  unfold shiftedRow12
  split
  · exact wrap_add_small platform row 48#usize (by simp; omega)
  · rfl

theorem small_u16_cast12 (row : Usize) (hr : row.val < 1024) :
    (UScalar.cast .U16 row).val = row.val := by
  simp only [UScalar.cast_val_eq,UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem shifted_tag12 (platform : I1.PlatformWord64) row (hr : row.val < 976) :
    (if 864 ≤ (UScalar.cast .U16 row).val then (UScalar.cast .U16 row).wrapping_add 48#u16 else UScalar.cast .U16 row) =
      UScalar.cast .U16 (shiftedRow12 row) := by
  have rv := shifted_row_val12 platform row hr
  have rc := small_u16_cast12 row (by omega)
  have nb : (shiftedRow12 row).val < 1024 := by rw [rv]; split_ifs <;> omega
  have nc := small_u16_cast12 (shiftedRow12 row) nb
  apply UScalar.eq_of_val_eq
  by_cases hs : 864 ≤ row.val
  all_goals
    simp only [rc,hs,↓reduceIte,UScalar.wrapping_add_val_eq,UScalar.size_def,
      UScalarTy.numBits,show (48#u16).val=48 from rfl,nc,rv,hs] <;> omega

theorem shifted_bank12 (platform : I1.PlatformWord64) row (hr : row.val < 976) :
    registryBankKind (shiftedRow12 row).val = registryBankKind row.val := by
  rw [shifted_row_val12 platform row hr]
  unfold registryBankKind intendedLate
  split_ifs <;> simp_all <;> omega

theorem shifted_limb12 (platform : I1.PlatformWord64) row start lane (hr : row.val < 976) :
    translatedLimb12 (pathTupleLimb row start false (registryBankKind row.val) lane) =
      pathTupleLimb (shiftedRow12 row) start false (registryBankKind (shiftedRow12 row).val) lane := by
  have rc := small_u16_cast12 row (by omega)
  have tag := shifted_tag12 platform row hr
  rw [shifted_bank12 platform row hr]
  simp only [pathTupleLimb,Bool.false_eq_true,false_and,↓reduceIte,translatedLimb12]
  split_ifs with hs
  · simp only [if_pos hs] at tag
    simpa only [U16.wrapping_add,tag]
  · simp only [if_neg hs] at tag
    simpa only [U16.wrapping_add,tag]

#print axioms shifted_tag12
#print axioms shifted_limb12
end I2
