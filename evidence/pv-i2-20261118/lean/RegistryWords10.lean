import RegistryArithmetic10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis

theorem cast_u16_word10 (x : Usize) : UScalar.cast .U16 x = u16n9 x.val := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq,u16n9]

theorem cast_u8_word10 (x : Usize) : UScalar.cast .U8 x = u8n9 x.val := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq,u8n9]

#print axioms cast_u16_word10
#print axioms cast_u8_word10
end I2
