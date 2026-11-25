import ValidJoin49a
noncomputable section
namespace I3
/-- Pure arithmetic core: the low bit after a level shift is bounded by one.
No emitted term or descriptor occurs here. -/
theorem nat_low_bit_bound49 (index level : Nat) : (index >>> level) &&& 1 ≤ 1 :=
  Nat.and_le_right

/-- Pure arithmetic core: shifts are division by the level's power of two. -/
theorem nat_shift_power49 (index level : Nat) :
    (index >>> level) &&& 1 = (index / 2^level) &&& 1 := by
  rw [Nat.shiftRight_eq_div_pow]

/-- Pure field core: bounded low-bit Nat subtraction transports to field
subtraction. No emitted scalar wrapping is used in this lemma. -/
theorem field_low_bit_sub49 {F : Type} [Field F] (index level : Nat) :
    ((1 - ((index >>> level) &&& 1) : Nat) : F) =
      1 - (((index >>> level) &&& 1 : Nat) : F) := by
  rw [Nat.cast_sub (nat_low_bit_bound49 index level), Nat.cast_one]

#print axioms nat_low_bit_bound49
#print axioms nat_shift_power49
#print axioms field_low_bit_sub49
end I3
