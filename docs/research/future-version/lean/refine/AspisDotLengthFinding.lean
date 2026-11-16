import AspisMersenneFold

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- S1 :2495's displayed range guard alone does not prove start+4 no-wrap.
A word-generic witness: start is the final multiple of four below the maximum. -/
theorem dot_start_guard_insufficient (bits : Nat) (hb : 2 ≤ bits) :
    let size := 2^bits
    let start := size - 4
    let len := size - 1
    start < len ∧ start % 4 = 0 ∧ ¬ start + 4 < size := by
  have hs : 4 ≤ (2:Nat)^bits := by
    have hp : (2:Nat)^2 ≤ (2:Nat)^bits := Nat.pow_le_pow_right (by decide) hb
    exact hp
  have hd : 4 ∣ 2^bits := by
    change 2^2 ∣ 2^bits
    exact Nat.pow_dvd_pow 2 hb
  dsimp
  refine ⟨by omega, ?_, by omega⟩
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd (by decide : 4 ∣ 4))

/-- Canonical block results can overflow the outer u64 accumulator when
there is no length bound. This is an arithmetic witness, not a claimed replay
of an enormous emitted slice. -/
theorem dot_outer_accumulator_overflow_witness :
    let block : Nat := P - 1
    let count : Nat := 8589934601
    block < P ∧ 4 * count = 34359738404 ∧
    2^64 ≤ count * block ∧ count * block = 18446744075857035246 ∧
    (count * block) % P = 2147483634 ∧
    ((count * block) % 2^64) % P = 2147483630 := by
  norm_num [P]

/-- The exact accumulator scalar operation at the overflowing final step. -/
theorem dot_outer_wrapping_add_witness :
    (U64.wrapping_add (18446744073709551600#u64) (2147483646#u64)).val = 2147483630 ∧
    (18446744073709551600 : Nat) + 2147483646 ≥ 2^64 := by
  constructor
  · rw [U64.wrapping_add_val_eq, UScalar.size_def]
    decide
  · decide

#print axioms dot_start_guard_insufficient
#print axioms dot_outer_accumulator_overflow_witness
#print axioms dot_outer_wrapping_add_witness
end AspisRefine
