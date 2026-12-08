import R2LAttemptGuardLoops
import R2LAttemptExtraSwapCell

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Native quotient chosen from the library's nonzero-divisor specification. -/
def inactiveWord (r : Usize) : Usize :=
  Classical.choose (UScalar.div_spec r (y := 16#usize) (by decide))

def inactiveBit (r : Usize) : Usize := ⟨r.bv.umod (16#usize).bv⟩

theorem inactive_word_spec (r : Usize) :
    r / 16#usize = ok (inactiveWord r) ∧ (inactiveWord r).val = r.val / 16 := by
  exact Classical.choose_spec (UScalar.div_spec r (y := 16#usize) (by decide))

theorem inactive_bit_spec (r : Usize) :
    r % 16#usize = ok (inactiveBit r) ∧ (inactiveBit r).val = r.val % 16 := by
  have eq : r % 16#usize = ok (inactiveBit r) := by
    simp only [HMod.hMod, UScalar.rem, show (16#usize).val = 16 from rfl,
      show ((16 : Nat) != 0) = true from rfl, ite_true, inactiveBit]
  refine ⟨eq, ?_⟩
  have h := UScalar.rem_spec r (y := 16#usize) (by decide)
  simpa only [eq, WP.spec_ok, show (16#usize).val = 16 from rfl] using h

/-- Inspecting this fixed sixteen-entry table is a small symbolic leaf, not a
replay of a generated arithmetic certificate. -/
theorem guard4_shift_read (i : Nat) (h : i < 16) :
    prover.guard4.SHIFTS[i]! = UScalar.ofNatCore i (by change i < 2^32; omega) := by
  interval_cases i <;> simp only [prover.guard4.SHIFTS] <;> rfl

/-- Full all-index inactivity predicate, including the source bounds failure.
No field inverse, canonicality premise, or arbitrary success callback is used. -/
theorem guard4_inactive_spec (active : Array U16 64#usize) (r : Usize) :
    prover.guard4.inactive active r =
      if r.val / 16 < 64 then
        ok (decide ((active[r.val / 16]! &&& U16.wrapping_shl 1#u16
          (UScalar.ofNatCore (r.val % 16) (by change r.val % 16 < 2^32; have := Nat.mod_lt r.val (by decide : 0 < 16); omega))) = 0#u16))
      else fail .arrayOutOfBounds := by
  simp only [prover.guard4.inactive, (inactive_word_spec r).1, bind_ok]
  by_cases inBounds : r.val / 16 < 64
  · rw [if_pos inBounds,
      I2.idx_ok29 active (inactiveWord r) (by rw [(inactive_word_spec r).2]; exact inBounds), bind_ok,
      (inactive_bit_spec r).1, bind_ok,
      I2.idx_ok29 prover.guard4.SHIFTS (inactiveBit r)
        (by rw [(inactive_bit_spec r).2]; exact Nat.mod_lt _ (by decide)), bind_ok]
    rw [guard4_shift_read _ (by rw [(inactive_bit_spec r).2]; exact Nat.mod_lt _ (by decide))]
    simp only [lift, bind_ok, (inactive_word_spec r).2, (inactive_bit_spec r).2]
  · rw [if_neg inBounds, guard_index_invalid active (inactiveWord r)
      (by change 64 ≤ (inactiveWord r).val; rw [(inactive_word_spec r).2]; omega), bind_fail]

/-- The guard4 constant-row check and guard3's direct low-bit test agree. -/
theorem guard4_inactive_zero (active : Array U16 64#usize) :
    prover.guard4.inactive active 0#usize = ok (decide ((active[0]! &&& 1#u16) = 0#u16)) := by
  rw [guard4_inactive_spec]
  rfl

#print axioms inactive_word_spec
#print axioms inactive_bit_spec
#print axioms guard4_shift_read
#print axioms guard4_inactive_spec
#print axioms guard4_inactive_zero
end PTOP.R2L.C
end
