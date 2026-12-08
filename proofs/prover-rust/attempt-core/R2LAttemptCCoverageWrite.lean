import R2LAttemptCInactive

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev CoverageColumn := Array (Array aspis_core.field.M31 112#usize) 12#usize

def coverageBlock (address : Usize) : Usize :=
  Classical.choose (UScalar.div_spec address (y := 112#usize) (by decide))

def coverageOffset (address : Usize) : Usize := ⟨address.bv.umod (112#usize).bv⟩

theorem coverage_block_spec (address : Usize) :
    address / 112#usize = ok (coverageBlock address) ∧ (coverageBlock address).val = address.val / 112 := by
  exact Classical.choose_spec (UScalar.div_spec address (y := 112#usize) (by decide))

theorem coverage_offset_spec (address : Usize) :
    address % 112#usize = ok (coverageOffset address) ∧ (coverageOffset address).val = address.val % 112 := by
  have eq : address % 112#usize = ok (coverageOffset address) := by
    simp only [HMod.hMod, UScalar.rem, show (112#usize).val = 112 from rfl,
      show ((112 : Nat) != 0) = true from rfl, ite_true, coverageOffset]
  refine ⟨eq, ?_⟩
  have h := UScalar.rem_spec address (y := 112#usize) (by decide)
  simpa only [eq, WP.spec_ok, show (112#usize).val = 112 from rfl] using h

/-- A single raw-limb write; the address is a flat 1344-limb coordinate.
Failure is exactly the outer block bound. The remainder always fits its block. -/
def coverageWrite (column : CoverageColumn) (address : Usize)
    (value : aspis_core.field.M31) : Result CoverageColumn :=
  if address.val / 112 < 12 then
    ok (column.set (coverageBlock address)
      (column[(coverageBlock address).val]!.set (coverageOffset address) value))
  else fail .arrayOutOfBounds

theorem guard3_coverage_set_word_spec (column : CoverageColumn) (address : Usize)
    (value : aspis_core.field.M31) :
    prover.guard3.coverage_set_word column address value = coverageWrite column address value := by
  simp only [prover.guard3.coverage_set_word, (coverage_block_spec address).1,
    (coverage_offset_spec address).1, bind_ok]
  by_cases bound : address.val / 112 < 12
  · rw [guard_index_mut_ok column (coverageBlock address)
      (by rw [(coverage_block_spec address).2]; exact bound), bind_ok]
    dsimp! only
    rw [guard_update_ok _ (coverageOffset address) value
      (by rw [(coverage_offset_spec address).2]; exact Nat.mod_lt _ (by decide)), bind_ok]
    simp only [coverageWrite, bound, ite_true]
  · simp only [Array.index_mut_usize]
    rw [guard_index_invalid column (coverageBlock address)
      (by change 12 ≤ (coverageBlock address).val; rw [(coverage_block_spec address).2]; omega)]
    simp only [bind_tc_eq, bind_fail, coverageWrite, bound, ite_false]

/-- Four ordered limb writes, including the native wrapping address arithmetic.
Every partial-write failure returns the same complete Result as the source. -/
theorem guard3_coverage_set_spec (column : CoverageColumn) (address : Usize)
    (value : aspis_core.field.QM31) :
    prover.guard3.coverage_set column address value = (do
      let column1 ← coverageWrite column address value.c0.a
      let column2 ← coverageWrite column1 (Usize.wrapping_add address 1#usize) value.c0.b
      let column3 ← coverageWrite column2 (Usize.wrapping_add address 2#usize) value.c1.a
      coverageWrite column3 (Usize.wrapping_add address 3#usize) value.c1.b) := by
  simp only [prover.guard3.coverage_set, guard3_coverage_set_word_spec, lift, bind_ok]

#print axioms coverage_block_spec
#print axioms coverage_offset_spec
#print axioms guard3_coverage_set_word_spec
#print axioms guard3_coverage_set_spec
end PTOP.R2L.C
end
