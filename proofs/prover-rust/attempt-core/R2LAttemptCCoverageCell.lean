import R2LAttemptGuardPivot

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Decode one packed public coverage cell without evaluating the 1272-entry
table. All casts and shifts are the native wrapping operations. -/
def coverageCellDecode (packed : U32) : Array Usize 3#usize :=
  Array.make 3#usize [UScalar.cast .Usize (U32.wrapping_shr packed 12#u32),
    UScalar.cast .Usize (U32.wrapping_shr packed 2#u32 &&& 1023#u32),
    UScalar.cast .Usize (packed &&& 3#u32)]

theorem guard3_coverage_cell_spec (j : Usize) :
    prover.guard3.coverage_cell j =
      if j < 1272#usize then ok (coverageCellDecode prover.guard3.COVERAGE_COLUMNS[j.val]!)
      else fail .arrayOutOfBounds := by
  by_cases entered : j < 1272#usize
  · rw [if_pos entered, prover.guard3.coverage_cell,
      I2.idx_ok29 prover.guard3.COVERAGE_COLUMNS j entered, bind_ok]
    simp only [coverageCellDecode, lift, bind_ok]
  · rw [if_neg entered, prover.guard3.coverage_cell,
      guard_index_invalid prover.guard3.COVERAGE_COLUMNS j
        (by change 1272 ≤ j.val; change ¬j.val < 1272 at entered; omega), bind_fail]

#print axioms guard3_coverage_cell_spec
end PTOP.R2L.C
end
