import R2LAttemptExtraColumnsPost
import R2LAttemptExtraRankLoop

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Source multiplication order for the five extra-mask columns. Every result
is bound in order; arithmetic failures are retained. -/
def extraChallengeColumns (a b : aspis_core.field.QM31) : Result (Array aspis_core.field.QM31 5#usize) := do
  let a2 ← aspis_core.field.QM31.mul a a
  let a4 ← aspis_core.field.QM31.mul a2 a2
  let a8 ← aspis_core.field.QM31.mul a4 a4
  let q ← aspis_core.field.QM31.mul a8 a4
  let q1 ← aspis_core.field.QM31.mul q a2
  let a15 ← aspis_core.field.QM31.mul q1 a
  let b2 ← aspis_core.field.QM31.mul b b
  let b3 ← aspis_core.field.QM31.mul b2 b
  let b4 ← aspis_core.field.QM31.mul b2 b2
  let b8 ← aspis_core.field.QM31.mul b4 b4
  let b16 ← aspis_core.field.QM31.mul b8 b8
  let b18 ← aspis_core.field.QM31.mul b16 b2
  let b19 ← aspis_core.field.QM31.mul b18 b
  ok (Array.make 5#usize [a15, b2, b3, b18, b19])

def extraZeroMatrix : Array (Array aspis_core.field.M31 5#usize) 4#usize :=
  Array.repeat 4#usize (Array.repeat 5#usize aspis_core.field.M31.ZERO)

def extraFullRankModel (a b : aspis_core.field.QM31) : Result Bool := do
  let columns ← extraChallengeColumns a b
  let matrix := extraColumnsModel columns 5 extraZeroMatrix 0#usize
  let rank ← extraRankModel 5 matrix 0#usize 0#usize
  ok (rank = 4#usize)

/-- Complete result of the exact emitted extra-mask check. All raw arithmetic
and inverse failures are kept. The Boolean is the operational counter test;
identification of that counter with mathematical matrix rank is separate. -/
theorem extra_mask_full_rank_spec (platform : I1.PlatformWord64) (a b : aspis_core.field.QM31) :
    prover.extra_mask_full_rank a b = extraFullRankModel a b := by
  simp only [prover.extra_mask_full_rank, extraFullRankModel, extraChallengeColumns,
    extraZeroMatrix, Std.bind_assoc, bind_ok, extra_mask_columns_loop_spec platform,
    extra_mask_rank_loop_spec platform, show (0#usize).val = 0 from rfl, Nat.sub_zero]

#print axioms extra_mask_full_rank_spec
end PTOP.R2L
end
