import R2LAttemptExtraLinearRank
import R2LAttemptExtraPowers

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

def extraExactComponent (x : QM31Exact) (r : Nat) : M31Exact :=
  if r = 0 then x.re.re else if r = 1 then x.re.im else if r = 2 then x.im.re else x.im.im

def extraChallengeRows (a b : QM31Exact) : Fin 4 → Fin 5 → M31Exact :=
  fun r k => extraExactComponent (extraChallengePower a b k.val) r.val

def extraChallengeSpan (a b : QM31Exact) :=
  Submodule.span M31Exact (Set.range (extraChallengeRows a b))

theorem extra_component_abs (x : aspis_core.field.QM31) (r : Nat) :
    absM31 (extraComponent x r) = extraExactComponent (absQM31 x) r := by
  unfold extraComponent extraExactComponent
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-- The exact emitted check returns true precisely at rank four of the
component matrix of (a^15,b^2,b^3,b^18,b^19). Both Boolean outcomes and totality
are supplied on canonical input. Raw malformed-input failures remain in the
separate all-input operational equation. -/
theorem extra_mask_full_rank_criterion (platform : I1.PlatformWord64)
    (a b : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b) :
    prover.extra_mask_full_rank a b =
      ok (decide (Module.finrank M31Exact (extraChallengeSpan (absQM31 a) (absQM31 b)) = 4)) := by
  obtain ⟨columns, hcolumns, powers⟩ := extra_challenge_columns_field a b ca cb
  obtain ⟨matrix, hmatrix, readback⟩ := extra_mask_columns_complete platform columns extraZeroMatrix
  have canonical : extraMatrixCanonical matrix := by
    intro r k hr hk
    rw [readback r k hr hk]
    exact extra_component_canonical columns[k]! (powers k hk).1 r
  have rows : extraMatrixRows matrix = extraChallengeRows (absQM31 a) (absQM31 b) := by
    funext r k
    change absM31 (matrix[r.val]!)[k.val]! =
      extraExactComponent (extraChallengePower (absQM31 a) (absQM31 b) k.val) r.val
    rw [readback r.val k.val r.isLt k.isLt, extra_component_abs, (powers k.val k.isLt).2]
  have span : extraMatrixSpan matrix = extraChallengeSpan (absQM31 a) (absQM31 b) := by
    unfold extraMatrixSpan extraChallengeSpan
    rw [rows]
  obtain ⟨rank, hrank, bound, rankEq⟩ := extra_mask_rank_counter_eq platform matrix canonical
  have initial : extraColumnsModel columns 5 extraZeroMatrix 0#usize = matrix :=
    Result.ok_injective ((extra_mask_columns_loop_spec platform columns extraZeroMatrix 0#usize).symm.trans hmatrix)
  rw [extra_mask_full_rank_spec platform]
  unfold extraFullRankModel
  have rankModel : extraRankModel 5 matrix 0#usize 0#usize = ok rank :=
    (extra_mask_rank_loop_spec platform matrix 0#usize 0#usize).symm.trans hrank
  rw [hcolumns, bind_ok, initial]
  dsimp only
  rw [rankModel, bind_ok]
  rw [span] at rankEq
  have criterion : (rank = 4#usize) ↔
      Module.finrank M31Exact (extraChallengeSpan (absQM31 a) (absQM31 b)) = 4 := by
    constructor
    · intro same
      have val := congrArg (fun x : Usize => x.val) same
      change rank.val = 4 at val
      omega
    · intro dimension
      apply UScalar.val_eq_imp
      change rank.val = 4
      omega
  simp only [criterion]

#print axioms extra_component_abs
#print axioms extra_mask_full_rank_criterion
end PTOP.R2L
end
