import AspisRRSalt133Bound

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt133
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt17 AspisRR.RoundSalt131
attribute [local instance] Classical.propDecidable

/-- A seed collision or, on distinct seeds, a collision among the derivation
answers observed after END. Both charges appear once. -/
theorem combined_collision_bound {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    mean (fun t : Fin (8*n) → NZ =>
      if Function.Injective t then
        lazyMean (extendedEnd D C dec t) emptyTable
          (fun r => if Function.Injective r.2.2 then (0:ℚ) else 1)
      else 1) ≤
    ((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1) +
      ((Fintype.card (DerivIndex n)).choose 2 : ℚ) / (2:ℚ)^256 := by
  let b : ℚ := ((Fintype.card (DerivIndex n)).choose 2 : ℚ) / (2:ℚ)^256
  have bpos : 0 ≤ b := by dsimp [b]; positivity
  calc
    _ ≤ mean (fun t : Fin (8*n) → NZ =>
        (if Function.Injective t then (0:ℚ) else 1) + b) := by
      apply mean_mono
      intro t
      by_cases ht : Function.Injective t
      · simp only [if_pos ht, zero_add]
        exact extended_collision_bound D C dec t ht
      · simp only [if_neg ht]
        linarith
    _ = mean (fun t : Fin (8*n) → NZ =>
        if Function.Injective t then (0:ℚ) else 1) + b := by
      rw [FS.mean_add, mean_const]
    _ ≤ _ := by
      have h := nz_attempt_seeds_not_injective n
      dsimp [b]
      linarith

#print axioms combined_collision_bound
end AspisRR.RoundSalt133
end
