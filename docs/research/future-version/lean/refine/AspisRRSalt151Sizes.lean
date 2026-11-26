import AspisRRSalt151Sum
import AspisRRSalt150Sizes

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt151
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

open AspisRR.RoundSalt150

/-- A full call's 8 attempts, 3 families and 262144 leaf positions. -/
def callCoordinates : Nat := 8*3*262144

def candidateCallUnits (W : Nat) : ℚ :=
  (callCoordinates:ℚ)*W/(2:ℚ)^256*(2:ℚ)^100

def amplifiedSeedUnits (n : Nat) : ℚ :=
  (callCoordinates:ℚ)*seedTwo n*(2:ℚ)^100

def amplifiedSaltUnits (n : Nat) : ℚ :=
  (callCoordinates:ℚ)*saltTwo n*(2:ℚ)^100

def amplifiedEntropyUnits (n : Nat) : ℚ :=
  (callCoordinates:ℚ)*entropyTerm n*(2:ℚ)^100

/-- Per-honest-call comparisons for the conservative coordinate sum. The
candidate counts are arithmetic evaluation points, not attachments asserting
that a terminal/stored event has that census. The inherited two query-term
comparisons remain the round-150 theorems. -/
theorem candidate_exclusion_unit_checks :
    candidateCallUnits 1 < 1 ∧ candidateCallUnits (2^40) < 1 ∧
    amplifiedSeedUnits 1 < 1 ∧ amplifiedSaltUnits 1 < 1 ∧ amplifiedEntropyUnits 1 < 1 ∧
    amplifiedSeedUnits (2^20) < 1 ∧ amplifiedSaltUnits (2^20) < 1 ∧
      amplifiedEntropyUnits (2^20) < 1 := by
  norm_num [candidateCallUnits, amplifiedSeedUnits, amplifiedSaltUnits,
    amplifiedEntropyUnits, callCoordinates, seedTwo, saltTwo,
    RoundSalt131.derivation_count, Nat.choose_two_right, entropyTerm]

#print axioms candidate_exclusion_unit_checks
end AspisRR.RoundSalt151
end
