import AspisRRSalt129Separation

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt130
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt13
open AspisRR.RoundSalt15 AspisRR.RoundSalt17

/-- The pinned squeeze input is a state followed by byte 01. -/
def ChalSeparatedReal (D : R3Data) : Prop :=
  ∀ m k x y, ∃ s : State, D.chal m k x y = bytes s ++ [1]

theorem challenge_ne_leaf (D : R3Data) (hc : ChalSeparatedReal D)
    (m k : Nat) (x y : State) (l : Leaf) : D.chal m k x y ≠ l.address := by
  obtain ⟨s, hs⟩ := hc m k x y
  intro eq
  exact leaf_rejects_challenge l ⟨s, (hs.symm.trans eq).symm⟩

theorem challenge_ne_deriv (D : R3Data) (hc : ChalSeparatedReal D)
    {n : Nat} (seeds : Fin (8*n) → NZ)
    (i : Fin (Fintype.card (DerivIndex n))) (m k : Nat) (x y : State) :
    D.chal m k x y ≠ derivAddress D seeds i := by
  obtain ⟨s, hs⟩ := hc m k x y
  intro eq
  have len := congrArg List.length (hs.symm.trans eq)
  simp [derivAddress, RoundSalt15.derivAll, derivA, addrR, Round121.saltFrame,
    AspisRR.Round123.salt_domain, Round84.privateTag, Round121.le32, bytes_length] at len

/-- Model data with the pinned squeeze frame; other callbacks are unchanged. -/
def realChallengeData (D : R3Data) : R3Data :=
  { D with chal := fun _ _ x _ => bytes x ++ [1] }

theorem realChallengeData_shape (D : R3Data) : ChalSeparatedReal (realChallengeData D) := by
  intro m k x y
  exact ⟨x, rfl⟩

#print axioms challenge_ne_leaf
#print axioms challenge_ne_deriv
#print axioms realChallengeData_shape
end AspisRR.RoundSalt130
end
