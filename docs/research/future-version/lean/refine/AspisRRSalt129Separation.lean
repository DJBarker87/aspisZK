import AspisRRSalt128Derivation

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt129
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt13
open AspisRR.RoundSalt15 AspisRR.RoundSalt17

/-- A domain-byte condition on the honest challenge frame. -/
def ChalSeparated (D : R3Data) : Prop :=
  ∀ m k x y, (D.chal m k x y).head? = some 17

theorem challenge_ne_leaf (D : R3Data) (hc : ChalSeparated D)
    (m k : Nat) (x y : State) (l : Leaf) : D.chal m k x y ≠ l.address := by
  intro eq
  have h := congrArg List.head? eq
  rw [hc m k x y, PVSim.Round23.leaf_exact] at h
  simp at h

theorem challenge_ne_deriv (D : R3Data) (hc : ChalSeparated D)
    {n : Nat} (seeds : Fin (8*n) → NZ)
    (i : Fin (Fintype.card (DerivIndex n))) (m k : Nat) (x y : State) :
    D.chal m k x y ≠ derivAddress D seeds i := by
  intro eq
  have h := congrArg List.head? eq
  have h0 : (Round121.ascii "aspis:state-only:private-leaf-salt:v1").head? = some 97 := by
    rw [AspisRR.Round123.salt_domain]
    rfl
  simp [hc m k x y, derivAddress, RoundSalt15.derivAll, derivA,
    addrR, Round121.saltFrame, List.head?_append, h0] at h

/-- A domain-tagged model challenge frame; the remaining data are unchanged. -/
def taggedData (D : R3Data) : R3Data :=
  { D with chal := fun _ _ x y => [17] ++ bytes x ++ bytes y }

theorem taggedData_separated (D : R3Data) : ChalSeparated (taggedData D) := by
  intro m k x y
  rfl

#print axioms challenge_ne_leaf
#print axioms challenge_ne_deriv
#print axioms taggedData_separated
end AspisRR.RoundSalt129
end
