import AspisRRSalt128Separation
import AspisRRSalt17Lazy

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt128
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17

/-- Salt derivation inputs begin with the ASCII domain, not the leaf tag. -/
theorem leaf_ne_derivAddress {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (i : Fin (Fintype.card (DerivIndex n))) (l : Leaf) :
    l.address ≠ derivAddress D seeds i := by
  intro eq
  have h := congrArg List.head? eq
  have h0 : (Round121.ascii "aspis:state-only:private-leaf-salt:v1").head? = some 97 := by
    rw [AspisRR.Round123.salt_domain]
    rfl
  simp [PVSim.Round23.leaf_exact, derivAddress, RoundSalt15.derivAll, derivA,
    addrR, Round121.saltFrame, List.head?_append, h0] at h

#print axioms leaf_ne_derivAddress
end AspisRR.RoundSalt128
end
