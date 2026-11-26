import AspisRRSalt128Separation
import AspisRRSalt11Code

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt128
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt11

/-- The unrestricted model challenge can equal a leaf input. -/
theorem challenge_leaf_alias (D : R3Data) (l : Leaf) (m k : Nat) (x y : State) :
    ∃ D' : R3Data, D'.P = D.P ∧ D'.acc = D.acc ∧ D'.payW = D.payW ∧
      D'.pubF = D.pubF ∧ D'.chal m k x y = l.address := by
  exact ⟨{ D with chal := fun _ _ _ _ => l.address }, rfl, rfl, rfl, rfl, rfl⟩

#print axioms challenge_leaf_alias
end AspisRR.RoundSalt128
end
