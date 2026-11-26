import AspisRRSalt137Tree
import AspisRRSalt11Code

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt138
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt11

/-- The sampler input consists exclusively of derivation answers. Its projection
    onto non-derivation components is therefore the unique element of Unit. -/
def accPublic (_answers : List State) : Unit := ()

def AccSaltFree (D : R3Data) : Prop :=
  ∃ g : Nat → Nat → Unit → Bool, ∀ m k answers,
    D.acc m k answers = g m k (accPublic answers)

theorem acc_salt_free (D : R3Data) (h : AccSaltFree D)
    (m k : Nat) (a b : List State) : D.acc m k a = D.acc m k b := by
  obtain ⟨g, hg⟩ := h
  rw [hg, hg]

/-- Histories with the same call index select the same stopping attempt. -/
theorem accIdx_salt_free (D : R3Data) (h : AccSaltFree D)
    (m : Nat) (s s' : CallSeeds) (x y : History) :
    accIdx D.P D.acc m s x = accIdx D.P D.acc m s' y := by
  unfold accIdx
  apply congrArg (fun p : Nat → Bool => idxFrom p 0 7)
  funext k
  exact acc_salt_free D h m k _ _

theorem nAttempts_salt_free (D : R3Data) (h : AccSaltFree D)
    (t t' : RTape) (x y : History) (hl : x.replies.length = y.replies.length) :
    nAttempts D t x = nAttempts D t' y := by
  unfold nAttempts
  rw [hl]
  rw [accIdx_salt_free D h]

#print axioms acc_salt_free
#print axioms accIdx_salt_free
#print axioms nAttempts_salt_free
end AspisRR.RoundSalt138
end
