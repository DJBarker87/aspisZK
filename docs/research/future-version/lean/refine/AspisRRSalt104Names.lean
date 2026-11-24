import AspisRRSalt102Coordinate
import AspisRRSalt101Visible

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt104
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt13
open AspisRR.RoundSalt46 AspisRR.RoundSalt74

/-- The log of the sampler for one campaign call. -/
def samplerLog (D : R3Data) (tape : RTape) (K : Bytes → State) (m : Nat) : List (Bytes × State) :=
  (eval K (sampleR D.P D.acc tape m 0)).1

/-- The complete observation log of the installed nodeC campaign. -/
def campaignLog {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) : List (Bytes × State) :=
  (run K (genI nodeC D tape C dec)).1

/-- A saved stage leaf has one bounded sampler coordinate with a populated entry. -/
theorem saved_sampler_coordinate {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      l.instanceId = ⟨8 * m + j.val / 3, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩⟩ ∧
      l.position = i.val ∧ m = v.history.replies.length ∧
      l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ samplerLog D tape K m := by
  exact RoundSalt102.saved_stage_salt_coordinate D tape C dec K v hv t l saved

/-- The saved salt's bounded sampler coordinate also appears in the campaign log. -/
theorem saved_campaign_coordinate {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      m = v.history.replies.length ∧ l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ campaignLog D tape C dec K := by
  exact RoundSalt101.saved_salt_visible D tape C dec K v hv t l saved

#print axioms saved_sampler_coordinate
#print axioms saved_campaign_coordinate
end AspisRR.RoundSalt104
end
