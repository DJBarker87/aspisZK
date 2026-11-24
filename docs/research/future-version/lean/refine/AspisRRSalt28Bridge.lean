import AspisRRSalt28Run

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt28
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt25

theorem chain_reply (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (k : Nat) (y : Yc) (es : List SEvent) :
    bind (chain D tape x h k y es) (fun r => .done r.reply) =
    bind (chainProg D.tag TT3 (midC D h.replies.length)
      (addrC D tape h h.replies.length) updC (finC D tape x h) k y)
      (fun r => .done r.reply) := by
  rw [← plain_eq]
  unfold chain
  simp only [AspisRR.Round201.bind_assoc']
  exact execute_observation (step D tape h) (RoundSalt26.saves D tape h h.replies.length)
    (finC D tape x h) (fun r => r.reply) k y es

theorem genR3S'_erasure {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    erase (genR3S' D tape C dec) = erase (genR3 D tape C dec) := by
  unfold genR3S' genR3
  rw [erase_experiment, erase_experiment, erase_game, erase_game]
  have eq : (fun s x h => bind (callCode D tape s x h) (fun r => .done r.reply)) =
      (fun s x h => bind (callCodeR3 D tape s x h) (fun r => .done r.reply)) := by
    funext s x h
    exact chain_reply D tape x h _ _ _
  rw [eq]

#print axioms chain_reply
#print axioms genR3S'_erasure
end AspisRR.RoundSalt28
end
