import AspisRRSalt67Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt67
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt66

theorem campaign_game (node : NodeAddress) (D : R3Data) (tape : RTape)
    (K : Bytes → State) (adv : Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) :
    eval K (erase (VisitTrace.game (sampleR D.P D.acc tape) (callCodeI node D tape)
      Round155.tape Round155.tape adv j xs hs q h)) =
    eval K (erase (VisitTrace.game (sampleR D.P D.acc tape) (RoundSalt61.callCode node D tape)
      Round155.tape Round155.tape adv j xs hs q h)) := by
  rw [erase_game, erase_game]
  exact game_replay (sampleR D.P D.acc tape)
    (fun s x h => replyOnly (callCodeI node D tape s x h))
    (fun s x h => replyOnly (RoundSalt61.callCode node D tape s x h))
    Round155.tape Round155.tape K (fun s x h => campaign_call node D tape s x h K)
    adv j xs hs q h

theorem campaign_replay {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    ((run K (genR3I node D tape C dec)).1, (run K (genR3I node D tape C dec)).2.1) =
    ((run K (genR3Node node D tape C dec)).1, (run K (genR3Node node D tape C dec)).2.1) := by
  rw [run_projection, run_projection]
  simp only [genR3I, genR3Node, erase_experiment, AspisRR.experiment, eval_bind]
  rw [campaign_game]

#print axioms campaign_game
#print axioms campaign_replay
end AspisRR.RoundSalt67
end
