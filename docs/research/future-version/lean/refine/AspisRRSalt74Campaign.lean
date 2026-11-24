import AspisRRSalt74Identification
import AspisRRSalt71Visit
import AspisRRSalt67End

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt74
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt61 AspisRR.RoundSalt65
open AspisRR.RoundSalt68 AspisRR.RoundSalt70

def callCode (node : NodeAddress) (D : R3Data) (tape : RTape) :
    Fin 1 → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => installedCall node D tape x h 18 (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩

def genI {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment dec (terminal node)
    (VisitTrace.game (sampleR D.P D.acc tape) (callCode node D tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

attribute [local irreducible] installedCall stageLists RoundSalt61.callCode

theorem call_reply (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    eval K (RoundSalt67.replyOnly (installedCall node D tape x h height k y)) =
    eval K (RoundSalt67.replyOnly (plain node D tape x h height k y)) := by
  rw [RoundSalt67.replyOnly_eval, RoundSalt67.replyOnly_eval]
  have e := installedCall_replay node D tape x h K height k y
  exact Prod.ext e.1 (congrArg (fun r => r.reply) e.2)

theorem campaign_call (node : NodeAddress) (D : R3Data) (tape : RTape)
    (s : Fin 1) (x : Public) (h : History) (K : Bytes → State) :
    eval K (RoundSalt67.replyOnly (callCode node D tape s x h)) =
      eval K (RoundSalt67.replyOnly (RoundSalt61.callCode node D tape s x h)) := by
  have e := call_reply node D tape x h K 18 (3 * nAttempts D tape h) ⟨0,0,0,[]⟩
  rw [plain_campaign] at e
  simpa only [callCode, RoundSalt61.callCode] using e

theorem campaign_game (node : NodeAddress) (D : R3Data) (tape : RTape)
    (K : Bytes → State) (adv : Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) :
    eval K (erase (VisitTrace.game (sampleR D.P D.acc tape) (callCode node D tape)
      Round155.tape Round155.tape adv j xs hs q h)) =
    eval K (erase (VisitTrace.game (sampleR D.P D.acc tape) (RoundSalt61.callCode node D tape)
      Round155.tape Round155.tape adv j xs hs q h)) := by
  rw [erase_game, erase_game]
  exact RoundSalt67.game_replay (sampleR D.P D.acc tape)
    (fun s x h => RoundSalt67.replyOnly (callCode node D tape s x h))
    (fun s x h => RoundSalt67.replyOnly (RoundSalt61.callCode node D tape s x h))
    Round155.tape Round155.tape K (fun s x h => campaign_call node D tape s x h K)
    adv j xs hs q h

theorem campaign_replay {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    ((run K (genI node D tape C dec)).1, (run K (genI node D tape C dec)).2.1) =
    ((run K (genPlain node D tape C dec)).1, (run K (genPlain node D tape C dec)).2.1) := by
  rw [run_projection, run_projection]
  simp only [genI, genPlain, erase_experiment, AspisRR.experiment, eval_bind]
  rw [campaign_game]

theorem visit_events {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) :
    v.call.privateRun.events = appendShifted []
      (stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩) := by
  have good : RoundSalt71.Calls K (fun x h => callCode nodeC D tape 0 x h) (genI nodeC D tape C dec) := by
    unfold genI VisitTrace.experiment
    apply RoundSalt71.calls_seq
    · exact RoundSalt71.calls_game K _ _ _ _ _ _ _ _ _ _
    · apply RoundSalt71.calls_lift
      trivial
  have e := congrArg (fun c : JointCall SRun => c.privateRun.events)
    (RoundSalt71.calls_member K _ _ good v hv)
  simp only [callCode] at e
  exact e.trans (installed_events D tape v.publicInput v.history K 18
    (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩)

#print axioms call_reply
#print axioms campaign_call
#print axioms campaign_game
#print axioms campaign_replay
#print axioms visit_events
end AspisRR.RoundSalt74
end
