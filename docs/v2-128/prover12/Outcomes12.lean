import Execution12
import Lanes12
import Withdrawal11

namespace V2.Prover12
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 V2.Prover10 V2.Prover11 V2.Prover7 V2.Prover8.Witness
open V2.Prover7.Withdrawal (stmt recovered statement master)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3.Campaign.Seeded.Online hiding body
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
attribute [local irreducible] Prover9.replayCall Prover9.sumCall AtSum

variable [t : Tape]

theorem without_replay (p : Exec ReplayIn) (h : ¬ ∃ r, p = .ok (.Ok r)) :
    @ReplayAt Unit alg stmt () p := by
  rcases V2.Prover8.Term.outcome p with e | ⟨_,e⟩ | ⟨x,e⟩
  · simp only [e,ReplayAt,Result.match.div]
  · simp only [e,ReplayAt,Result.match.fail]
  cases x with
  | Ok r => exact (h ⟨r,e⟩).elim
  | Err _ => simp only [e,ReplayAt,Result.match.ok]

theorem outcomes (lib : PinnedAt11 Tape.O) :
    (∃ r, Prover9.replayCall (old lib) = .ok (.Ok r)) ∨
    ∃ e, (e = .Rejected ∨ e = .Transcript) ∧
      Prover9.replayCall (old lib) = .ok (.Err e) ∧ trial (old lib) = .ok (.Err e) := by
  by_cases reached : ∃ r, Prover9.replayCall (old lib) = .ok (.Ok r)
  · exact .inl reached
  right
  obtain ⟨a,ms,run,_,h⟩ := @through_helpers t lib
  obtain ⟨o,step,answer⟩ := @Prover9.alternative t (old lib) (counts lib) a run
    ((rows_iff h).mpr all_lanes) (helper_sums h) (without_replay _ reached)
  obtain ⟨u,_,help,_,_,_,_,call⟩ := @first_tree t (old lib) (counts lib)
  have stop := replay_stops alg () (lo (old lib)) (hi (old lib)) u o (call.symm.trans step)
  have eq : Prover9.replayCall (old lib) =
      replayInput alg () stmt (lo (old lib)) (hi (old lib)) u := by
    rw [Prover9.replayCall,help,continueAt_ok]
  rw [← eq] at stop
  obtain ⟨e,herr,he⟩ := stop.resolve_left reached
  refine ⟨e,?_,herr,step.trans (congrArg Result.ok he)⟩
  rw [he] at answer
  simpa using answer

#print axioms outcomes
end
end V2.Prover12
