import AspisRRSalt3Run
import AspisRR228View

/-! A pointwise replay of a selected prefix. The replay depends on the observed
prefix and input, so it is not an adaptive campaign-to-single-pass transport. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round262
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisRR.Round196 AspisRR.Round226 AspisRR.Round228

/-- Read the observed addresses in order and return the selected input. -/
def replayProver (before : List (Bytes × State)) (inp : Input) : Prover :=
  bind (AspisRR.RoundSalt3.readList (before.map Prod.fst)) (fun _ => .done inp)

theorem replayProver_eval (before : List (Bytes × State)) (inp : Input) (H : Bytes → State)
    (consistent : ∀ a u, (a,u) ∈ before → u = H a) :
    eval H (replayProver before inp) = (before, inp) := by
  have hm : (before.map Prod.fst).map (fun a => (a, H a)) = before := by
    induction before with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨a,u⟩
      simp only [List.map_cons]
      rw [consistent a u (by simp)]
      congr 1
      exact ih (fun a u h => consistent a u (by simp [h]))
  simp only [replayProver, eval_bind, AspisRR.RoundSalt3.readList_eval, eval,
    List.append_nil, hm]

theorem replayProver_budget (before : List (Bytes × State)) (inp : Input) (H : Bytes → State) :
    (eval H (replayProver before inp)).1.length = before.length := by
  simp [replayProver, eval_bind, AspisRR.RoundSalt3.readList_eval, eval]

/-- A selected submission prefix admits a pointwise replay with a uniform
read-count budget. This prover is constructed from the observed run. -/
theorem selected_prefix_replay {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        let before := pre.flatMap KBlk.log ++ L
        eval H (replayProver before inp) = (before, inp) ∧
        ∀ H', (eval H' (replayProver before inp)).1.length = before.length := by
  obtain ⟨bs, lg, _, _, _, _, _, _⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, ?_⟩
  intro pre post L V inp ok eq before
  have full : (run H (genNK tape C D)).1 = before ++ (V ++ post.flatMap KBlk.log) := by
    rw [lg, eq]
    simp [before, KBlk.log, List.flatMap_append, List.append_assoc]
  have consistent := FS.eval_consistent H (erase (genNK tape C D))
  rw [← run_projection H (genNK tape C D)] at consistent
  constructor
  · apply replayProver_eval
    intro a u mem
    apply consistent (a,u)
    rw [full]
    exact List.mem_append_left _ mem
  · exact fun H' => replayProver_budget before inp H'

#print axioms selected_prefix_replay
#print axioms replayProver_eval
#print axioms replayProver_budget
end AspisRR.Round262
end
