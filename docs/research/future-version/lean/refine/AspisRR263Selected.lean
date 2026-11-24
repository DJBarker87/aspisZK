import AspisRR263Attach
import AspisRRSalt3Run
import AspisRR228Class

/-! Pointwise selected-prefix attachment. The constructed prover depends on
 the observed run; no probability-law transport is claimed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round263
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisRR.Round196 AspisRR.Round226 AspisRR.Round228

/-- Replay the observed addresses and return the selected input. -/
def replay (before : List (Bytes × State)) (inp : Input) : Prover :=
  bind (AspisRR.RoundSalt3.readList (before.map Prod.fst)) (fun _ => .done inp)

theorem replay_eval (before : List (Bytes × State)) (inp : Input) (H : Bytes → State)
    (consistent : ∀ a u, (a,u) ∈ before → u = H a) :
    eval H (replay before inp) = (before, inp) := by
  have hm : (before.map Prod.fst).map (fun a => (a, H a)) = before := by
    induction before with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨a,u⟩
      simp only [List.map_cons]
      rw [consistent a u (by simp)]
      congr 1
      exact ih (fun a u h => consistent a u (by simp [h]))
  simp only [replay, eval_bind, AspisRR.RoundSalt3.readList_eval, eval, List.append_nil, hm]

theorem attach_selected_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        let before := pre.flatMap KBlk.log ++ L
        let P := replay before inp
        eval H P = (before, inp) ∧
        (∀ H', (eval H' P).1.length = before.length) ∧
        (eval H (AspisR33.FailureBound.expE D P)).1 = before ++ V ++ V ∧
        (eval H (AspisR33.FailureBound.expE D P)).2.2 = ok := by
  obtain ⟨bs, lg, _, _, _, _, _, good⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, ?_⟩
  intro pre post L V inp ok eq before P
  have full : (run H (genNK tape C D)).1 = before ++ (V ++ post.flatMap KBlk.log) := by
    rw [lg, eq]
    simp [before, KBlk.log, List.flatMap_append, List.append_assoc]
  have consistent := FS.eval_consistent H (erase (genNK tape C D))
  rw [← run_projection H (genNK tape C D)] at consistent
  have hp : eval H P = (before, inp) := by
    apply replay_eval
    intro a u mem
    apply consistent (a,u)
    rw [full]
    exact List.mem_append_left _ mem
  have hv := good_sub_splitK tape D H pre post L inp ok V 0 (by rw [← eq]; exact good)
  have he := exp_of_eval D P H before inp hp
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro H'
    simp [P, replay, eval_bind, AspisRR.RoundSalt3.readList_eval, eval]
  · rw [he.1, ← (congrArg Prod.fst hv)]
  · rw [he.2, ← (congrArg Prod.snd hv)]

#print axioms replay_eval
#print axioms attach_selected_prefix
end AspisRR.Round263
end
