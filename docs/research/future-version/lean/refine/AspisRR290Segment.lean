import AspisRR228View

/-! A selected submission boundary in the concrete campaign block decomposition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round290
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round226 AspisRR.Round228

/-- A selected submission block contains the actual verifier pass. -/
theorem good_selected (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (j : Nat)
    (h : GoodK tape D H (pre ++ KBlk.sub L inp ok V :: post) j) :
    (V, ok) = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp) := by
  induction pre generalizing j with
  | nil => exact h.1
  | cons b pre ih =>
    cases b with
    | adv a => exact ih j h
    | sub a i o v => exact ih j h.2
    | call s c v => exact ih (j+1) h.2.2.2.2.2.2

/-- The selected segment and verifier pass occur consecutively in the actual log. -/
theorem genNK_selected_segment {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        (run H (genNK tape C D)).1 = pre.flatMap KBlk.log ++ L ++ V ++ post.flatMap KBlk.log ∧
        (V, ok) = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp) := by
  obtain ⟨bs, lg, _, _, _, _, _, good⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, ?_⟩
  intro pre post L V inp ok eq
  constructor
  · rw [lg, eq]; simp [KBlk.log, List.flatMap_append, List.append_assoc]
  · apply good_selected tape D H pre post L V inp ok 0
    simpa only [← eq] using good

#print axioms good_selected
#print axioms genNK_selected_segment
end AspisRR.Round290
end
