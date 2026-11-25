import AspisRR314Boundary
import AspisRR298Segment

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round314
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.Round297
open AspisRR.Round298 AspisRR.RoundKSC2 AspisRR.Round312

/-- Replay of a genuine prefix consumes it, retaining the marked suffix. -/
theorem replayOrigin_prefix {O : Type} (H : Bytes → State) (p : OriginProgram O)
    (L tail : List (Bytes × State))
    (h : L ++ tail = (originEval H p).1.map Prod.snd) :
    ((originEval H (replayOrigin L p)).1.map Prod.snd,
      (originEval H (replayOrigin L p)).2) = (tail, (originEval H p).2) := by
  have he := eraseOrigin_eval H p
  have hr := Round285.replay_prefix H (eraseOrigin p) L tail (by simpa only [he] using h)
  rw [← erase_replayOrigin, eraseOrigin_eval, he] at hr
  exact hr

/-- At consecutive actual boundaries replay consumes the earlier marked segment
and its verifier reads before emitting the remaining marked reads. -/
theorem replayOrigin_next_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (inp : Input)
    (hi : (originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp) :
    ∃ tail,
      let p := originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial i
      let next := originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1)
      let prior := (originEval H p).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
      ((originEval H (replayOrigin prior next)).1.map Prod.snd,
        (originEval H (replayOrigin prior next)).2) = (tail, (originEval H next).2) ∧
      prior ++ tail = (originEval H next).1.map Prod.snd := by
  have he := eraseOrigin_eval H (originSegment (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)
  rw [erase_originSegment] at he
  have hn := eraseOrigin_eval H (originSegment (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))
  rw [erase_originSegment] at hn
  have hi' : (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp := by
    simpa only [he] using hi
  obtain ⟨tail, ht⟩ := counted_next_prefix (Round196.sampleN tape) (Round196.callCodeN tape)
    Round155.tape Round155.tape D C 0 Round168.Fixed.initial i H inp hi'
  have ht' : ((originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1.map Prod.snd ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) ++ tail =
      (originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))).1.map Prod.snd := by
    simpa only [he, hn, List.append_assoc] using ht.symm
  exact ⟨tail, replayOrigin_prefix H _ _ tail ht', ht'⟩

#print axioms replayOrigin_prefix
#print axioms replayOrigin_next_boundary
end AspisRR.Round314
end
