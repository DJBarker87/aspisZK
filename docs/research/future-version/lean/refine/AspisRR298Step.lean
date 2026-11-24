import AspisRR298Segment

/-! Replay at a consecutive submission boundary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round298
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.Round297

theorem prodNK_next_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (i : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i + 1)
    (hi : (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i + 1 < k) :
    ∃ rest next,
      (eval H (prodNK tape C D fallback
        ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
         (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) verdicts)) = (rest, next) ∧
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))).1 =
        ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
         (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) ++ rest ∧
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))).2 = some next := by
  obtain ⟨rest, hr⟩ := counted_next_prefix (Round196.sampleN tape) (Round196.callCodeN tape)
    Round155.tape Round155.tape D C 0 Round168.Fixed.initial i H inp hi
  obtain ⟨next, hn⟩ := countedSegment_present (Round196.sampleN tape) (Round196.callCodeN tape)
    Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1) H hk
  refine ⟨rest, next, ?_, ?_, hn⟩
  · apply prodNK_eval_prefix tape C D fallback H _ rest verdicts next
    · simpa only [hv, List.append_assoc] using hr.symm
    · simpa only [hv] using hn
  · simpa only [List.append_assoc] using hr

#print axioms prodNK_next_boundary
end AspisRR.Round298
end
