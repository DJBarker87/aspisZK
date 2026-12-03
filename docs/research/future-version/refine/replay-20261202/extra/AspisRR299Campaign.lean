import AspisRR298Step

/-! The campaign step at a counted boundary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round299
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.Round297 AspisRR.Round298

theorem campaign_next_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (i m : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i + 1)
    (hi : (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i + 1 < k) :
    ∃ rest next,
      let L := (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
      let N := (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))).1
      let v := (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).2
      N = L ++ rest ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        (m+1) L verdicts)).2.head? =
          some (N ++ (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).1, (next, v)) := by
  obtain ⟨rest, next, he, hn, hp⟩ := prodNK_next_boundary tape C D fallback H i verdicts inp hv hi hk
  refine ⟨rest, next, hn, ?_⟩
  simp only [RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
    AspisR33.HitMass.original_eval, he, eval, List.append_nil, List.head?_cons]
  rw [hn]
  simp only [List.append_assoc]

/-- The actual campaign recursion advances to the next counted boundary. -/
theorem campaign_next_step {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (i m : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i + 1)
    (hi : (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i + 1 < k) :
    ∃ rest next,
      let L := (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
      let N := (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))).1
      let V := eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)
      N = L ++ rest ∧
      eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        (m+1) L verdicts) =
        (rest ++ V.1 ++ (eval H (RoundKS2.camp D AspisR33.dV_aspisR33
          (prodNK tape C D fallback) m (N ++ V.1) (verdicts ++ [(next, V.2)]))).1,
         (N ++ V.1, (next, V.2)) :: (eval H (RoundKS2.camp D AspisR33.dV_aspisR33
          (prodNK tape C D fallback) m (N ++ V.1) (verdicts ++ [(next, V.2)]))).2) := by
  obtain ⟨rest, next, he, hn, hp⟩ := prodNK_next_boundary tape C D fallback H i verdicts inp hv hi hk
  refine ⟨rest, next, hn, ?_⟩
  simp only [RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
    AspisR33.HitMass.original_eval, he, eval, List.append_nil]
  rw [hn]
  simp only [List.append_assoc]

#print axioms campaign_next_step
#print axioms campaign_next_boundary
end AspisRR.Round299
end
