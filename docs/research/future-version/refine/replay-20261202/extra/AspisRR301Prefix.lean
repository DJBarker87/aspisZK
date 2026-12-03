import AspisRR300Campaign

/-! Campaign boundary reads are ordered prefixes of the complete model run. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round301
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.Round297 AspisRR.Round300

/-- Each campaign entry records an ordered prefix of the model run, with the same submission and verdict. -/
theorem campaign_entry_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ L inp verdict tail,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[j]? = some (L, (inp, verdict)) ∧
      (run H (genNK tape C D)).1 = L ++ tail ∧
      (run H (genNK tape C D)).2.1.subs[j]? = some (inp, verdict) := by
  obtain ⟨inp, hi, hc⟩ := campaign_boundaries tape C D fallback H j hj
  obtain ⟨tail, ht⟩ := countedSegment_verifier_prefix (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0 [] [] 0
    Round168.Fixed.initial [] j H inp hi
  obtain ⟨pre, rest, hp, hs⟩ := countedSegment_submission (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0 [] [] 0
    Round168.Fixed.initial [] j H inp hi
  refine ⟨_, inp, _, tail, hc, ?_, ?_⟩
  · change (run H (gameNK (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 [] [] 0 Round168.Fixed.initial [])).1 = _
    simpa only [List.append_assoc] using ht
  · change (run H (gameNK (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 [] [] 0 Round168.Fixed.initial [])).2.1.subs[j]? = _
    simp only [List.nil_append] at hs
    rw [hs, ← hp]
    simp

#print axioms campaign_entry_prefix
end AspisRR.Round301
end
