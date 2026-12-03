import AspisRR296Segment
import AspisRR285Replay
import AspisRRKS2Campaign

/-! Occurrence-aware candidate campaign prover. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round297
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296

/-- Recompute the counted prefix, consuming previous reads by occurrence. -/
def prodNK {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) : RoundKS2.Adv :=
  fun L verdicts => bind (Round285.replay L
    (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial verdicts.length))
    fun o => .done (o.getD fallback)

/-- Given the exact prior-log prefix, replay emits only the remaining reads and
    returns the selected input. -/
theorem prodNK_eval_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (L rest : List (Bytes × State)) (verdicts : List (Input × Bool)) (inp : Input)
    (hl : L ++ rest = (eval H (countedSegment (Round196.sampleN tape)
      (Round196.callCodeN tape) Round155.tape Round155.tape D C 0
      Round168.Fixed.initial verdicts.length)).1)
    (hi : (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial verdicts.length)).2 = some inp) :
    eval H (prodNK tape C D fallback L verdicts) = (rest, inp) := by
  have hr := Round285.replay_prefix H (countedSegment (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0
    Round168.Fixed.initial verdicts.length) L rest hl
  simp only [prodNK, eval_bind, hr, hi, Option.getD, eval, List.append_nil]

/-- At the initial invocation, an existing submission is returned, and the
    selected verifier reads follow the prover reads in the full game. -/
theorem prodNK_first_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (hk : 0 < k) :
    ∃ inp tail,
      (eval H (prodNK tape C D fallback [] [])).2 = inp ∧
      (run H (genNK tape C D)).1 =
        (eval H (prodNK tape C D fallback [] [])).1 ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 ++ tail := by
  obtain ⟨inp, hi⟩ := countedSegment_present (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0
    Round168.Fixed.initial 0 H hk
  have he := prodNK_eval_prefix tape C D fallback H []
    (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial 0)).1 [] inp rfl hi
  obtain ⟨tail, ht⟩ := countedSegment_verifier_prefix (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0 [] [] 0
    Round168.Fixed.initial [] 0 H inp hi
  refine ⟨inp, tail, ?_, ?_⟩
  · rw [he]
  · simpa only [genNK, he] using ht

#print axioms prodNK_eval_prefix
#print axioms prodNK_first_boundary
end AspisRR.Round297
end
