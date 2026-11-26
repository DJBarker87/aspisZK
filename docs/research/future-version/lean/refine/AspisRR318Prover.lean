import AspisRR318Execution

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round318
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




/-- Recompute the counted prefix, consuming previous reads by occurrence. -/
def prodNKAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) : RoundKS2.Adv :=
  fun L verdicts => bind (Round285.replay L
    (countedSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial verdicts.length))
    fun o => .done (o.getD fallback)

/-- Given the exact prior-log prefix, replay emits only the remaining reads and
    returns the selected input. -/
theorem prodNKAt_eval_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (L rest : List (Bytes × State)) (verdicts : List (Input × Bool)) (inp : Input)
    (hl : L ++ rest = (eval H (countedSegmentAt (Round196.sampleN tape)
      (Round196.callCodeN tape) Round155.tape Round155.tape D d C 0
      Round168.Fixed.initial verdicts.length)).1)
    (hi : (eval H (countedSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial verdicts.length)).2 = some inp) :
    eval H (prodNKAt tape C D d fallback L verdicts) = (rest, inp) := by
  have hr := Round285.replay_prefix H (countedSegmentAt (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D d C 0
    Round168.Fixed.initial verdicts.length) L rest hl
  simp only [prodNKAt, eval_bind, hr, hi, Option.getD, eval, List.append_nil]

def originProdNKAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) : OriginAdv :=
  fun L verdicts => bindOrigin (replayOrigin L
    (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial verdicts.length))
    fun o => .done (o.getD fallback)

theorem erase_originProdNKAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) :
    eraseAdv (originProdNKAt tape C D d fallback) = prodNKAt tape C D d fallback := by
  funext L verdicts
  simp only [eraseAdv, originProdNKAt, erase_bindOrigin, erase_replayOrigin,
    erase_originSegmentAt, eraseOrigin, prodNKAt]


theorem prodNKAt_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    prodNKAt tape C D AspisR33.dV_aspisR33 fallback = Round297.prodNK tape C D fallback := by
  funext L verdicts
  simp only [prodNKAt, countedSegmentAt_old, Round297.prodNK]

theorem originProdNKAt_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    originProdNKAt tape C D AspisR33.dV_aspisR33 fallback = originProdNK tape C D fallback := by
  funext L verdicts
  simp only [originProdNKAt, originSegmentAt_old, originProdNK]

#print axioms prodNKAt_eval_prefix
#print axioms erase_originProdNKAt
#print axioms prodNKAt_old
#print axioms originProdNKAt_old
end AspisRR.Round318
end
