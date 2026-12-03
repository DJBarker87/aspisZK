import AspisRR318Step
import AspisRR320Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316 AspisRR.Round318




/-- Recompute the counted prefix using the parameterised tree, frame recovery and replay.
Previous reads are consumed by occurrence. -/
def prodNK (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) : RoundKS2.Adv :=
  fun L verdicts => bind (Round285.replay L
    (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial verdicts.length))
    fun o => .done (o.getD fallback)

/-- Given the exact prior-log prefix, replay emits only the remaining reads and
    returns the selected input. -/
theorem prodNK_eval_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (L rest : List (Bytes × State)) (verdicts : List (Input × Bool)) (inp : Input)
    (hl : L ++ rest = (eval H (countedSegmentAt (Round196.sampleN tape)
      (callCodeN node tape) Round155.tape Round155.tape D d C 0
      Round168.Fixed.initial verdicts.length)).1)
    (hi : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial verdicts.length)).2 = some inp) :
    eval H (prodNK node tape C D d fallback L verdicts) = (rest, inp) := by
  have hr := Round285.replay_prefix H (countedSegmentAt (Round196.sampleN tape)
    (callCodeN node tape) Round155.tape Round155.tape D d C 0
    Round168.Fixed.initial verdicts.length) L rest hl
  simp only [prodNK, eval_bind, hr, hi, Option.getD, eval, List.append_nil]

def originProdNK (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) : OriginAdv :=
  fun L verdicts => bindOrigin (replayOrigin L
    (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial verdicts.length))
    fun o => .done (o.getD fallback)

theorem erase_originProdNK (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) :
    eraseAdv (originProdNK node tape C D d fallback) = prodNK node tape C D d fallback := by
  funext L verdicts
  simp only [eraseAdv, originProdNK, erase_bindOrigin, erase_replayOrigin,
    erase_originSegmentAt, eraseOrigin, prodNK]


def genNK (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :=
  gameNKAt (Round196.sampleN tape) (callCodeN node tape) Round155.tape Round155.tape D d
    C 0 [] [] 0 Round168.Fixed.initial []

def AdvBudgetNK (node : NodeAddress) {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (Q_H : Nat) : Prop :=
  ∀ (t : Fin n → State), Function.Injective t → ∀ H : Bytes → State,
    askReadsAt (Round196.sampleN (Round196.extTape t)) (callCodeN node (Round196.extTape t))
      Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial ≤ Q_H

abbrev markedPrefix (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Nat) :=
  originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
    Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i

theorem prodNK_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) :
    prodNK Fixed.nodeAddress tape C D d fallback = Round318.prodNKAt tape C D d fallback := by
  funext L verdicts
  simp only [prodNK, Round318.prodNKAt, callCodeN_old]

theorem originProdNK_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) :
    originProdNK Fixed.nodeAddress tape C D d fallback =
      Round318.originProdNKAt tape C D d fallback := by
  funext L verdicts
  simp only [originProdNK, Round318.originProdNKAt, callCodeN_old]

theorem genNK_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    genNK Fixed.nodeAddress tape C D d = Round318.genNKAt tape C D d := by
  simp only [genNK, Round318.genNKAt, callCodeN_old]

theorem AdvBudgetNK_old {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (Q_H : Nat) :
    AdvBudgetNK Fixed.nodeAddress C D d Q_H ↔ Round318.AdvBudgetNKAt C D d Q_H := by
  simp only [AdvBudgetNK, Round318.AdvBudgetNKAt, callCodeN_old]

#print axioms prodNK_eval_prefix
#print axioms erase_originProdNK
#print axioms prodNK_old
#print axioms originProdNK_old
#print axioms genNK_old
#print axioms AdvBudgetNK_old
end AspisRR.Round320
end
