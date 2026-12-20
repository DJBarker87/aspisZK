import E2EPortHNightCampaignStage2
import E2ECostKBound

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustFinal AspisE2E.CostK

/-- Evaluate the model program for its history and supply the independent
feedback bit at its leaf. This changes no issued model queries. -/
def withFeedback {I A C : Type} (V : C → Program I A Bool) (R : C → Bool)
    (c : C) : Program I A Bool :=
  bind (V c) fun _ => .done (R c)

private theorem eval_withFeedback {I A C : Type} (V : C → Program I A Bool)
    (R : C → Bool) (H : I → A) (c : C) :
    eval H (withFeedback V R c) = ((eval H (V c)).1, R c) := by
  simp only [withFeedback, eval_bind, eval, List.append_nil]

private theorem model_feedback_shadow {I A C : Type} [DecidableEq I]
    (V : C → Program I A Bool) (R : C → Bool)
    (adv : Adversary I A C) (H : I → A) (k : Nat)
    (own full : Log I A) (hist : List (C × Bool)) :
    (eval H (simulate (withFeedback V R) id adv k own full hist)).2 =
      shadow V R adv H k own full hist := by
  induction k generalizing own full hist with
  | zero => rfl
  | succ n ih =>
    simp only [simulate, shadow, eval_bind, OracleProgramRecording.eval_record,
      eval_withFeedback, eval, id_eq, ih]

/-- Two evaluators with the same per-context feedback have equal
adversary read counts for any common prefix. The evaluators' own histories
may be different. -/
private theorem feedback_ownReads {I A C O : Type} [DecidableEq I]
    (V : C → Program I A O) (bit : O → Bool)
    (W : C → Program I A Bool) (adv : Adversary I A C) (H : I → A)
    (feedback : ∀ c, bit (eval H (V c)).2 = (eval H (W c)).2)
    (k : Nat) (own : Log I A) (hist : List (C × Bool)) :
    ownReads V bit adv H k own hist = ownReads W id adv H k own hist := by
  induction k generalizing own hist with
  | zero => rfl
  | succ n ih => simp only [ownReads, feedback, id_eq, ih]

private theorem feedback_view {I A C O : Type} [DecidableEq I]
    (V : C → Program I A O) (bit : O → Bool)
    (W : C → Program I A Bool) (adv : Adversary I A C) (H : I → A)
    (feedback : ∀ c, bit (eval H (V c)).2 = (eval H (W c)).2)
    (k : Nat) (own fullA fullB : Log I A) (hist : List (C × Bool)) :
    ((eval H (simulate V bit adv k own fullA hist)).2.map
      (fun r => (r.context, bit r.reply))) =
    ((eval H (simulate W id adv k own fullB hist)).2.map
      (fun r => (r.context, r.reply))) := by
  induction k generalizing own fullA fullB hist with
  | zero => rfl
  | succ n ih =>
    simp only [simulate, eval_bind, OracleProgramRecording.eval_record,
      eval, List.map_cons, feedback, id_eq]
    exact congrArg (List.cons _) (ih _ _ _ _)

/-- A fixed adversary evaluates translated Stage2 at each submitted context,
then uses that evaluation's bit to select its next round. The translated
outcomes and cumulative issued histories remain available in the records. -/
def stage2Campaign (adv : Adversary Bytes State EntryContext) (k : Nat) :=
  simulate stage2Reads stage2Bit adv k [] [] []

theorem stage2Campaign_view (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State) (k : Nat) :
    ((eval H (stage2Campaign adv k)).2.map (fun r => (r.context, stage2Bit r.reply))) =
      (campaignRunsV D d adv k H).map (fun r => (r.context, r.reply)) := by
  let W := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
  let model := withFeedback W (rustVerdict H)
  have feedback (c : EntryContext) :
      stage2Bit (eval H (stage2Reads c)).2 = (eval H (model c)).2 := by
    rw [stage2Reads_bit D d ContractAny, eval_withFeedback]
  unfold stage2Campaign
  rw [feedback_view stage2Reads stage2Bit model adv H feedback, model_feedback_shadow]
  rfl

/-- The exact common adversary charge and the separate translated Stage2
charge. The prior universal soundness budget may pay the common charge.
It still quantifies over verifier programs beyond this feedback path. -/
theorem stage2Campaign_account (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State) (k : Nat) :
    let W := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
    let model := withFeedback W (rustVerdict H)
    (eval H (stage2Campaign adv k)).1.length =
      ownReads model id adv H k [] [] + verifierReads stage2Reads stage2Bit adv H k [] [] ∧
    verifierReads stage2Reads stage2Bit adv H k [] [] ≤ k * 1585 := by
  intro W model
  have feedback (c : EntryContext) :
      stage2Bit (eval H (stage2Reads c)).2 = (eval H (model c)).2 := by
    rw [stage2Reads_bit D d ContractAny, eval_withFeedback]
  constructor
  · rw [stage2Campaign, simulation_reads, feedback_ownReads _ _ model adv H feedback]
  · exact verifier_reads_le _ _ _ _ _ (fun c => (stage2Reads_spec H c).2) _ _ _

#print axioms stage2Campaign_view
#print axioms stage2Campaign_account

end AspisE2E.PortH.Night.Sha
