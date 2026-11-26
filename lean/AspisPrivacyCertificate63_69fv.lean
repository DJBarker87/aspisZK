import AspisPrivacyCertificate63_69fp
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
/-- Tags confined to the semantic stop stage on actual nondefensive runs. -/
def SemanticTag69 : PathClass21 → Prop
  | .inl .helperPole | .inr (.inl .helperPublic) | .inr (.inl .padding)
  | .inr (.inl .helperLength) | .inr (.inl .helperSum) => True
  | _ => False

/-- Pure successful-prefix exclusion. ADDED premises describe the recovered
prefix and the original no-missing/variant facts at this same body. -/
theorem finish_success_not_semantic69 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (p : Prelude.Result) (ready : Ready) (run : Semantic.Run) (sem : Semantic.Success)
    (prefix_added : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = (p,some run))
    (accepted_added : p.outcome = .Accepted ready)
    (success_added : run.outcome = .success sem)
    (defensive_added : (finishAttempt7 s.publicCheck d s.publicInput s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum rs o).outcome ≠ .privateCheckFailed .missingData)
    (variant_added : ∀ op, o.opening = some op → op.cut ≠ .variant) :
    ¬ SemanticTag69 (pathClass21 (finishAttempt21 s d pad rs o).outcome) := by
  unfold finishAttempt21
  dsimp only
  rw [prefix_added,accepted_added]
  dsimp only
  rw [success_added]
  unfold finishAttempt7 at defensive_added
  dsimp only at defensive_added
  rw [prefix_added,accepted_added] at defensive_added
  dsimp only at defensive_added
  rw [success_added] at defensive_added
  cases hc : o.priorResult.cut with
  | «prefix» => simp [hc] at defensive_added
  | sumcheck why => cases why <;> simp [hc,pathClass21,SemanticTag69]
  | equalCirclePoints => simp [hc,pathClass21,SemanticTag69]
  | success =>
    simp only [hc] at *
    cases ho : o.opening with
    | none => simp [ho] at defensive_added
    | some op =>
      cases hop : op.cut with
      | variant => exact False.elim (variant_added op ho hop)
      | weightsAllocation => simp [ho,hop,pathClass21,SemanticTag69]
      | evaluationAllocation => simp [ho,hop,pathClass21,SemanticTag69]
      | queryExhausted => simp [ho,hop,pathClass21,SemanticTag69]
      | success =>
        simp only [ho,hop] at *
        cases hsc : o.priorResult.sumcheck <;> cases hcir : o.priorResult.circle <;>
          simp only [hsc,hcir] at * <;> try {simp at defensive_added}
        rename_i sc circ
        cases hch : challenges7 sem sc circ op with
        | none => simp [hch] at defensive_added
        | some c =>
          simp only [hch]
          unfold postQuery21
          split_ifs <;> simp [pathClass21,SemanticTag69]
#print axioms finish_success_not_semantic69
end PTOP.AspisPrivacyCertificate62
