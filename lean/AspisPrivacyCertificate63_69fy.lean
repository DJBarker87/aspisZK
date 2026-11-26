import AspisPrivacyCertificate63_69fv
import AspisPrivacyCertificate63_69fs
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
/-- Arithmetic/opening read counts selected by the original actual path tag. -/
def lateTagCounts69 : PathClass21 → Nat × Nat
  | .inr (.inl (.boundary r)) => (3*r.val,0)
  | .inr (.inl .terminal) | .inl .extraMask9 => (30,0)
  | .inl .equalCirclePoints => (36,0)
  | .inr (.inl .weightsAllocation) => (36,7)
  | .inr (.inl .evaluationAllocation) => (36,10)
  | .inl .queryExhausted => (36,4*2^18+29)
  | .inl .traceGuard | .inl .guard4 | .inl .publicCheck | .inr (.inr ()) => (36,4*2^18+32)
  | _ => (0,0)
/-- Pure successful-prefix late count classifier. All ADDED facts are
local shape/recovery suppliers for the displayed original body. -/
theorem finish_success_late_counts69 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (p : Prelude.Result) (ready : Ready) (run : Semantic.Run) (sem : Semantic.Success)
    (prefix_added : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = (p,some run))
    (accepted_added : p.outcome = .Accepted ready)
    (success_added : run.outcome = .success sem)
    (defensive_added : (finishAttempt7 s.publicCheck d s.publicInput s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum rs o).outcome ≠ .privateCheckFailed .missingData)
    (variant_added : ∀ op, o.opening = some op → op.cut ≠ .variant)
    (opening_added : o.priorResult.cut ≠ .success → o.opening = none)
    (boundary_added : ∀ r, o.priorResult.cut = .sumcheck (.boundary r) → r < 10)
    (extra_added : ∀ r, o.priorResult.cut = .sumcheck (.extraMask r) → r = 9) :
    (arithmeticCount69 o.priorResult.cut,openingCount69 o.opening) =
      lateTagCounts69 (pathClass21 (finishAttempt21 s d pad rs o).outcome) := by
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
  | sumcheck why =>
    have hopen_added := opening_added (by rw [hc]; intro h; cases h)
    cases why with
    | boundary r => simp [hopen_added,arithmeticCount69,openingCount69,sumCount4,pathClass21,lateTagCounts69,Nat.mod_eq_of_lt (boundary_added r hc)]
    | terminal => simp [hopen_added,arithmeticCount69,openingCount69,sumCount4,pathClass21,lateTagCounts69]
    | extraMask r => simp [extra_added r hc,hopen_added,arithmeticCount69,openingCount69,sumCount4,pathClass21,lateTagCounts69]
  | equalCirclePoints =>
    have hopen_added := opening_added (by rw [hc]; intro h; cases h)
    simp [hopen_added,arithmeticCount69,openingCount69,pathClass21,lateTagCounts69]
  | success =>
    simp only [hc] at defensive_added ⊢
    cases ho : o.opening with
    | none => simp [ho] at defensive_added
    | some op =>
      cases hop : op.cut with
      | variant => exact False.elim (variant_added op ho hop)
      | weightsAllocation => simp [ho,hop,arithmeticCount69,openingCount69,addedSlots6,pathClass21,lateTagCounts69]
      | evaluationAllocation => simp [ho,hop,arithmeticCount69,openingCount69,addedSlots6,pathClass21,lateTagCounts69]
      | queryExhausted => simp [ho,hop,arithmeticCount69,openingCount69,addedSlots6,pathClass21,lateTagCounts69]
      | success =>
        simp only [ho,hop] at defensive_added ⊢
        cases hsc : o.priorResult.sumcheck <;> cases hcir : o.priorResult.circle <;>
          simp only [hsc,hcir] at defensive_added ⊢ <;> try {simp at defensive_added}
        rename_i sc circ
        cases hch : challenges7 sem sc circ op with
        | none => simp [hch] at defensive_added
        | some c =>
          simp only [hch]
          unfold postQuery21
          split_ifs <;> simp [hop,arithmeticCount69,openingCount69,addedSlots6,pathClass21,lateTagCounts69]
#print axioms finish_success_late_counts69
end PTOP.AspisPrivacyCertificate62
