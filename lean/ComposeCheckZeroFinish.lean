import ComposeCheckZeroCore

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.ComposeTerminal31P
open AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Small outcome-classification core. All hypotheses concern reached data,
except the already established absence of defensive malformed-data branches.
No hypothesis asserts the desired checked-cut conclusion. -/
theorem finish_no_checked {Z D : Type} (s : CallInputs21 Z D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × AspisV8R19.SourceDuplexStep.State)) (o : Result6)
    (semantic_safe : ∀ run,
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).2 = some run →
      run.outcome = .stopped (.helper .activePole) ∨ ∃ sem, run.outcome = .success sem)
    (boundary_safe : ∀ k, o.priorResult.cut ≠ .sumcheck (.boundary k))
    (terminal_safe : o.priorResult.cut ≠ .sumcheck .terminal)
    (opening_safe : ∀ op, o.opening = some op → op.cut = .queryExhausted ∨ op.cut = .success)
    (missing_safe : (finishAttempt7 s.publicCheck d s.publicInput s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum rs o).outcome ≠ .privateCheckFailed .missingData)
    (tag : Terminal21) (checked : arithmeticClass31 tag) :
    (finishAttempt21 s d pad rs o).outcome ≠ .terminal tag := by
  unfold finishAttempt21 finishAttempt7 at *
  dsimp only at *
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ha : p.1.outcome with
  | Rejected why =>
    cases why <;> cases tag <;> simp_all [preludeFailure21, arithmeticClass31]
  | Accepted ready =>
    cases hr : p.2 with
    | none => simp_all
    | some run =>
      rcases semantic_safe run hr with pole | ⟨sem,success⟩
      · simp [ha, hr, pole, semanticFailure21]
      · simp only [ha, hr, success] at missing_safe ⊢
        cases hc : o.priorResult.cut with
        | «prefix» => simp_all
        | sumcheck why =>
          cases why with
          | boundary k => exact False.elim (boundary_safe k hc)
          | terminal => exact False.elim (terminal_safe hc)
          | extraMask k => simp [hc]
        | equalCirclePoints => simp [hc]
        | success =>
          simp only [hc] at missing_safe ⊢
          cases hop : o.opening with
          | none => simp_all
          | some op =>
            rcases opening_safe op hop with query | successop
            · simp [hop,query]
            · simp only [hop,successop] at missing_safe ⊢
              cases hsc : o.priorResult.sumcheck with
              | none => simp_all
              | some sc =>
                cases hcir : o.priorResult.circle with
                | none => simp_all
                | some circ =>
                  simp only [hsc,hcir] at missing_safe ⊢
                  cases hch : challenges7 sem sc circ op with
                  | none => simp_all
                  | some c =>
                    simp only [hch]
                    unfold postQuery21
                    split
                    · simp
                    · split
                      · simp
                      · split <;> simp

#print axioms finish_no_checked
end PTOP.ComposeCheckZero
end
