import AspisPrivacyCertificate63_70iq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P PTOP.ComposeObligations26P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33 preludeCode

/-- A refusal fixes only the post-prelude tail. The complete physical prelude
remains the actual evaluated one, including both rejection samplers. -/
theorem native_refused_length70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (why : Refusal21)
    (refused_added : (eval H (attemptCode21 s k target)).2.outcome = .refused why) :
    (eval (nativeLabelHash36s H) (attempt33 s k target)).1.length =
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1.length + refusalTailLength70 why := by
  let b := backbone21 s
  let d := attemptData7 b.data k target
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  let p := (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2
  have summary := original_body_count70 s d H pad
  change body.1.length = (eval H (preludeProgram14m d s.publicInput)).1.length + prefixExtra70 p +
      arithmeticCount70 body.2.priorResult.cut + openingCount70 body.2.opening ∧
    (materialOfPrefix10 d s.publicInput p = none → body.2.priorResult.cut = .prefix) ∧
    (∀ n, body.2.priorResult.cut = .sumcheck (.extraMask n) → n = 9) ∧
    (body.2.opening ≠ none → body.2.priorResult.cut = .success) at summary
  have recovery := prefixRun7_identification9 d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = p at recovery
  have tag : (finishAttempt21 s d pad body.1 body.2).outcome = .refused why := by
    have identity := attempt_body26 H s k target
    rw [identity] at refused_added
    exact refused_added
  have scalar := refusal_scalar70 s d pad body.1 p body.2.priorResult body.2.opening why recovery
    (prefix_execution_shape70 d s.publicInput H s.helper pad b.encodeC2 b.maskSum)
    summary.2.1 summary.2.2.1 summary.2.2.2 tag
  have count : body.1.length = (eval H (preludeProgram14m d s.publicInput)).1.length + refusalTailLength70 why := by
    rw [summary.1]
    simpa only [Nat.add_assoc] using congrArg (fun n => (eval H (preludeProgram14m d s.publicInput)).1.length + n) scalar
  have lengthErase {O : Type} (q : Code33 O) :
      (eval (nativeLabelHash36s H) q).1.length = (eval H (erase33 q)).1.length := by
    have e := congrArg (fun r => r.1.length) (erase_eval36s H q)
    simpa only [List.length_map] using e.symm
  rw [lengthErase,erase_attempt33,attempt_body26,lengthErase]
  simpa only [body,b,d,pad,preludeProgram14m,labelledPrelude36s,erase_prelude33] using count

/-- Discharge the previously named open tail claim for the original adapter.
This is a post-prelude fact and does not supply class-only attempt lengths. -/
theorem rejected_attempt_tail70 {C D : Type} (s : CallInputs21 C D) : RejectedAttemptTailLength70 s := by
  intro H k target why refused_added
  have layout := native_attempt_length_layout70 H s k target
  rw [native_refused_length70 H s k target why refused_added] at layout
  exact (Nat.add_left_cancel layout).symm

#print axioms native_refused_length70
#print axioms rejected_attempt_tail70
end PTOP.AspisPrivacyCertificate62
