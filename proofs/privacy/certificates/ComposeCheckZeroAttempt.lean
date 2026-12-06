import ComposeCheckZeroBody
import ComposeCheckZeroFinish
import ComposeCheckZeroPrefix

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.ComposeTerminal31P PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Full attempt theorem from the arithmetic site facts. Every oracle,
prelude exit, helper pole, extra-mask refusal and query refusal is retained. -/
theorem attempt_no_checked_of_arithmetic {Z D : Type} (s : CallInputs21 Z D)
    (variant_added : s.variant = 2)
    (public_error_absent : ∀ lambda chi, s.helper lambda chi ≠ .error .publicError)
    (padding_added : ∀ (r : Ready21) lambda chi raw, s.helper lambda chi = .ok raw →
      ∃ hs, Semantic.applyPadding (s.padding r) raw = .ok hs ∧ hs.length = 1024 ∧ Semantic.sum hs = Semantic.zero)
    (boundaries_added : ∀ (mat : Material4) (alpha : List Q4), alpha.length < 10 →
      let a := liftArith421 s.arith4
      let z := a.columns mat
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning a z mat.semantic alpha) = true)
    (terminal_added : ∀ (mat : Material4) (alpha : List Q4), alpha.length = 10 →
      let a := liftArith421 s.arith4
      let z := a.columns mat
      a.terminalOk z mat.semantic alpha (expectedRunning a z mat.semantic alpha) = true)
    (weights_total_added : ∀ m k, s.arith5.weights m k ≠ none)
    (evaluation_total_added : ∀ q, s.arith5.evaluate q ≠ none)
    (H : Hash) (k : Nat) (store : Store) (tag : Terminal21) (checked : arithmeticClass31 tag) :
    (eval H (attemptCode21 s k store)).2.outcome ≠ .terminal tag := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let fixed := attemptInput27 H s k store
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb := attempt_body26 H s k store
  change eval H (attemptCode21 s k store) = (body.1,finishAttempt21 s d pad body.1 body.2) at hb
  rw [hb]
  apply finish_no_checked s d pad body.1 body.2
  · exact attempt_prefix_safe s k store H public_error_absent padding_added
  · exact (body_sum_checks_absent fixed d H
      (fun mat => boundaries_added (restrictMaterial4 mat))
      (fun mat => terminal_added (restrictMaterial4 mat))).1
  · exact (body_sum_checks_absent fixed d H
      (fun mat => boundaries_added (restrictMaterial4 mat))
      (fun mat => terminal_added (restrictMaterial4 mat))).2
  · intro op hop
    apply body_opening_safe fixed d H (by exact variant_added)
      (fun m q => weights_total_added (restrictOpening21 m) q) evaluation_total_added op hop
  · exact actual_no_missingData10 H fixed d
  · exact checked

#print axioms attempt_no_checked_of_arithmetic
end PTOP.ComposeCheckZero
end
