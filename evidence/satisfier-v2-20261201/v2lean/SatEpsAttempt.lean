import SatEpsHelper
import ComposeCheckZeroAttempt
import ComposeCheckZeroBody

/-! Self-check bound, step 2b. body_sum_checks_absent and
attempt_no_checked_of_arithmetic with the boundary and terminal premises
required only at materials whose own helper call succeeded. The proofs are
those of the existing theorems with one extra argument at the single use. -/
noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open PTOP.ComposeObligations26P PTOP.ComposeTerminal31P PTOP.ComposeArithmetic27P
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

theorem body_sum_checks_absent_clear {Z D : Type} (s : CallInputs7 Z D) (d : AttemptData) (H : Hash)
    (boundaries_added : ∀ (mat : Material4) (alpha : List Q4),
      (∃ raw, s.helper mat.semantic.lambda mat.semantic.chi = .ok raw) → alpha.length < 10 →
      let z := s.arith4.columns (restrictMaterial4 mat)
      s.arith4.boundaryOk (s.arith4.interpolate (s.arith4.roundValues z alpha alpha.length))
        (expectedRunning s.arith4 z mat.semantic alpha) = true)
    (terminal_added : ∀ (mat : Material4) (alpha : List Q4),
      (∃ raw, s.helper mat.semantic.lambda mat.semantic.chi = .ok raw) → alpha.length = 10 →
      let z := s.arith4.columns (restrictMaterial4 mat)
      s.arith4.terminalOk z mat.semantic alpha (expectedRunning s.arith4 z mat.semantic alpha) = true) :
    let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)
    (∀ k, body.2.priorResult.cut ≠ .sumcheck (.boundary k)) ∧
      body.2.priorResult.cut ≠ .sumcheck .terminal := by
  dsimp only
  rw [six_priorResult26]
  let p := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum)
  have hc := honestCode4_closed (fun _ : Unit => d) () s.publicInput s.history H
    s.helper s.padding s.encodeC2 s.maskSum s.arith4
  change (match prefixMaterial4 d s.publicInput p.1 s.helper s.padding s.encodeC2 s.maskSum with
    | none => _ | some _ => _) at hc
  cases hm : prefixMaterial4 d s.publicInput p.1 s.helper s.padding s.encodeC2 s.maskSum with
  | none =>
    rw [hm] at hc
    rw [hc]
    constructor <;> simp
  | some mat =>
    have hok := prefixMaterial4_helper_ok d s.publicInput p.1 s.helper s.padding s.encodeC2 s.maskSum mat hm
    rw [hm] at hc
    obtain ⟨o,path,ev⟩ := hc
    have good := sum_path_no_checks s.arith4 _ mat.semantic s.publicInput H
      (fun alpha hl => boundaries_added mat alpha hok hl) (fun alpha hl => terminal_added mat alpha hok hl) path rfl rfl rfl
    rw [ev]
    rcases good with hn | ⟨k,hk⟩
    · simp only [closedSuffix4,hn,finishCircle4]
      split <;> (constructor <;> simp)
    · simp only [closedSuffix4,hk,finishSum4]
      constructor <;> simp

theorem attempt_no_checked_of_arithmetic_clear {Z D : Type} (s : CallInputs21 Z D)
    (variant_added : s.variant = 2)
    (public_error_absent : ∀ lambda chi, s.helper lambda chi ≠ .error .publicError)
    (padding_added : ∀ (r : Ready21) lambda chi raw, s.helper lambda chi = .ok raw →
      ∃ hs, Semantic.applyPadding (s.padding r) raw = .ok hs ∧ hs.length = 1024 ∧
        Semantic.sum hs = Semantic.zero)
    (boundaries_added : ∀ (mat : Material4) (alpha : List Q4),
      (∃ raw, s.helper mat.semantic.lambda mat.semantic.chi = .ok raw) → alpha.length < 10 →
      let a := liftArith421 s.arith4
      let z := a.columns mat
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning a z mat.semantic alpha) = true)
    (terminal_added : ∀ (mat : Material4) (alpha : List Q4),
      (∃ raw, s.helper mat.semantic.lambda mat.semantic.chi = .ok raw) → alpha.length = 10 →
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
  have hsum := body_sum_checks_absent_clear fixed d H
    (fun mat alpha hc hl => boundaries_added (restrictMaterial4 mat) alpha hc hl)
    (fun mat alpha hc hl => terminal_added (restrictMaterial4 mat) alpha hc hl)
  apply finish_no_checked s d pad body.1 body.2
  · exact attempt_prefix_safe s k store H public_error_absent padding_added
  · exact hsum.1
  · exact hsum.2
  · intro op hop
    apply body_opening_safe fixed d H (by exact variant_added)
      (fun m q => weights_total_added (restrictOpening21 m) q) evaluation_total_added op hop
  · exact actual_no_missingData10 H fixed d
  · exact checked

#print axioms body_sum_checks_absent_clear
#print axioms attempt_no_checked_of_arithmetic_clear
end PTOP.ComposeCheckZero
end
