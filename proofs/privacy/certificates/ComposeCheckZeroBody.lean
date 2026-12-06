import ComposeCheckZeroConsume

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open PTOP.ComposeObligations26P
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- All sumcheck check-cuts are absent from the actual slice-6 body.
The missing-material prefix is left for the existing recovery theorem. -/
theorem body_sum_checks_absent {Z D : Type} (s : CallInputs7 Z D) (d : AttemptData) (H : Hash)
    (boundaries_added : ∀ (mat : Material4) (alpha : List Q4), alpha.length < 10 →
      let z := s.arith4.columns (restrictMaterial4 mat)
      s.arith4.boundaryOk (s.arith4.interpolate (s.arith4.roundValues z alpha alpha.length))
        (expectedRunning s.arith4 z mat.semantic alpha) = true)
    (terminal_added : ∀ (mat : Material4) (alpha : List Q4), alpha.length = 10 →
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
    rw [hm] at hc
    obtain ⟨o,path,ev⟩ := hc
    have good := sum_path_no_checks s.arith4 _ mat.semantic s.publicInput H
      (boundaries_added mat) (terminal_added mat) path rfl rfl rfl
    rw [ev]
    rcases good with hn | ⟨k,hk⟩
    · simp only [closedSuffix4,hn,finishCircle4]
      split <;> (constructor <;> simp)
    · simp only [closedSuffix4,hk,finishSum4]
      constructor <;> simp

/-- Every actually reached opening has the closed arithmetic form; allocation
failures and the defensive variant branch are excluded without assuming final success. -/
theorem body_opening_safe {Z D : Type} (s : CallInputs7 Z D) (d : AttemptData) (H : Hash)
    (variant_added : d.variant = 2)
    (weights_total_added : ∀ m k, s.arith5.weights m k ≠ none)
    (evaluation_total_added : ∀ q, s.arith5.evaluate q ≠ none)
    (op : OpeningResult6)
    (hop : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)).2.opening = some op) :
    op.cut = .queryExhausted ∨ op.cut = .success := by
  obtain ⟨m,ctx,seed,st,hm,he⟩ := body_opening26 H s d op hop
  rw [openingCode_eval,variant_added] at he
  rw [he]
  exact opening_only_query_or_success s.arith5 m s.publicInput H st (nonceId d.coins.1) ctx seed
    weights_total_added evaluation_total_added

#print axioms body_sum_checks_absent
#print axioms body_opening_safe
end PTOP.ComposeCheckZero
end
