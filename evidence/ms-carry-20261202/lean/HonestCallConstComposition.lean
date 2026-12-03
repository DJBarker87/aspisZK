import HonestCallSumComposition

/-! The summed-charge composition with an explicit per-step local loss. The
Aspis comparison is stated at fixed phase capacities Q1 k, Q2 k, so its local
term is a number per cut rather than a function of the reached request. -/
set_option autoImplicit false
namespace HonestCall.RevSum
open HonestCall HonestCall.Rev2 HonestCall.RevPublic HonestCall.RevCanonical
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q] [DecidableEq A]
variable (points : Request → Q → Prop)
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (c : Ctx)
  (law : Law (Draw Secrets Q A Seed)) {K : Type} (keyBatch : (Nat → World) → Draw Secrets Q A Seed → Nat → List K)
  (initialKeys : Draw Secrets Q A Seed → List K)

noncomputable def OneCallConstAt (stepLoss : Nat → ℚ)
    (C : Campaign Public Witness Request Publication Q A Ctx) (horizon : Nat) : Prop :=
  ∀ k, k < horizon → ∀ test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
    distributionDistance
      (law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff (k+1)) c C d))))
      (law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff k) c C d)))) ≤
    stepLoss k + sumBad points RP E c law keyBatch initialKeys C k

theorem rmanyCall_const (stepLoss : Nat → ℚ) (C : Campaign Public Witness Request Publication Q A Ctx)
    (horizon : Nat) (one : OneCallConstAt points RP E c law keyBatch initialKeys stepLoss C horizon)
    (b : Budget) (hb : b.calls ≤ horizon)
    (hr : CampaignBudget RP.base E c law b .real C) :
    distributionDistance (law.mass (fun d => (execution RP.base E .real c C d).1.1 = true))
      (law.mass (fun d => (pexecution RP E .simulated c C d).result.1 = true)) ≤
    sumCalls stepLoss b.calls + sumCalls (sumBad points RP E c law keyBatch initialKeys C) b.calls := by
  let p := fun i => law.mass (fun d => (pscheduledExecution RP E (cutoff i) c C d).result.1 = true)
  have step : ∀ i, i < b.calls → distributionDistance (p i) (p (i+1)) ≤
      stepLoss i + sumBad points RP E c law keyBatch initialKeys C i := by
    intro i hi
    have h := one i (Nat.lt_of_lt_of_le hi hb) (fun z => z.1 = true)
    simpa only [distributionDistance, max_comm, p, pobservation] using h
  have chain := distance_chain p (fun i => stepLoss i +
    sumBad points RP E c law keyBatch initialKeys C i) b.calls step
  have sums : ∀ n, sumCalls (fun i => stepLoss i + sumBad points RP E c law keyBatch initialKeys C i) n =
      sumCalls stepLoss n + sumCalls (sumBad points RP E c law keyBatch initialKeys C) n := by
    intro n
    induction n with
    | zero => simp [sumCalls]
    | succ n ih => simp only [sumCalls, ih]; ring
  rw [sums] at chain
  have high : p b.calls = law.mass (fun d => (execution RP.base E .real c C d).1.1 = true) := by
    apply mass_congr_support
    intro d hd
    rw [phybrid_high RP E c law b C hr d hd]
  have low : p 0 = law.mass (fun d => (pexecution RP E .simulated c C d).result.1 = true) := by
    simp only [p, pexecution, hybrid_low_endpoint]
  rw [high, low] at chain
  unfold distributionDistance at chain ⊢
  rw [max_comm] at chain
  exact chain

end HonestCall.RevSum
#print axioms HonestCall.RevSum.rmanyCall_const
