import HonestCallConstComposition

/-! Many-payment composition for EVERY test on the full public observation
(final bit and visible log), as the redirect-resistance lane consumes it. Each
hybrid step is already stated for an arbitrary test; the endpoints are
identified as complete runs, not only final bits. Two forms: for the canonical
interface obligation (RManyCallPrivacyTest) and for a per-campaign obligation
with an arbitrary per-cut charge (used by the Aspis instance). The final-bit
theorems follow as corollaries. -/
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

/-- The high endpoint as a COMPLETE run on the law's support. -/
theorem phybrid_high_full (b : Budget) (C : Campaign Public Witness Request Publication Q A Ctx)
    (hb : CampaignBudget RP.base E c law b .real C) (d : Draw Secrets Q A Seed)
    (hd : d ∈ law.weights.map Prod.fst) :
    pscheduledExecution RP E (cutoff b.calls) c C d = pexecution RP E .real c C d := by
  have hreal := pexecution_real RP E c C d
  have hcount : 0 + requestCount (entries (pexecution RP E .real c C d).journal) ≤ b.calls := by
    rw [hreal.2.1, Nat.zero_add, requestCount_positions]
    exact (hb d hd).2.2
  exact pscheduled_cutoff_real RP E d d.oracle b.calls C c RP.base.initial RP.base.simInitial 0 0 0
    OracleState.empty rfl hcount

/-- Telescoping for an arbitrary test, from per-cut bounds below the budget. -/
theorem telescope_test (step : Nat → ℚ) (b : Budget) (C : Campaign Public Witness Request Publication Q A Ctx)
    (hr : CampaignBudget RP.base E c law b .real C)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop)
    (one : ∀ k, k < b.calls →
      distributionDistance
        (law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff (k+1)) c C d))))
        (law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff k) c C d)))) ≤ step k) :
    distributionDistance (law.mass (fun d => test (pobservation (pexecution RP E .real c C d))))
      (law.mass (fun d => test (pobservation (pexecution RP E .simulated c C d)))) ≤ sumCalls step b.calls := by
  let pp := fun i => law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff i) c C d)))
  have stp : ∀ i, i < b.calls → distributionDistance (pp i) (pp (i+1)) ≤ step i := by
    intro i hi
    have h := one i hi
    unfold distributionDistance at h ⊢
    rw [max_comm]; exact h
  have chain := distance_chain pp step b.calls stp
  have high : pp b.calls = law.mass (fun d => test (pobservation (pexecution RP E .real c C d))) := by
    apply mass_congr_support
    intro d hd
    rw [phybrid_high_full RP E c law b C hr d hd]
  have low : pp 0 = law.mass (fun d => test (pobservation (pexecution RP E .simulated c C d))) := by
    simp only [pp, pexecution, hybrid_low_endpoint]
  rw [high, low] at chain
  unfold distributionDistance at chain ⊢
  rw [max_comm] at chain
  exact chain

/-- Every test on the observation, canonical interface obligation and charges. -/
noncomputable def RManyCallPrivacyTest (b : Budget) (eps : PrivacyTerms) : Prop :=
  ∀ C, CampaignBudget RP.base E c law b .real C → PCampaignBudget RP E c law b .simulated C →
    ∀ test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
      distributionDistance (law.mass (fun d => test (pobservation (pexecution RP E .real c C d))))
        (law.mass (fun d => test (pobservation (pexecution RP E .simulated c C d)))) ≤ eps.bound b

theorem rmanyCallPrivacyTest_of_oneCallReal (loss : Request → Nat → ℚ)
    (one : HonestCall.RevCanonical.ROneCallObligationReal points RP E c law keyBatch initialKeys loss)
    (base shared cross prog keys : Budget → ℚ)
    (charges : PReachedChargeBound RP E c law loss base)
    (reuse : HonestCall.RevCanonical.PReuseBound points RP E c law keyBatch initialKeys shared cross prog keys) (b : Budget) :
    RManyCallPrivacyTest RP E c law b (pcomposedTerms base shared cross prog keys) := by
  intro C hr hs test
  have tele := telescope_test RP E c law (fun i => plocalCharge RP E c law loss C i +
    HonestCall.RevCanonical.psharedCharge points RP E c law C i + HonestCall.RevCanonical.pcrossCharge points RP E c law C i +
    cprogCharge RP E c law C i + HonestCall.RevCanonical.pkeyCharge RP E c law keyBatch initialKeys C i) b C hr test
    (fun k _ => by
      have h := one C k test
      simpa only [plocalCharge, HonestCall.RevCanonical.psharedCharge, HonestCall.RevCanonical.pcrossCharge,
        cprogCharge, HonestCall.RevCanonical.pkeyCharge] using h)
  have sums : ∀ n, sumCalls (fun i => plocalCharge RP E c law loss C i + HonestCall.RevCanonical.psharedCharge points RP E c law C i +
      HonestCall.RevCanonical.pcrossCharge points RP E c law C i + cprogCharge RP E c law C i + HonestCall.RevCanonical.pkeyCharge RP E c law keyBatch initialKeys C i) n =
      sumCalls (plocalCharge RP E c law loss C) n + sumCalls (HonestCall.RevCanonical.psharedCharge points RP E c law C) n +
      sumCalls (HonestCall.RevCanonical.pcrossCharge points RP E c law C) n + sumCalls (cprogCharge RP E c law C) n +
      sumCalls (HonestCall.RevCanonical.pkeyCharge RP E c law keyBatch initialKeys C) n := by
    intro n
    induction n with
    | zero => simp [sumCalls]
    | succ n ih => simp only [sumCalls, ih]; ring
  rw [sums] at tele
  have hc := charges b C hr hs
  have bounds := reuse b C hr hs
  simp only [PrivacyTerms.bound, pcomposedTerms]
  unfold distributionDistance at tele ⊢
  apply max_le <;> linarith [le_max_left (law.mass (fun d => test (pobservation (pexecution RP E .real c C d))) -
      law.mass (fun d => test (pobservation (pexecution RP E .simulated c C d))))
      (law.mass (fun d => test (pobservation (pexecution RP E .simulated c C d))) -
      law.mass (fun d => test (pobservation (pexecution RP E .real c C d)))),
    le_max_right (law.mass (fun d => test (pobservation (pexecution RP E .real c C d))) -
      law.mass (fun d => test (pobservation (pexecution RP E .simulated c C d))))
      (law.mass (fun d => test (pobservation (pexecution RP E .simulated c C d))) -
      law.mass (fun d => test (pobservation (pexecution RP E .real c C d)))),
    bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2]

/-- The final-bit statement is the corollary at the test `z.1 = true`. -/
theorem rmanyCallPrivacy_of_test (b : Budget) (eps : PrivacyTerms)
    (h : RManyCallPrivacyTest RP E c law b eps) : RManyCallPrivacy RP E c law b eps := by
  intro C hr hs
  have t := h C hr hs (fun z => z.1 = true)
  have e : (fun d => (pobservation (pexecution RP E .real c C d)).1 = true) =
      (fun d => (execution RP.base E .real c C d).1.1 = true) := by
    funext d
    simp only [pobservation, (pexecution_real RP E c C d).1]
  simp only [pobservation] at t
  rw [show (fun d => (pexecution RP E .real c C d).result.1 = true) =
      (fun d => (execution RP.base E .real c C d).1.1 = true) from by
        funext d; rw [(pexecution_real RP E c C d).1]] at t
  exact t

/-- Per-campaign, arbitrary per-cut charge, below a horizon: every test. -/
noncomputable def OneCallChargeAt (stepLoss charge : Nat → ℚ)
    (C : Campaign Public Witness Request Publication Q A Ctx) (horizon : Nat) : Prop :=
  ∀ k, k < horizon → ∀ test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
    distributionDistance
      (law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff (k+1)) c C d))))
      (law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff k) c C d)))) ≤
    stepLoss k + charge k

theorem rmanyCall_charge_test (stepLoss charge : Nat → ℚ) (C : Campaign Public Witness Request Publication Q A Ctx)
    (horizon : Nat) (one : OneCallChargeAt RP E c law stepLoss charge C horizon)
    (b : Budget) (hb : b.calls ≤ horizon) (hr : CampaignBudget RP.base E c law b .real C)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop) :
    distributionDistance (law.mass (fun d => test (pobservation (pexecution RP E .real c C d))))
      (law.mass (fun d => test (pobservation (pexecution RP E .simulated c C d)))) ≤
    sumCalls stepLoss b.calls + sumCalls charge b.calls := by
  have tele := telescope_test RP E c law (fun i => stepLoss i + charge i) b C hr test
    (fun k hk => one k (Nat.lt_of_lt_of_le hk hb) test)
  have sums : ∀ n, sumCalls (fun i => stepLoss i + charge i) n = sumCalls stepLoss n + sumCalls charge n := by
    intro n
    induction n with
    | zero => simp [sumCalls]
    | succ n ih => simp only [sumCalls, ih]; ring
  rw [sums] at tele
  exact tele

end HonestCall.RevSum
#print axioms HonestCall.RevSum.phybrid_high_full
#print axioms HonestCall.RevSum.telescope_test
#print axioms HonestCall.RevSum.rmanyCallPrivacyTest_of_oneCallReal
#print axioms HonestCall.RevSum.rmanyCallPrivacy_of_test
#print axioms HonestCall.RevSum.rmanyCall_charge_test
