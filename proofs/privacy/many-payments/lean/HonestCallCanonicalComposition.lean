import HonestCallProgrammedKeys
import ProgrammedCoalesceTransport

/-! Composition with canonical programming diagnostics. Lead confirmed this
representation repair at 20:50; coalesce_run proves no observable game change.
Public reads of other calls remain observer queries in Q1/Q2; an observed
honest payment still costs one unit. Budget transport is a separate premise. -/
set_option autoImplicit false
namespace HonestCall.RevCanonical
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q] [DecidableEq A]
variable (points : Request → Q → Prop)
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (c : Ctx)
  (law : Law (Draw Secrets Q A Seed)) {K : Type} (keyBatch : (Nat → World) → Draw Secrets Q A Seed → Nat → List K)
  (initialKeys : Draw Secrets Q A Seed → List K)

/-- Programming interference after removing identical pairs within each patch
list. Result, original entries and final state are exactly unchanged. -/
noncomputable def cprogCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => ProgrammingBad k (auxOf (canonicalExecution RP E (cutoff (k+1)) c C d).journal) ∨
    ProgrammingBad k (auxOf (canonicalExecution RP E (cutoff k) c C d).journal))

noncomputable def ROneCallObligationReal (loss : Request → Nat → ℚ) : Prop :=
  ∀ (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop),
    let realStep := fun d => pscheduledExecution RP E (cutoff (k+1)) c C d
    let simStep := fun d => pscheduledExecution RP E (cutoff k) c C d
    distributionDistance (law.mass (fun d => test (pobservation (realStep d))))
      (law.mass (fun d => test (pobservation (simStep d)))) ≤
    law.expect (fun d => reachedLoss loss k (entries (simStep d).journal)) +
      law.mass (fun d => HonestCall.RevPublic.PrivateReuse points RP.exposed k (entries (realStep d).journal) ∨
        HonestCall.RevPublic.PrivateReuse points RP.exposed k (entries (simStep d).journal)) +
      law.mass (fun d => HonestCall.RevPublic.CrossCallOracleReuse points k (entries (realStep d).journal) ∨
        HonestCall.RevPublic.CrossCallOracleReuse points k (entries (simStep d).journal)) +
      law.mass (fun d => ProgrammingBad k (auxOf (canonicalExecution RP E (cutoff (k+1)) c C d).journal) ∨
        ProgrammingBad k (auxOf (canonicalExecution RP E (cutoff k) c C d).journal)) +
      law.mass (fun d => HonestCall.RevPublic.KeyClash (keyBatch (cutoff (k+1))) initialKeys k d (entries (realStep d).journal) ∨
        HonestCall.RevPublic.KeyClash (keyBatch (cutoff k)) initialKeys k d (entries (simStep d).journal))

noncomputable def psharedCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => HonestCall.RevPublic.PrivateReuse points RP.exposed k (entries (pscheduledExecution RP E (cutoff (k+1)) c C d).journal) ∨
    HonestCall.RevPublic.PrivateReuse points RP.exposed k (entries (pscheduledExecution RP E (cutoff k) c C d).journal))

noncomputable def pcrossCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => HonestCall.RevPublic.CrossCallOracleReuse points k (entries (pscheduledExecution RP E (cutoff (k+1)) c C d).journal) ∨
    HonestCall.RevPublic.CrossCallOracleReuse points k (entries (pscheduledExecution RP E (cutoff k) c C d).journal))
/-- Coordinate overlap under each of the two actual hybrid key projections. -/
noncomputable def pkeyCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => HonestCall.RevPublic.KeyClash (keyBatch (cutoff (k+1))) initialKeys k d
      (entries (pscheduledExecution RP E (cutoff (k+1)) c C d).journal) ∨
    HonestCall.RevPublic.KeyClash (keyBatch (cutoff k)) initialKeys k d
      (entries (pscheduledExecution RP E (cutoff k) c C d).journal))

/-- Separate provider/law bounds on the four summed event masses. -/
noncomputable def PReuseBound (shared cross prog keys : Budget → ℚ) : Prop :=
  ∀ b C, CampaignBudget RP.base E c law b .real C → PCampaignBudget RP E c law b .simulated C →
    sumCalls (psharedCharge points RP E c law C) b.calls ≤ shared b ∧
    sumCalls (pcrossCharge points RP E c law C) b.calls ≤ cross b ∧
    sumCalls (cprogCharge RP E c law C) b.calls ≤ prog b ∧
    sumCalls (pkeyCharge RP E c law keyBatch initialKeys C) b.calls ≤ keys b

theorem rmanyCallPrivacy_reached (loss : Request → Nat → ℚ)
    (one : ROneCallObligationReal points RP E c law keyBatch initialKeys loss) (shared cross prog keys : Budget → ℚ)
    (reuse : PReuseBound points RP E c law keyBatch initialKeys shared cross prog keys) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hr : CampaignBudget RP.base E c law b .real C) (hs : PCampaignBudget RP E c law b .simulated C) :
    distributionDistance (law.mass (fun d => (execution RP.base E .real c C d).1.1 = true))
      (law.mass (fun d => (pexecution RP E .simulated c C d).result.1 = true)) ≤
    sumCalls (plocalCharge RP E c law loss C) b.calls + shared b + cross b + prog b + keys b := by
  let p := fun i => law.mass (fun d => (pscheduledExecution RP E (cutoff i) c C d).result.1 = true)
  have step : ∀ i, i < b.calls → distributionDistance (p i) (p (i+1)) ≤
      plocalCharge RP E c law loss C i + psharedCharge points RP E c law C i + pcrossCharge points RP E c law C i +
        cprogCharge RP E c law C i + pkeyCharge RP E c law keyBatch initialKeys C i := by
    intro i hi
    have h := one C i (fun z => z.1 = true)
    dsimp only at h
    simpa only [distributionDistance, max_comm, p, pobservation, plocalCharge, psharedCharge,
      pcrossCharge, cprogCharge, pkeyCharge] using h
  have chain := distance_chain p (fun i => plocalCharge RP E c law loss C i + psharedCharge points RP E c law C i +
    pcrossCharge points RP E c law C i + cprogCharge RP E c law C i + pkeyCharge RP E c law keyBatch initialKeys C i) b.calls step
  have sums : ∀ n, sumCalls (fun i => plocalCharge RP E c law loss C i + psharedCharge points RP E c law C i +
      pcrossCharge points RP E c law C i + cprogCharge RP E c law C i + pkeyCharge RP E c law keyBatch initialKeys C i) n =
      sumCalls (plocalCharge RP E c law loss C) n + sumCalls (psharedCharge points RP E c law C) n +
      sumCalls (pcrossCharge points RP E c law C) n + sumCalls (cprogCharge RP E c law C) n +
      sumCalls (pkeyCharge RP E c law keyBatch initialKeys C) n := by
    intro n
    induction n with
    | zero => simp [sumCalls]
    | succ n ih => simp only [sumCalls, ih]; linarith
  rw [sums] at chain
  have high : p b.calls = law.mass (fun d => (execution RP.base E .real c C d).1.1 = true) := by
    apply mass_congr_support
    intro d hd
    rw [phybrid_high RP E c law b C hr d hd]
  have low : p 0 = law.mass (fun d => (pexecution RP E .simulated c C d).result.1 = true) := by
    simp only [p, pexecution, hybrid_low_endpoint]
  rw [high, low] at chain
  have bounds := reuse b C hr hs
  unfold distributionDistance at chain ⊢
  rw [max_comm] at chain
  linarith [bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2]


theorem rmanyCallPrivacy_of_oneCallReal (loss : Request → Nat → ℚ)
    (one : ROneCallObligationReal points RP E c law keyBatch initialKeys loss)
    (base shared cross prog keys : Budget → ℚ)
    (charges : PReachedChargeBound RP E c law loss base)
    (reuse : PReuseBound points RP E c law keyBatch initialKeys shared cross prog keys) (b : Budget) :
    RManyCallPrivacy RP E c law b (pcomposedTerms base shared cross prog keys) := by
  intro C hr hs
  have h := rmanyCallPrivacy_reached points RP E c law keyBatch initialKeys loss one shared cross prog keys reuse b C hr hs
  have hc := charges b C hr hs
  simp only [PrivacyTerms.bound, pcomposedTerms]
  linarith

end HonestCall.RevCanonical
#print axioms HonestCall.RevCanonical.rmanyCallPrivacy_reached
#print axioms HonestCall.RevCanonical.rmanyCallPrivacy_of_oneCallReal
