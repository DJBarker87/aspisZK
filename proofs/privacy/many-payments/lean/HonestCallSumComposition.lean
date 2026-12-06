import HonestCallCanonicalComposition
import ProgrammedKeyEventBinding

/-! Composition with the bad-event masses of the two adjacent hybrids SUMMED,
for one fixed campaign, at cut ordinals below a law horizon.

Why this form (LEAD TO CONFIRM). ROneCallObligationReal charges, for each bad
event, the mass of the UNION of the event in the two hybrids. The available
argument (an analytic comparison of two folded experiments, then
identical-until-bad on each side: transport_two_sides) yields the SUM of the
two masses: the two sides are coupled to two DIFFERENT folded experiments,
so the off-bad identities do not combine into one union event. Each summand is
at most the union, hence every charge below is at most twice the union charge
(sum_le_two_union), and the contract arithmetic absorbs a factor two only
through the reuse budget U. Two further restrictions are required by the
Aspis law and are stated explicitly rather than hidden:
* the law may depend on the campaign (its finite oracle carrier covers that
  campaign's queries), so the statement is per campaign;
* fresh ordinal seeds exist only below the horizon n, so cuts k < n only,
  and the budget must satisfy b.calls <= n.
The real world, the observable game and the adversary class are unchanged. -/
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

/-- The four refined events of the hybrid with schedule `mode`. -/
def BadAt (mode : Nat → World) (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat)
    (d : Draw Secrets Q A Seed) : Fin 4 → Prop
  | 0 => HonestCall.RevPublic.PrivateReuse points RP.exposed k (entries (pscheduledExecution RP E mode c C d).journal)
  | 1 => HonestCall.RevPublic.CrossCallOracleReuse points k (entries (pscheduledExecution RP E mode c C d).journal)
  | 2 => ProgrammingBad k (auxOf (canonicalExecution RP E mode c C d).journal)
  | 3 => HonestCall.RevPublic.KeyClash (keyBatch mode) initialKeys k d (entries (pscheduledExecution RP E mode c C d).journal)

/-- Summed charge of hybrid step k: each event's mass in BOTH adjacent hybrids. -/
noncomputable def sumBad (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  ∑ e : Fin 4, (law.mass (fun d => BadAt points RP E c keyBatch initialKeys (cutoff (k+1)) C k d e) +
    law.mass (fun d => BadAt points RP E c keyBatch initialKeys (cutoff k) C k d e))

/-- One-call obligation for ONE campaign, at every cut below the horizon. -/
noncomputable def OneCallSumAt (loss : Request → Nat → ℚ)
    (C : Campaign Public Witness Request Publication Q A Ctx) (horizon : Nat) : Prop :=
  ∀ k, k < horizon → ∀ test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
    distributionDistance
      (law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff (k+1)) c C d))))
      (law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff k) c C d)))) ≤
    law.expect (fun d => reachedLoss loss k (entries (pscheduledExecution RP E (cutoff k) c C d).journal)) +
      sumBad points RP E c law keyBatch initialKeys C k

/-- Many-call composition for one campaign under the summed charges. -/
theorem rmanyCall_at (loss : Request → Nat → ℚ) (C : Campaign Public Witness Request Publication Q A Ctx)
    (horizon : Nat) (one : OneCallSumAt points RP E c law keyBatch initialKeys loss C horizon)
    (b : Budget) (hb : b.calls ≤ horizon)
    (hr : CampaignBudget RP.base E c law b .real C) :
    distributionDistance (law.mass (fun d => (execution RP.base E .real c C d).1.1 = true))
      (law.mass (fun d => (pexecution RP E .simulated c C d).result.1 = true)) ≤
    sumCalls (plocalCharge RP E c law loss C) b.calls +
      sumCalls (sumBad points RP E c law keyBatch initialKeys C) b.calls := by
  let p := fun i => law.mass (fun d => (pscheduledExecution RP E (cutoff i) c C d).result.1 = true)
  have step : ∀ i, i < b.calls → distributionDistance (p i) (p (i+1)) ≤
      plocalCharge RP E c law loss C i + sumBad points RP E c law keyBatch initialKeys C i := by
    intro i hi
    have h := one i (Nat.lt_of_lt_of_le hi hb) (fun z => z.1 = true)
    simpa only [distributionDistance, max_comm, p, pobservation, plocalCharge] using h
  have chain := distance_chain p (fun i => plocalCharge RP E c law loss C i +
    sumBad points RP E c law keyBatch initialKeys C i) b.calls step
  have sums : ∀ n, sumCalls (fun i => plocalCharge RP E c law loss C i +
      sumBad points RP E c law keyBatch initialKeys C i) n =
      sumCalls (plocalCharge RP E c law loss C) n +
      sumCalls (sumBad points RP E c law keyBatch initialKeys C) n := by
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

/-- Each summed charge is at most twice the corresponding union charge. -/
theorem sum_le_two_union (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) (e : Fin 4) :
    law.mass (fun d => BadAt points RP E c keyBatch initialKeys (cutoff (k+1)) C k d e) +
      law.mass (fun d => BadAt points RP E c keyBatch initialKeys (cutoff k) C k d e) ≤
    2 * law.mass (fun d => BadAt points RP E c keyBatch initialKeys (cutoff (k+1)) C k d e ∨
      BadAt points RP E c keyBatch initialKeys (cutoff k) C k d e) := by
  have a := mass_mono law (fun d => BadAt points RP E c keyBatch initialKeys (cutoff (k+1)) C k d e)
    (fun d => BadAt points RP E c keyBatch initialKeys (cutoff (k+1)) C k d e ∨
      BadAt points RP E c keyBatch initialKeys (cutoff k) C k d e) (fun _ h => Or.inl h)
  have b := mass_mono law (fun d => BadAt points RP E c keyBatch initialKeys (cutoff k) C k d e)
    (fun d => BadAt points RP E c keyBatch initialKeys (cutoff (k+1)) C k d e ∨
      BadAt points RP E c keyBatch initialKeys (cutoff k) C k d e) (fun _ h => Or.inr h)
  linarith

end HonestCall.RevSum
#print axioms HonestCall.RevSum.rmanyCall_at
#print axioms HonestCall.RevSum.sum_le_two_union
