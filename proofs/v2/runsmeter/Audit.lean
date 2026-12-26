import runsmeter.Example
import d1route.Audit

noncomputable section
namespace V2Model.D1Route.RunsMeter
open FG Redirect3 V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.SimSound3 V2.ZK3 V2.Cost2.Security

/-- Even a discrepancy on a zero-mass tape rules out the claimed log. -/
theorem reject_short {α Ω : Type} {h k : ℕ} {law : PMF Ω} {front : Ω → Front h k}
    {f : Step h k α} {out : Ω → Option α} {log : Ω → Work.Receipt k} (z : Ω)
    (short : (log z).total < (start (front z)).total +
      (eval (execute f (start (front z)).data)).2) :
    ¬ operational law front f law out log := by
  intro recorded
  rw [← finish_total, recorded.2 z] at short
  exact Nat.lt_irrefl _ short

variable {I V : Type} {h n r k m Q D T : ℕ}
    (g : Game d1 I V h n r k) (W : Wallet g) (p : Pin.Pool g) (law : PMF (Keys h))
local notation "μ" => Live.simTapeJoint law n r
local notation "u" => auxCeiling n h k D T

/-- Specialise all nine conclusions of the existing adaptive theorem. -/
theorem meteredAdaptive {S O : Type} [Fintype S] [NeZero h] {curve : ℕ → ℚ}
    (reg : Registry g W p) (a : Meter g W law Q)
    (front : Redirect3.Sample h n r → Front h k)
    (data : ∀ z, (start (front z)).data = frame g W p z)
    (size : ∀ z, Limits n Q D T (start (front z)))
    (salts : CR (operational μ front saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR (operational μ front nullStep) NullifierHashCR_24 4 (inRange crBound))
    (binding : CR (operational μ front bindStep) Opening.collide 6 (inRange curve))
    (range : Q + u + 6 < 2 ^ 128)
    (ideal : Model μ (candidates g W) S O m (Q+u)) :
    let K := keyCost (h+5*m) h k (Q+u) 6
    let F := fullBound n Q u 6 K curve
    let actual := run g W law
    let δ := sentinelAbortMass law (good g W)
    mass actual (event (unsound g W)) ≤ min 1 (Work.error n Q) ∧
    mass actual (event (win g)) ≤ bound n Q u 6 K ∧
    Close actual (matched g W law) (pin3PrivacyBound n r 0 0) ∧
    mass actual (event (D1.joint g (recovery g W) (history g W p reg) (spends g W))) ≤ F ∧
    mass actual (event (joint g W p)) ≤ F ∧
    mass actual isAbort = δ ∧
    Close actual (alwaysRun g law) (pin3PrivacyBound n r 0 0 + δ) ∧
    mass actual (fun z => event (joint g W p) z ∨ isAbort z) ≤ min 1 (F + δ) ∧
    mass actual (event fun x v => altered g x v ∨ joint g W p x v) ≤
      min 1 (F + mass actual (event (conflict g))) :=
  secureD1Adaptive g W p law reg a
    (checks g W p reg law front data size salts serials binding range) ideal

#print axioms reject_short
#print axioms meteredAdaptive
#print axioms V2Model.D1Route.secureD1Adaptive
#print axioms V2Model.D1Route.BudgetModel.uDerived_breakdown
#print axioms V2Model.D1Route.BudgetModel.uDerived_bits
#print axioms V2Model.D1Route.BudgetModel.d1Route96Derived
end V2Model.D1Route.RunsMeter
