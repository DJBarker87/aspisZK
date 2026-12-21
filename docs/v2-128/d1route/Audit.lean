import d1route.Family
import d1route.Linked
import d1route.Path
import d1route.Budget

noncomputable section
namespace V2Model.D1Route
open FG.Capacity FG.Routed Redirect3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

theorem paidRows {a m k t : ℕ} {O : Type} {c : Reader m a O}
    (b : Budget c t k) : a+5*m ≤ t := by
  have h := b.paid (fun _ => 0) (Equiv.refl _)
  unfold cost at h
  omega

theorem exactKey {a m k t : ℕ} {O : Type} {c : Reader m a O}
    (b : Budget c t k) :
    keyCost (a+5*m) a k t 6 =
      ((2*(a+5*m)*t+1+k*a : ℕ) : ℝ) / ((V2.Sound.p^6 : ℕ) : ℝ) := by
  have h := paidRows b
  have e : exclusions (a+5*m) (t-(a+5*m)) = 2*(a+5*m)*t+1 := by
    generalize a+5*m = d at *
    unfold exclusions
    have same : d * (t-d) + d*d = d*t := by rw [← Nat.mul_add,Nat.sub_add_cancel h]
    rw [Nat.mul_assoc 2 d t]
    omega
  rw [keyCost,e]

theorem pairKey {t : ℕ} (h : 11 ≤ t) :
    keyCost (1+5*2) 1 2 t 6 = ((22*t+3 : ℕ) : ℝ) / ((V2.Sound.p^6 : ℕ) : ℝ) := by
  have e : exclusions (1+5*2) (t-(1+5*2)) + 2*1 = 22*t+3 := by unfold exclusions; omega
  rw [keyCost,e]

#check V2Model.D1Route.secureD1Adaptive
#print axioms exactKey
#print axioms pairKey
#print axioms V2Model.D1Route.secureD1Adaptive
#print axioms V2Model.D1Route.privacy
#print axioms V2Model.D1Route.privacyNoAbort
#print axioms V2Model.D1Route.Family.registry
#print axioms V2Model.D1Inst.Chain.ledgerAndRegistry
#print axioms V2Model.D1Route.Linked.twoEntries
#print axioms V2Model.D1Route.PathModel.registry_of_external_inventory
#print axioms V2Model.D1Route.PathModel.external_transfer_refutes_obstruction
#print axioms V2Model.D1Route.PathModel.not_refuted_by_external_transfer
#print axioms V2Model.D1Route.BudgetModel.derivedBudget
#print axioms V2Model.D1Route.BudgetModel.checks_of_auxReceipt
#print axioms V2Model.D1Route.BudgetModel.uDerived_breakdown
#print axioms V2Model.D1Route.BudgetModel.uDerived_bits
#print axioms V2Model.D1Route.BudgetModel.d1Route96Derived
end V2Model.D1Route
