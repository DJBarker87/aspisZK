import d1inst.Guard

noncomputable section
namespace V2Model.D1Inst
open V2.Redirect V2.Redirect2 V2.Sound V2.Sound.IOP
open Redirect3 Redirect3.Pin FG
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

/-- Even if only one offer is submitted, the request cannot use the
captured trace as an AS2D deposit spend at the fixture position. -/
theorem noDepositWitness {I V : Type} {n r k : ℕ} {g : Game d1 I V 1 n r k}
    (w : Wallet g) (y : Keys 1) (j : I) (b : Bool)
    (atDeposit : (g.spend y j).path = .deposit 3 0) :
    (w.data y j).2.1.val ≠ trace b := by
  intro eq
  have h := w.link y j
  rw [eq,openingEq,Note.input,atDeposit] at h
  exact depositMismatch (joinInput_injective h).2

/-- The fixture builder drew a separate change owner for each variant. The first
word of the change owner differs from the spending account's digest. -/
theorem changeOwner (b : Bool) :
    Bridge.rowDigest (trace b) 492 0 ≠ owner (x 0) := by
  intro eq
  have first : Bridge.rowDigest (trace b) 492 0 0 = (valAt b 492 0 : M) :=
    absorb b (by decide) (by decide) (by decide)
  have no : (valAt b 492 0 : M) ≠ Chain.dig Chain.pk 0 := by
    cases b
    · change (76746791 : M) ≠ 1142964648
      decide
    · change (957342240 : M) ≠ 1142964648
      decide
  exact no (first.symm.trans (congrFun (eq.trans Chain.pkEq) 0))

#print axioms noDepositWitness
#print axioms changeOwner
#print axioms W.normalValid
#print axioms T.normalValid
#print axioms W.initialBinding
#print axioms T.initialBinding
#print axioms W.acceptance
#print axioms T.acceptance
#print axioms W.recordedPrivacy
#print axioms T.recordedPrivacy
#print axioms oneRequest
#print axioms guarded
#print axioms good
#print axioms notChange
#print axioms noPool
#print axioms noPrior
#print axioms noRequest
#print axioms Chain.funded
#print axioms Chain.twoSpends
#print axioms secureD1Adaptive
end V2Model.D1Inst
