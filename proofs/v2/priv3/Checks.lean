import Priv3.Closed
import Priv3.CampaignView

noncomputable section
namespace V2Model.Live
open V2.Funds.BoundedCollision V2.ZK3 V2.SimSound3
open V2.Cost2 V2.Sound V2.Sound.Geom V2.Redirect2 V2.ZK3.Hybrid.Lazy
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The two salts have a public difference. Disclosure of either fixes both. -/
theorem recoverChange (sk salt : Digest24) (i : Fin 10) :
    v2FaerieSaltSpec.recipientSalt sk salt i - (show M24 from recipientSaltOffset24 i) =
      v2FaerieSaltSpec.changeSalt sk salt i :=
  add_sub_cancel_right _ _

/-- This only covers a common function of the variables in the joint view.
It gives no hiding guarantee for the public statement itself. -/
theorem commonDisclosure {I V B : Type} {h m n Q k : ℕ}
    {d : Schedule h m} {build : Public h m → Plan I V n Q k}
    (w : ∀ x, HonestData (build (publish d x)).family)
    (keyLaw : PMF (Keys h)) (M : RunningModellingPremises d build w keyLaw)
    (f : Keys h × CampaignOut I V → B) :
    Close ((runningCampaign keyLaw d build w M.seedLaw).map fun a => (a, f a))
      ((simCampaign keyLaw d build).map fun a => (a, f a))
      (pin3PrivacyBound n Q 0 0) := by
  apply Close.map
  rw [pin3PrivacyBound_eq]
  unfold runningCampaign simCampaign
  refine PrivateDraws.constant keyLaw _ _ fun x => ?_
  exact Close.map (V2.MultiRho3.runningPrivacy v2EquivF_comp
    (build (publish d x)).family (w x) (record (build (publish d x)).client [] [])
    (M.seedLaw x) (M.seedEntropy x) Q 0 0 (by omega) (M.rustMasked x)) (fun out => (x, out))

theorem adaptiveWitness :
    (∃ x ∈ V2.MultiRho3.twoPayments.support, ∃ y ∈ V2.MultiRho3.twoPayments.support, x ≠ y) ∧
    Close V2.MultiRho3.twoPayments
      (Campaign.Seeded.Online.Wire.interact V2.MultiRho3.fieldEncoding P15.wFamily
        V2.MultiRho3.observer Campaign.Seeded.Online.start)
      (pin3PrivacyBound 2 2 0 0) := by
  rw [pin3PrivacyBound_eq]
  exact ⟨V2.MultiRho3.nonconstant, V2.MultiRho3.twoPaymentPrivacy.2⟩

#print axioms recoverChange
#print axioms commonDisclosure
#print axioms adaptiveWitness
#print axioms nonvacuous_secure
#print axioms V2.MultiRho3.traceOrderLaw
#print axioms V2.MultiRho3.runningPrivacy
#print axioms V2.MultiRho3.sourcePrivacy
#print axioms V2Model.secure
#print axioms V2Model.secure_pin2
end V2Model.Live
