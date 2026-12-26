import d1sound.Ledger
import redirect3.D1

noncomputable section
namespace V2Model
open Redirect3 Redirect3.Pin FG V2.Campaign V2.Redirect2 V2.ZK3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Publish the same function of the joint view on both sides. -/
theorem commonDisclosureD1 {I V B : Type} {h n r k : ℕ}
    (g : Game d1 I V h n r k) (W : Wallet g) (law : PMF (Keys h))
    (f : Keys h × Live.CampaignOut I V → B) :
    Close ((Redirect3.Pin.run g W law).map fun a => (a, f a))
      ((Live.jointCampaign law (simulated g)).map fun a => (a, f a))
      (pin3PrivacyBound n r 0 0) := by
  exact V2.SimSound3.Close.map (privacy g W law) (fun a => (a, f a))

#print axioms commonDisclosureD1

/-- The wallet, meter and registry determine the concrete simulation and history. -/
theorem secureD1Adaptive {I V S O : Type} [Fintype S] {h n r k Q u : ℕ} [NeZero h]
    {curve : ℕ → ℚ} (g : Game d1 I V h n r k) (W : Wallet g) (p : Pool g)
    (reg : Registry g W p) (law : PMF (Keys h)) (a : Redirect3.Pin.Meter g W law Q)
    (w : Checks g (recovery g W) (history g W p reg.present) law Q u 6)
    (b : Binding g (recovery g W) (history g W p reg.present) (spends g W) law Q u curve)
    (ideal : D1.Model (Live.simTapeJoint law n r) (answers g (recovery g W)) S O (Q+u)) :
    let K := keyCost (6*h) h k (Q+u) 6
    let actual := Redirect3.Pin.run g W law
    mass actual (liftEvent (V := V) (unsound g W)) ≤ min 1 (Work.error n Q) ∧
    mass actual (liftEvent (V := V) (win g)) ≤ bound n Q u 6 K ∧
    Close actual (Live.jointCampaign law (simulated g)) (pin3PrivacyBound n r 0 0) ∧
    mass actual (liftEvent (V := V) (D1.joint g (recovery g W)
      (history g W p reg.present) (spends g W))) ≤ fullBound n Q u 6 K curve ∧
    mass actual (liftEvent (V := V) (Redirect3.Pin.joint g W p)) ≤ fullBound n Q u 6 K curve := by
  have s := simulate g W law a
  have original := secureD1Conditional g (recovery g W) (history g W p reg.present)
    (spends g W) reg.complete law (dist g W) s w b ideal
  have keys := D1.estimate _ _ ideal
  have full := allSpends g _ _ _ law _ s w b _ keys
  exact ⟨sound g W law a,original.1,privacy g W law,original.2,
    (V2.SimSound3.yes_pure_decide_le _ _ _ (fun z bad => cover g W p reg z.1 _ bad)).trans full⟩

#print axioms secureD1Adaptive
end V2Model
