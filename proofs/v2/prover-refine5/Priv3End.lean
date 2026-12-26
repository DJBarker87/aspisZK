import Priv3.LogUpPole
import Priv3.Priv.P14.Owner
import Priv3.LazyCampaign

namespace V2.ProverRefine5.End
open V2.Sound V2.Sound.RO V2.Helper3
open V2.ZK3 (Close dy)
open V2.ZK3.Campaign.Seeded.Online (start)
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint (IsRealMasked)
open V2.ZK3.Campaign.Seeded.Online.Wire.Attempted (coeffWitness)
open V2.MultiRho3 (Randomness CSPRNGUniform campaignFrom campaignEq keys)
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option autoImplicit false

/-- V2-PIN-5 campaign privacy under the translated `rustActOf` active function
and a CSPRNG-uniform joint randomness law, composing
`V2.Helper3.realWitnesses_rustSkipOnPole`, `V2.MultiRho3.campaignEq`, and
`V2.ZK3.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy130`. -/
theorem pin5_campaign_privacy_130_rustSkipOnPole {I V : Type} {r : ℕ}
    (e : Fin orderF ≃ F)
    (family : I → PublicPayment)
    (w : ∀ i, V2.ZK3.Campaign.Seeded.Online.Witness (statement (family i)))
    (t : Client I V (2 ^ 20) r)
    (queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20)
    (hmask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2)
    (law : PMF (Randomness (keys e family w t) (2 ^ 20)))
    (hentropy : CSPRNGUniform law) :
    Close (campaignFrom e family w t law) (interact e family t start) (dy 130) := by
  rw [campaignEq e family w t law hentropy]
  exact V2.ZK3.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy130 e family w
    (fun i => rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1))
    t queries (realWitnesses_rustSkipOnPole e family w hmask)

#print axioms pin5_campaign_privacy_130_rustSkipOnPole

end
end V2.ProverRefine5.End
