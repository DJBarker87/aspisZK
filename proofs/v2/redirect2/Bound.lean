import Disclosure
import Composition

noncomputable section
namespace V2.Redirect2
open V2.Redirect V2.Campaign V2.SimSound V2.Cost2 V2.Sound.Geom
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def total (n Q k U h m : ℕ) : ℝ :=
  overhead n Q + openingBound (work n Q k U) h m

variable {I V : Type} {h m n Q k : ℕ} (d : Schedule h m)
  (build : Public h m → Plan I V n Q k)
  (meter : Meter h m k (Tape n Q)) (U : ℕ)
local notation "μ" => simWorldLaw v2EquivF_comp n Q
local notation "P" x:max => build (publish d x)

def realLoss (b : Plan I V n Q k) (w : HonestData b.family) :=
  mass (realView b.family b.client w) (lossEvent b.family b.client b.submit (target b.family) w)

def goodTest (b : Plan I V n Q k) (test : View I → Prop) :=
  mass μ (fun sw => test (seen b.family b.client sw) ∧ batchOK b.family b.client k sw ∧
    ¬ redirect (Q := Q) b.family b.submit (target b.family) (seen b.family b.client sw))

/-- Average the per-key simulation once under the explicit wallet-entropy
premise `WalletKeysIndependentUniform keyLaw`. Independent uniform per-wallet
keys are required for same-nullifier redirect resistance itself (not only
cross-nullifier theft). The only proof-disclosure charge is
`Joint.campaignBound n Q 0 0`, already included in `overhead n Q`.
The quantified test can depend on the actual sampled keys. -/
theorem sound (keyLaw : PMF (Keys h)) (keys : WalletKeysIndependentUniform keyLaw)
    (w : ∀ x, HonestData (P x).family) (active : Keys h → I → ActiveFn)
    (honest : ∀ x, RealWitnesses v2EquivF_comp (P x).family (w x) (active x))
    (geom : ∀ x j, (w x j).1 = v2Geometry)
    (link : ∀ x j, ∃ l, opening (w x j).2.1.val = input d x l)
    (paid : accounted d build meter U) (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    jointMass keyLaw (fun x => realView (P x).family (P x).client (w x))
      (fun x => lossEvent (P x).family (P x).client (P x).submit (target (P x).family) (w x)) ≤
      min 1 (total n Q k U h m) ∧
    (∀ test : Keys h → View I → Prop,
      jointMass keyLaw (fun x => realView (P x).family (P x).client (w x)) test ≤
        avg (fun x => goodTest (P x) (test x)) + total n Q k U h m) := by
  have links := covers_of_openings d build w link
  have err : avg (fun x => overhead n Q + mass μ (W d build x)) ≤ total n Q k U h m := by
    rw [avg_add, avg_const]
    exact add_le_add_right (opening_probability d build meter U links paid pre cr) _
  have per := fun x => V2.Redirect.sound (P x).family (P x).client (P x).submit
    (w x) (active x) (honest x) (geom x)
  constructor
  · rw [jointMass_eq_avg keys]
    apply le_min
    · exact (avg_mono (fun x => show realLoss (P x) (w x) ≤ 1 from yes_le_one _)).trans_eq
        (avg_const 1)
    · exact (avg_mono fun x => (per x).1.trans (min_le_right _ _)).trans err
  · intro test
    rw [jointMass_eq_avg keys]
    refine le_trans ?_ (add_le_add_right err _)
    rw [← avg_add]
    exact avg_mono fun x => (per x).2.2 (test x)

theorem destination (keyLaw : PMF (Keys h)) (keys : WalletKeysIndependentUniform keyLaw)
    (w : ∀ x, HonestData (P x).family) (active : Keys h → I → ActiveFn)
    (honest : ∀ x, RealWitnesses v2EquivF_comp (P x).family (w x) (active x))
    (geom : ∀ x j, (w x j).1 = v2Geometry)
    (link : ∀ x j, ∃ l, opening (w x j).2.1.val = input d x l)
    (paid : accounted d build meter U) (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    jointMass keyLaw (fun x => realView (P x).family (P x).client (w x))
      (fun x => attempt (P x).family (P x).submit Q) ≤ min 1 (total n Q k U h m) := by
  have hs := (sound d build meter U keyLaw keys w active honest geom link paid pre cr).1
  rw [jointMass_eq_avg keys] at hs ⊢
  refine le_trans (avg_mono fun x => ?_) hs
  exact yes_pure_decide_le _ _ _ fun _ h => .inr (toCampaign (P x).family (P x).submit h)

#print axioms sound
#print axioms destination
end V2.Redirect2
