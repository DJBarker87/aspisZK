import Couple.RunningPrivacy
import Couple.Order
import Rank5.Bits

noncomputable section
namespace V2Model.B3.Sample
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Cost2 V2.Sound.RO V2.Sound.RO.Exchange V2.ZK5 V2.ZK5.Hybrid.Lazy V2.MultiRho5
open V2.ZK5.Campaign V2.ZK5.Campaign.Seeded V2.ZK5.Campaign.Seeded.Online
open Wire Joint Attempted
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {I V : Type} {h n r k : ℕ}
local notation "E" => v2EquivF_comp
local notation "OldPayment" => V2.ZK3.Campaign.Seeded.Online.Wire.PublicPayment
local notation "OldClient" => V2.ZK3.Campaign.Seeded.Online.Wire.Client
local notation "OldResult" => V2.ZK3.Campaign.Seeded.Online.Wire.Result

def convert (p : OldPayment) : PublicPayment :=
  ⟨p.data,p.valid,p.envelope,p.fingerprints⟩

def result : Result → OldResult
  | .proof j b => .proof j b
  | .failedScan => .failedScan
  | .failedSeed => .failedSeed
  | .exhausted => .exhausted

def logClient : {n r : ℕ} → OldClient I V n r → Exchange.Trace → List I →
    Client I (Live.CampaignOut I V) n r
  | _,_,.done v,tr,qs => .done (v.map fun x => (tr,qs,x))
  | _,_,.ask b f,tr,qs => .ask b fun y => logClient (f y) ((b,y)::tr) qs
  | _,_,.pay i f,tr,qs => .pay i fun y => logClient (f (result y)) tr (i::qs)

def simulatePublic : B3.Simulator I V n r :=
  fun f t => interact E (convert ∘ f) (logClient t [] []) Online.start

def coins (U : Finset Bytes) (n : ℕ) : PMF (Randomness U n) :=
  (uniformOfFintype (Deferred.Table U)).bind fun u =>
    (uniformOfFintype (Fin n → Digest)).bind fun x => PMF.pure (u,x)

theorem exactCost (n r : ℕ) : D n r = Joint.campaignBound n r 0 0 := by
  unfold D privacyBoundOfFree pin3RetryGeom Joint.campaignBound Joint.badBound Strict.loss
  rw [← Rank.counts.2.2,show internalOfFree draws = Hybrid.internal by rfl]
  rw [show V2.ZK.Hybrid.Lazy.Secret.cost = Secret.cost from rfl,
      show V2.ZK.Campaign.Seeded.Strict.limit = Strict.limit from rfl,
      show V2.ZK.Honest.Trial.Four.cost = Honest.Trial.Four.cost from rfl]
  dsimp only
  ring

variable (g : Game d1 I V h n r k)
    (m : Menu g V2.Sound.Geom.v2Geometry) (x : Keys h)
def family := convert ∘ g.wallet x
def script := logClient (plan g x).client [] []

def witness (i : I) : Online.Witness (statement (family g x i)) :=
  ⟨V2.Sound.Geom.v2Geometry,⟨m.rows x i,m.valid x i⟩,
    fun _ _ _ _ => ⟨0,0,0,((0,0),(0,0)),0,0,0⟩,
    realArith E (statement (family g x i)) (coeffWitness (m.rows x i))
      (V2.Helper5.rustActOf (statement (family g x i)).statement (coeffWitness (m.rows x i)))⟩

def sampled := runWith Order.layout E (family g x) (witness g m x) (script g x) (coins _ n)
def sim := simulatePublic (g.wallet x) (plan g x).client

theorem perKey (balanced : ∀ i, normal (coeffWitness (m.rows x i))) :
    V2.ZK3.Close (sampled g m x) (sim g x) (D n r) := by
  rw [exactCost]
  refine privacyWith Order.layout E (family g x) (witness g m x) (script g x)
    (coins _ n) rfl r 0 0 (by omega) (fun i => ⟨?_,?_⟩)
  · exact balanced i
  · simp only [witness]

theorem campaign (balanced : ∀ y i, normal (coeffWitness (m.rows y i)))
    (law : PMF (Keys h)) (hsupp : ∀ x ∈ law.support, GoodKey x) (hr : r ≤ 2^96) :
    let real := Live.jointCampaign law (sampled g m)
    let ideal := Live.jointCampaign law (sim g)
    D1Route.sentinelAbortMass law GoodKey = 0 ∧
    V2.ZK3.Close real ideal (D n r) ∧
    V2.ZK3.Close (real.map (history g (openings g (walletOfAir g m))))
      (ideal.map (history g (derived g))) (D n r) ∧
    D n r ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/(2:ℝ)^130 := by
  intro real ideal
  have close : V2.ZK3.Close real ideal (D n r) := by
    refine V2.SimSound3.Close.bind_right law _ _ _ ((sampling_nn n).trans (sampling_le n r)) fun y _ => ?_
    exact V2.SimSound3.Close.map (perKey g m y (balanced y)) (fun o => (y,o))
  refine ⟨delta_of_supported law hsupp,close,?_,B3.monotone g.limit hr,enclosure.2.2⟩
  rw [show openings g (walletOfAir g m) = derived g by funext y i; exact delivery g _ y i]
  exact V2.SimSound3.Close.map close _

#print axioms exactCost
#print axioms perKey
#print axioms campaign
#print axioms Rank.bits
end V2Model.B3.Sample
