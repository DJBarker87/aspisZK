import Rank5.Masking
import Rank5.Pin3.Ranks

noncomputable section
namespace V2Model.B3.Rank
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3
open V2.ZK3.Honest V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Sound V2.Sound.IOP.Payment V2.Sound.RO
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem failure (e : Enumeration) :
    probability (miss e) ≤ (V2.ZK.Honest.Trial.Four.cost : ℝ) :=
  V2.ZK5.Pin3.failure e

theorem counts :
    Fintype.card V2.ZK5.Concrete.Free = 8246 ∧
    Fintype.card V2.ZK5.Hybrid.Lazy.Forest.All = internalOfFree draws ∧
    V2.ZK5.Hybrid.Lazy.samplingCost = samplingLossOfFree draws := by
  refine ⟨V2.ZK5.Concrete.sizeFree, V2.ZK5.Hybrid.Lazy.Forest.countOther.2.1, ?_⟩
  unfold V2.ZK5.Hybrid.Lazy.samplingCost V2.ZK5.tail V2.ZK5.rejected samplingLossOfFree
  have h : radix % orderF = 381116250383543610507298442165971595567872 := by
    rw [orderF, ← Nat.card_eq_fintype_card,V2.Sound.card_f,V2.Sound.p,radix]
    norm_num
  rw [h]
  norm_num [draws,radix]

variable {I V : Type} {h n r k : ℕ} (g : Game d1 I V h n r k)

/-- The row hypothesis refers to the two LogUp checks. The 138 equalities
are derived before applying the spend and delivery lemmas. -/
structure Inputs (geo : IOP.Geometry M F G) where
  coeff : Keys h → I → IOP.Witness M
  checked : ∀ x i, B3Copy.Checked (g.wallet x i).data.toStatement geo (coeff x i)
  key : ∀ x i, rowDigest (IOP.unpermute perm (coeff x i)) 12 0 = x (g.spend x i).key
  salt : ∀ x i, noteSalt (IOP.unpermute perm (coeff x i)) 28 = (g.spend x i).path.salt d1 x

def menu {geo : IOP.Geometry M F G} (m : Inputs g geo) : Menu g geo where
  rows x i := IOP.unpermute perm (m.coeff x i)
  valid x i := (exactAir _ _ _).mp (B3Copy.toAir _ _ (m.checked x i))
  key := m.key
  salt := m.salt

variable (T : Type) [Fintype T] [Nonempty T] (e : Enumeration)
local notation "μ" => V2.ZK3.uniformOfFintype T

/-- Retain the sampler, seed and path conditions of the adaptive comparison.
For publication, charge each reached attempt separately. -/
structure Matching where
  real : Keys h → T → PMF (Live.CampaignOut I V)
  fresh : Keys h → T → PMF (Live.CampaignOut I V)
  sim : T → Simulator I V n r
  shape : ∀ x i, ∀ o ∈ (real x i).support, o.1.length = r ∧ o.2.1.length = n
  samplerBad : Keys h → T → Prop
  samplerCost : ∀ x, chance μ (samplerBad x) ≤ sampling n
  resample : Keys h → T → T
  inject : ∀ x i j, ¬ samplerBad x i → ¬ samplerBad x j → resample x i = resample x j → i = j
  same : ∀ x i, ¬ samplerBad x i → real x i = fresh x (resample x i)
  seedHit : Keys h → T → Prop
  publishHit : Keys h → T → Prop
  pathHit : Keys h → T → Prop
  seeds : ∀ x, chance μ (seedHit x) ≤ keysCost n r
  trials : ∀ x, Trials T n r e (publishHit x)
  paths : ∀ x, chance μ (pathHit x) ≤ treeCost n r
  swap : Keys h → T → T
  injectSwap : ∀ x i j, ¬ (seedHit x i ∨ publishHit x i ∨ pathHit x i) →
    ¬ (seedHit x j ∨ publishHit x j ∨ pathHit x j) → swap x i = swap x j → i = j
  shifts : ∀ x i, ¬ (seedHit x i ∨ publishHit x i ∨ pathHit x i) →
    Changes e (fresh x i) (sim (swap x i) (g.wallet x) (plan g x).client)

def tapes (a : Matching g T e) : Tapes g T where
  real := a.real
  fresh := a.fresh
  sim := a.sim
  shape := a.shape
  samplerBad := a.samplerBad
  samplerCost := a.samplerCost
  resample := a.resample
  inject := a.inject
  same := a.same
  seedHit := a.seedHit
  publishHit := a.publishHit
  pathHit := a.pathHit
  seeds := a.seeds
  publish x := publish (a.trials x) (failure e)
  paths := a.paths
  swap := a.swap
  injectSwap := a.injectSwap
  agree x i h := equal (a.shifts x i h)

theorem privacy {geo : IOP.Geometry M F G} (m : Inputs g geo)
    (a : Matching g T e) (law : PMF (Keys h)) (hr : r ≤ 2^96) :
    let real := Live.jointCampaign law (fun x => (μ).bind (a.real x))
    let sim := Live.jointCampaign law (fun x => (μ).bind fun i =>
      a.sim i (g.wallet x) (plan g x).client)
    D1Route.sentinelAbortMass law GoodKey = 0 ∧ Close real sim (D n r) ∧
    Close (real.map (history g (openings g (walletOfAir g (menu g m)))))
      (sim.map (history g (derived g))) (D n r) ∧
    D n r ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/(2:ℝ)^130 :=
  unconditioned g T (menu g m) (tapes g T e a) law hr

#print axioms failure
#print axioms counts
#print axioms menu
#print axioms tapes
#print axioms privacy
#print axioms V2Model.B3.enclosure
end V2Model.B3.Rank
