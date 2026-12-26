import b3model.Pool

noncomputable section
namespace V2Model.B3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3
open V2.ZK3.Honest V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Sound V2.Sound.IOP V2.Sound.RO
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {T Y : Type} [Fintype T] [Nonempty T]

/-- An injection on good tapes suffices. The matching may depend on the key
even though the simulator's interface is public. -/
theorem matchTapes (a b : T → PMF Y) (move : T → T) (bad : T → Prop) (cost : ℝ)
    (inj : ∀ i j, ¬ bad i → ¬ bad j → move i = move j → i = j)
    (matchesOn : ∀ i, ¬ bad i → a i = b (move i))
    (rare : chance (V2.ZK3.uniformOfFintype T) bad ≤ cost) :
    Close ((V2.ZK3.uniformOfFintype T).bind a) ((V2.ZK3.uniformOfFintype T).bind b) cost := by
  obtain ⟨perm,hp⟩ := extendInjection (fun i => ¬ bad i) move inj
  rw [← bind_uniform_equiv perm b]
  refine (Close.mixture_bad_le a (fun i => b (perm i)) bad 0 cost le_rfl ?_ rare).mono
    (by rw [add_zero])
  intro i hi
  rw [hp i hi,matchesOn i hi]
  exact Close.same _

def keysCost (n r : ℕ) := (n : ℝ) * V2.ZK.Hybrid.Lazy.Secret.cost (internalOfFree draws)
    200 (V2.ZK.Campaign.Seeded.Strict.limit n r 0 0) radix

def publication (n r : ℕ) :=
  let m := internalOfFree draws
  ((n * m : ℝ)^2 + 126 * n * r + 491 * pin3RetryGeom * n * r) / (radix : ℝ)

def treeCost (n r : ℕ) :=
  let m := internalOfFree draws
  (n : ℝ) * 24 * (3 * ((N/2 : ℕ) : ℝ) * r^2 + ((N-1 : ℕ) : ℝ)*r +
    N*r*((n*m : ℕ) : ℝ) + N*(r : ℝ)^2) / (radix : ℝ)^2

theorem splitCosts (n r : ℕ) :
    keysCost n r + (publication n r + treeCost n r) = D n r - sampling n := by
  unfold keysCost publication treeCost D sampling privacyBoundOfFree
  simp only [Nat.mul_zero,Nat.add_zero]
  ring

variable {I V : Type} {h n r k : ℕ} (g : Game d1 I V h n r k)
variable (T : Type) [Fintype T] [Nonempty T]
local notation "μ" => V2.ZK3.uniformOfFintype T

structure Tapes where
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
  publish : ∀ x, chance μ (publishHit x) ≤ publication n r
  paths : ∀ x, chance μ (pathHit x) ≤ treeCost n r
  swap : Keys h → T → T
  injectSwap : ∀ x i j, ¬ (seedHit x i ∨ publishHit x i ∨ pathHit x i) →
    ¬ (seedHit x j ∨ publishHit x j ∨ pathHit x j) → swap x i = swap x j → i = j
  agree : ∀ x i, ¬ (seedHit x i ∨ publishHit x i ∨ pathHit x i) →
    fresh x i = sim (swap x i) (g.wallet x) (plan g x).client

def fromTapes (t : Tapes g T) : Experiment g where
  real x := (μ).bind (t.real x)
  idealDraws x := (μ).bind (t.fresh x)
  simulator f c := (μ).bind fun i => t.sim i f c
  shape x o ho := by
    obtain ⟨i,_,hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    exact t.shape x i o hi
  sampler x := matchTapes _ _ _ _ _ (t.inject x) (t.same x) (t.samplerCost x)
  masking x := by
    apply matchTapes _ _ _ _ _ (t.injectSwap x) (t.agree x)
    rw [← splitCosts]
    exact subdivide μ (fun _ e => e) (t.seeds x)
      (subdivide μ (fun _ e => e) (t.publish x) (t.paths x))

theorem unconditioned {geo : Geometry M F G} (m : Menu g geo)
    (t : Tapes g T) (law : PMF (Keys h)) (hsupp : ∀ x ∈ law.support, GoodKey x) (hr : r ≤ 2^96) :
    let real := Live.jointCampaign law (fromTapes g T t).real
    let sim := Live.jointCampaign law (simulated g (fromTapes g T t))
    D1Route.sentinelAbortMass law GoodKey = 0 ∧ Close real sim (D n r) ∧
    Close (real.map (history g (openings g (walletOfAir g m))))
      (sim.map (history g (derived g))) (D n r) ∧
    D n r ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/(2:ℝ)^130 :=
  campaign g (walletOfAir g m) (fromTapes g T t) law hsupp hr

#print axioms matchTapes
#print axioms splitCosts
#print axioms fromTapes
#print axioms unconditioned
end V2Model.B3
