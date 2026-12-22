import Composition9
import Visits10
import Branch10

noncomputable section
namespace V2.ComposeCoupled.R3.Nine
open Coupling Coupling.R3 Cost2 Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open AspisV2Prover f5w24_prover ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 460000

variable {K I V S : Type} [Fintype K] (keys : PMF K)
  (D : Sound.IOP.Geometry Sound.M Sound.F Sound.G)
  (family : K → I → PublicPayment)
  (v : ∀ x j, Builder.Valid (family x j) D)
  (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
  (user : K → Client I V Npriv Qpriv) (body : K → Body I)
  (plan : K → Atomic.Plan I S) (init : K → S) (U : K → Finset Bytes)
local notation "π₀" => FieldOrder.layout
local notation "e₀" => v2EquivF_comp
local notation "P" => (inputs D family v)
local notation "A" => (canonical family)
local notation "w" => (witnesses D A P (valid D family v))
local notation "hit" => (occurs D family v lo hi other user U)

def reached :=
  ∀ x (r : MultiRho3.Randomness (U x) Npriv),
    ¬marked D family v lo hi other user U x r →
    let H := Deferred.oracle (U x) start r.1
    ∀ u ∈ visits e₀ H π₀ (A x) (w x) (clientAt user x) r.2,
      let c := Online.request (w x u.1)
      let b := bundle π₀ e₀ H c u.2
      let a := P x u.1
      let l := MultiRho3.logOf e₀ H c b
      let t := trial H a.pub a.trace u.2 lo hi
      ∀ i, live e₀ b l i → Risk.branch e₀ l i t ∧
        (verdict e₀ l i = .inr (some (challenges (replies l i))) →
          Risk.checkpoint H (statement (A x u.1)).bytes u.2 l i t)

theorem reduce (facts : reached D family v lo hi other user U) :
    stoppingMass keys D family v lo hi other user U = 0 ∧
    byteMass keys D family v lo hi other user U = 0 ∧
    epsilon keys D family v lo hi other user U = lowerMass keys D family v lo hi other user U := by
  have no (x) (r : MultiRho3.Randomness (U x) Npriv) : ¬hit (Risk.stop e₀) x r := by
    rintro ⟨good,u,mem,i,bad⟩
    exact Risk.noStop _ _ _ _ _ (facts x r good u mem i bad.1.1).1 bad
  have same (x) (r : MultiRho3.Randomness (U x) Npriv) : ¬hit (Risk.content e₀) x r := by
    rintro ⟨good,u,mem,i,bad⟩
    exact Risk.noContent _ _ _ _ _ _ _ _ ((facts x r good u mem i bad.1.1).2 bad.2.2) bad
  have a : stoppingMass keys D family v lo hi other user U = 0 := by
    simp only [stoppingMass,chance,no,and_false,ite_false,constantMean]
  have b : byteMass keys D family v lo hi other user U = 0 := by
    simp only [byteMass,chance,same,and_false,ite_false,constantMean]
  exact ⟨a,b,by rw [epsilon,a,b,add_zero,add_zero]⟩

def remainingMass :=
  narrowMass keys D family v lo hi other user U +
  stoppingMass keys D family v lo hi other user U + byteMass keys D family v lo hi other user U

theorem residualBound (per : ∀ x j, chance (coins (U x) Npriv)
    (slot D family v lo hi other user U x j) ≤ Count.single + Count.mixed) :
    epsilon keys D family v lo hi other user U ≤ remainingMass keys D family v lo hi other user U +
      (3/4)/2^130 := by
  have h := campaignCount keys D family v lo hi other user U per
  unfold epsilon remainingMass
  linarith only [h]

theorem compose (rev : U32ReverseBitsExactSpec) (extra : K → Finset Bytes) :
    ∃ lo hi U, SharedLoPoints.new 1024#usize = .ok (.Ok lo) ∧
      SharedLoPoints.new 256#usize = .ok (.Ok hi) ∧
      (∀ x, extra x ⊆ U x ∧ Covers (U x)) ∧
      Close (projected keys D family v lo hi other user body plan init U)
        (simulated keys A user) (radius + epsilon keys D family v lo hi other user U) ∧
      ((∀ x j, chance (coins (U x) Npriv) (slot D family v lo hi other user U x j) ≤ Count.single + Count.mixed) →
        Close (projected keys D family v lo hi other user body plan init U)
          (simulated keys A user)
          (radius + (remainingMass keys D family v lo hi other user U + (3/4)/2^130)) ∧
        (reached D family v lo hi other user U →
          narrowMass keys D family v lo hi other user U ≤ (9/4)/2^130 →
          radius + epsilon keys D family v lo hi other user U < 1/2^128)) := by
  obtain ⟨a,b,S,ha,hb,cov,_,cmp,_,margin⟩ :=
    composed keys D family v other user body plan init rev extra
  refine ⟨a,b,S,ha,hb,fun x => ⟨(cov x).1,(cov x).2.1⟩,cmp,fun per => ?_⟩
  have bd := residualBound keys D family v a b other user S per
  refine ⟨Close.mono cmp (add_le_add_right bd _),fun facts h => ?_⟩
  obtain ⟨hs,hb,_⟩ := reduce keys D family v a b other user S facts
  rw [remainingMass,hs,hb,add_zero,add_zero] at bd
  linarith only [bd,h,margin]

#print axioms reduce
#print axioms residualBound
#print axioms compose
end V2.ComposeCoupled.R3.Nine
