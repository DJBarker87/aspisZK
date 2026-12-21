import Couple.Retry

noncomputable section
namespace V2Model.B3.Retry
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Cost2 V2.Sound.RO V2.Sound.RO.Exchange V2.ZK5 V2.ZK5.Hybrid.Lazy V2.MultiRho5
open V2.ZK5.Campaign V2.ZK5.Campaign.Seeded V2.ZK5.Campaign.Seeded.Online
open Wire Joint Attempted V2.ZK5.Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local notation "E" => v2EquivF_comp
variable {I V : Type} {h n r k : ℕ} (f : I → PublicPayment)
    (w : ∀ i, Online.Witness (statement (f i))) (H : Hash)

def pay (i : I) (seed : Digest) :=
  let c := Online.request (w i)
  let p := c.publicInput
  let a := revised H p (H (List.ofFn p.bytes)) seed
  serialise (visit E H c a 7 le_rfl)

def play : {n r : ℕ} → Client I V n r → (Fin n → Digest) → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask b u,seeds => play (u (H b)) seeds
  | _,_,.pay i u,seeds => play (u (pay f w H i (seeds 0))) (Fin.tail seeds)

theorem prefixLaw (t : Client I V n r) (seeds : Fin n → Digest) (bad : Prop) :
    let z := executeWith Order.layout E H (calls f w (monitor t bad)) seeds
    (¬bad ∧ z = (play f w H t seeds).map some) ∨ z = PMF.pure none := by
  induction t generalizing bad with
  | done v =>
    simp only [calls,monitor,client,instantiate,executeWith,play]
    by_cases hb : bad <;> simp [hb]
  | ask b u ih =>
    simp only [calls,monitor,client,instantiate,executeWith,play]
    exact ih _ seeds bad
  | pay i u ih =>
    let c := Online.request (w i)
    let p := c.publicInput
    let a := capped H p (H (List.ofFn p.bytes)) (seeds 0)
    let y := serialise (visit E H c a 7 le_rfl)
    have next := ih y (Fin.tail seeds) (bad ∨ y = .failedSeed)
    rcases next with ⟨hb,eq⟩|none
    · left
      refine ⟨fun h => hb (.inl h),?_⟩
      have e : y = pay f w H i (seeds 0) := by
        rcases unchanged H p (H (List.ofFn p.bytes)) (seeds 0) c with e|fail
        · exact congrArg serialise e
        · exact (hb (.inr fail)).elim
      rw [play,← e]
      simp only [calls,monitor,client,instantiate,executeWith]
      exact eq
    · right
      simp only [calls,monitor,client,instantiate,executeWith]
      exact none

variable (g : Game d1 I V h n r k) (m : Menu g V2.Sound.Geom.v2Geometry) (x : Keys h)
local notation "FAM" => Sample.family g x
local notation "W" => Sample.witness g m x
local notation "T" => Sample.script g x
local notation "U" => universeFor Order.layout E FAM W (monitor T False)

def real := (Sample.coins U n).bind fun z => play FAM W (Deferred.oracle U start z.1) T z.2

theorem perKey (balanced : ∀ i, normal (coeffWitness (m.rows x i))) :
    V2.ZK3.Close (real g m x) (Sample.sim g x) (D n r) := by
  rw [Sample.exactCost]
  let check := fun z : Randomness U n =>
    executeWith Order.layout E (Deferred.oracle U start z.1) (calls FAM W (monitor T False)) z.2
  refine replaceFailure (Sample.coins U n) check _ (interact E FAM T start) _ ?_ ?_
  · intro z
    exact (prefixLaw FAM W (Deferred.oracle U start z.1) T z.2 False).imp And.right id
  · rw [← simMonitor E FAM T]
    refine privacyWith Order.layout E FAM W (monitor T False) (Sample.coins U n)
      rfl r 0 0 (by omega) (fun i => ⟨balanced i,?_⟩)
    simp only [Sample.witness]

theorem campaign (balanced : ∀ y i, normal (coeffWitness (m.rows y i)))
    (law : PMF (Keys h)) (hsupp : ∀ x ∈ law.support, GoodKey x) (hr : r ≤ 2^96) :
    let actual := Live.jointCampaign law (real g m)
    let ideal := Live.jointCampaign law (Sample.sim g)
    D1Route.sentinelAbortMass law GoodKey = 0 ∧
    V2.ZK3.Close actual ideal (D n r) ∧
    V2.ZK3.Close (actual.map (history g (openings g (walletOfAir g m))))
      (ideal.map (history g (derived g))) (D n r) ∧
    D n r ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/(2:ℝ)^130 := by
  intro actual ideal
  have close : V2.ZK3.Close actual ideal (D n r) := by
    refine V2.SimSound3.Close.bind_right law _ _ _ ((sampling_nn n).trans (sampling_le n r)) fun y _ => ?_
    exact V2.SimSound3.Close.map (perKey g m y (balanced y)) (fun o => (y,o))
  refine ⟨delta_of_supported law hsupp,close,?_,B3.monotone g.limit hr,enclosure.2.2⟩
  rw [show openings g (walletOfAir g m) = derived g by funext y i; exact delivery g _ y i]
  exact V2.SimSound3.Close.map close _

#print axioms prefixLaw
#print axioms perKey
#print axioms campaign
end V2Model.B3.Retry
