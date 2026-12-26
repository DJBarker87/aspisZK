import Couple.Normal
import Couple.Campaign

noncomputable section
namespace V2Model.B3.Sample
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Cost2 V2.Sound.RO V2.Sound.RO.Exchange V2.ZK5 V2.ZK5.Hybrid.Lazy V2.MultiRho5
open V2.ZK5.Campaign V2.ZK5.Campaign.Seeded V2.ZK5.Campaign.Seeded.Online
open Wire Joint Attempted V2.ZK5.Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {I V : Type} {h n r k : ℕ}
local notation "E" => v2EquivF_comp
local notation "OldClient" => V2.ZK3.Campaign.Seeded.Online.Wire.Client

theorem records (f : I → PublicPayment) (w : ∀ i, Online.Witness (statement (f i)))
    (H : Hash) (t : OldClient I V n r) (tr : Exchange.Trace) (qs : List I)
    (seeds : Fin n → Digest) :
    ∀ z ∈ (executeWith Order.layout E H (calls f w (logClient t tr qs)) seeds).support,
      z.1.length = tr.length + r ∧ z.2.1.length = qs.length + n := by
  induction t generalizing tr qs with
  | done v =>
    simp only [calls,logClient,client,instantiate,executeWith,PMF.support_map]
    rintro _ ⟨_,_,rfl⟩
    exact ⟨rfl,rfl⟩
  | ask b t ih =>
    simp only [calls,logClient,client,instantiate,executeWith]
    intro z hz
    obtain ⟨a,c⟩ := ih (H b) ((b,H b)::tr) qs seeds z hz
    rw [List.length_cons] at a
    exact ⟨by omega,c⟩
  | pay i t ih =>
    simp only [calls,logClient,client,instantiate,executeWith]
    intro z hz
    obtain ⟨a,c⟩ := ih _ tr (i::qs) (Fin.tail seeds) z hz
    rw [List.length_cons] at c
    exact ⟨a,by omega⟩

variable (g : Game d1 I V h n r k) (m : Menu g V2.Sound.Geom.v2Geometry) (x : Keys h)

theorem shape : ∀ z ∈ (sampled g m x).support, z.1.length = r ∧ z.2.1.length = n := by
  intro z hz
  obtain ⟨s,_,hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  simpa only [List.length_nil,zero_add] using
    records (family g x) (witness g m x) (Deferred.oracle _ start s.1)
      (plan g x).client [] [] s.2 z hs

local notation "FAM" => family g x
local notation "W" => witness g m x
local notation "T" => script g x
local notation "U" => universeFor Order.layout E FAM W T
def action (i : I) := V2.Helper5.rustActOf (statement (FAM i)).statement (coeffWitness (m.rows x i))
local notation "A" => action g m x
local notation "W8" => witness8Of E FAM W A

/-- After replacing the private expansion by fresh words, couple the two
observable histories by one permutation of the joint tape. -/
theorem tapes (balanced : ∀ i, normal (coeffWitness (m.rows x i))) :
    ∃ π : Equiv.Perm (CoinsFor n r),
      chance (uniformOfFintype (CoinsFor n r)) (fun y => ¬ GoodIdeal U E FAM W8 T y) ≤ badBound n r ∧
      ∀ y, GoodIdeal U E FAM W8 T y →
        view8 U E (statement ∘ FAM) W W8 false T start (π y) =
          view8 U E (statement ∘ FAM) W W8 true T start y ∧
        realSummary U E (statement ∘ FAM) W T start (π y) =
          idealSummary U E (statement ∘ FAM) W8 T start y := by
  have complete : TrialHash.complete U :=
    fun b hb => Finset.mem_union_right _ (Classical.choose_spec TrialHash.universeExists b hb)
  have hw : RealWitnesses E FAM W A := by
    apply V2.Helper5.realWitnesses_rustSkipOnPole
    intro i
    exact ⟨balanced i,by simp only [witness]⟩
  obtain ⟨π,hπ⟩ := extendInjection (GoodIdeal U E FAM W8 T) (swapCoins U E FAM W W8 T)
    (fun _ _ => swapCoins_inj U E FAM W W8 A T complete hw rfl)
  refine ⟨π,goodIdeal_compl_bound U E FAM W W8 A T rfl,fun y hy => ?_⟩
  rw [hπ y hy]
  exact swapCoins_coupled U E FAM W W8 A T complete hw rfl hy

theorem withdrawal (law : PMF (Keys 1)) (hsupp : ∀ x ∈ law.support, GoodKey x) :
    let real := Live.jointCampaign law (sampled Build.game Build.menu)
    let ideal := Live.jointCampaign law (sim Build.game)
    D1Route.sentinelAbortMass law GoodKey = 0 ∧
    V2.ZK3.Close real ideal (D 1 1) ∧
    V2.ZK3.Close (real.map (history Build.game (openings Build.game (walletOfAir Build.game Build.menu))))
      (ideal.map (history Build.game (derived Build.game))) (D 1 1) ∧
    D 1 1 ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/(2:ℝ)^130 :=
  campaign Build.game Build.menu (fun y _ => Build.wTraceCoeff_normal (y 0)) law hsupp (by decide)

#print axioms records
#print axioms shape
#print axioms tapes
#print axioms withdrawal
end V2Model.B3.Sample
