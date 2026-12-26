import d1route.Ledger

noncomputable section
namespace V2Model.D1Route
open Redirect3
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Sound.IOP V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2Model.FG
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.MultiRho3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy
open Joint Attempted
open V2.Helper3 V2.Sound.RO V2.ZK3.Campaign.Seeded
open V2.Cost V2.Cost.CostM V2.Cost3
open V2.Funds.UtxoConservation24
open Pin (Pool Slot serialOf)
variable {I V : Type} {h n r k Q : ℕ} (g : Game d1 I V h n r k)

/- Count both indices of the recorded client as in model4/Accounting. -/
private theorem recordLength (family : I → PublicPayment) (w : Live.HonestData family)
    (c : Client I V n r) (H : Bytes → Digest) (x : Fin n → Digest)
    (tr : Trace) (qs : List I) (out : Live.CampaignOut I V)
    (mem : out ∈ (executeWith traceOrder v2EquivF_comp H
      (calls family w (record c tr qs)) x).support) :
    out.1.length = r + tr.length ∧ out.2.1.length = n + qs.length := by
  induction c generalizing tr qs with
  | done v =>
    simp only [V2.SimSound3.record, V2.MultiRho3.calls, client, instantiate, executeWith, PMF.support_map] at mem
    obtain ⟨_,_,rfl⟩ := mem
    simp
  | ask b f ih =>
    simp only [V2.SimSound3.record, V2.MultiRho3.calls, client, instantiate, executeWith] at mem
    have eq := ih (H b) x ((b,H b)::tr) qs mem
    simp only [List.length_cons] at eq
    omega
  | pay i f ih =>
    simp only [V2.SimSound3.record, V2.MultiRho3.calls, client, instantiate, executeWith] at mem
    have eq := ih _ (Fin.tail x) tr (i::qs) mem
    simp only [List.length_cons] at eq
    omega


private theorem restrict {α : Type} (p : PMF α) (P B : α → Prop)
    (sub : ∀ z ∈ p.support, P z → B z) : mass p P ≤ mass p B := by
  unfold V2.Campaign.mass V2.ZK.yes
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply,PMF.map_apply]
  apply tsum_le_tsum
  intro z
  by_cases hz : p z = 0
  · simp [hz]
  by_cases hp : P z
  · simp [hp,sub z hz hp]
  · simp [hp]

variable (W : Wallet g) (law : PMF (Keys h))

/-- Under Option B3 (V2-PIN-5), `good g W x = True` for every key vector `x`,
so the caller log is recorded uniformly without a sentinel-abort branch. -/
structure Meter (Q : ℕ) where
  keys : WalletKeysIndependentUniform law
  runs : PMF ((Keys h × Outcome I V) × List (Work.Call k))
  projection : runs.map Prod.fst = run g W law
  log : ∀ z ∈ runs.support, z.2.filterMap Work.requestOf =
    match z.1.2 with
    | .sentinelAbort => []
    | .run out => out.1
  budget : ∀ z ∈ runs.support, Work.charge z.2 ≤ Q

theorem supported (a : Meter g W law Q) (x : Keys h)
    (v : Live.CampaignOut I V) (hv : v ∈ (dist g W x).support) :
    (x,Outcome.run v) ∈ (run g W law).support := by
  have mem : x ∈ law.support := by
    rw [show law = _ from a.keys]
    exact V2.ZK.mem_support_uniformOfFintype x
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨x,mem,?_⟩
  unfold good GoodKey
  rw [dif_pos trivial,PMF.support_map]
  exact ⟨v,hv,rfl⟩

theorem reads (a : Meter g W law Q) : r ≤ Q := by
  let x : Keys h := fun _ _ => 0
  obtain ⟨v,hv⟩ := (dist g W x).support_nonempty
  have mem := supported g W law a x v hv
  rw [← a.projection,PMF.support_map] at mem
  obtain ⟨⟨z,l⟩,hz,eq⟩ := mem
  change z = _ at eq
  subst z
  have log : l.filterMap Work.requestOf = v.1 := a.log _ hz
  obtain ⟨t,_,ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
  have len : v.1.length = r := (recordLength _ (W.data x) _ _ t.2 [] [] v ht).1
  rw [← len,← log]
  exact (Work.count_le _).trans (a.budget _ hz)

local notation "τ" => simWorldLaw v2EquivF_comp n r
local notation "μ" => Live.simTapeJoint law n r

theorem transfer (a : Meter g W law Q)
    (bad : Keys h → View I → Prop) (hit : Sample h n r → Prop)
    (sub : ∀ z, (recovery g W).ok z.1 z.2 →
      bad z.1 (view g (recovery g W) z) → hit z) :
    mass (run g W law) (event bad) ≤ Work.error n Q + mass μ hit := by
  change mass (run g W law) (event bad) ≤ Work.error n Q + mass μ (fun z => hit (z.1,z.2))
  rw [averageRun a.keys (good g W) (fun x _ => dist g W x) (event bad) (fun x _ => bad x)
    (fun _ h => h) (fun _ _ _ => Iff.rfl),
    Live.mass_simTapeJoint_eq_avg a.keys (fun x sw => hit (x,sw))]
  have per (x : Keys h) :
      (if _ : good g W x then mass ((dist g W x).map projectView) (bad x) else 0) ≤
      mass τ (fun sw => hit (x,sw)) + Live.overhead n r := by
    unfold good GoodKey
    rw [dif_pos trivial]
    refine (Live.simulate_of_close _ (plan g x).client k _ (perKey g W x) (bad x)).trans
      (add_le_add (restrict _ _ _ ?_) le_rfl)
    rintro sw hs ⟨e,ok⟩
    exact sub (x,sw) ⟨hs,ok⟩ e
  refine (avg_mono per).trans ?_
  rw [avg_add,avg_const,Work.exactError,add_comm]
  exact add_le_add (Work.increase n (reads g W law a)) le_rfl

theorem sound (a : Meter g W law Q) :
    mass (run g W law) (event (unsound g W)) ≤ min 1 (Work.error n Q) := by
  refine le_min (yes_le_one _) ((transfer g W law a _ (fun _ => False)
    (fun z ok => explained g W z.1 z.2 ok)).trans_eq ?_)
  simp [V2.Campaign.mass,V2.ZK.yes,PMF.map_apply]

#print axioms supported
#print axioms reads
#print axioms transfer
#print axioms sound
end V2Model.D1Route
