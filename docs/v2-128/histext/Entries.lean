import histext.Select
import histext.Adaptive

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open V2.Sound.IOP V2.Sound.IOP.Payment V2.Cost2

variable {I V : Type} {h n r k : ℕ} (g : Redirect3.Game d1 I V h n r k)
    (m : Menu g v2Geometry) (P : ReplayLog I V n r k)
    (checked : ∀ tr a, g.accept tr a → validPublic a.pay) (unused : SpendEntryB3)
local notation "R" => recovery g (batch g P checked)

def explains (z : Sample h n r) (i : Fin k) (e : SpendEntryB3) :=
  let a := offered g R z i
  ∃ hv : validate a.pay = some a.pay.toStatement,
    e.pub = publicPaymentOfValidated _ _ hv ∧ Spend e.pub e.wit ∧
    ∃ w, (allRows g m P z).val i = some w ∧ Valid (baseB3 a.pay.toStatement v2Geometry) w ∧
      e.wit.sk = rowDigest w 12 0 ∧ e.wit.salt = noteSalt w 28 ∧
      e.wit.changeSalt = noteSalt w 492 ∧ e.wit.recipientSalt = noteSalt w 444

theorem build (z : Sample h n r) (i : Fin k) (ok : (R).ok z.1 z.2)
    (acc : g.accept (view g R z).1 (offered g R z i)) :
    ∃ e, explains g m P checked z i e := by
  obtain ⟨w,hit,hw⟩ := chosenRows g m P checked z ok i acc
  have hv := (validated _ _).mpr ⟨checked _ _ acc,rfl⟩
  obtain ⟨wit,spend,fields⟩ := spendOfAir v2Geometry _ _ w hv hw
  exact ⟨⟨_,wit⟩,hv,rfl,spend,w,hit,hw,fields⟩

def selectedEntry (z : Sample h n r) (i : Fin k) :=
  if h : (R).ok z.1 z.2 ∧ g.accept (view g R z).1 (offered g R z i) then
    (build g m P checked z i h.1 h.2).choose else unused

theorem tied (z : Sample h n r) (i : Fin k) (ok : (R).ok z.1 z.2)
    (acc : g.accept (view g R z).1 (offered g R z i)) :
    explains g m P checked z i (selectedEntry g m P checked unused z i) := by
  rw [selectedEntry,dite_eq_left ⟨ok,acc⟩]
  exact (build g m P checked z i ok acc).choose_spec

def entries : SpendsB3 g R where
  extractB3 := selectedEntry g m P checked unused
  correct z ok := by
    intro i a acc
    obtain ⟨_,he,hsp,_⟩ := tied g m P checked unused z i ok acc
    exact ⟨congrArg PublicPayment24.nullifier he,hsp⟩

theorem bound : BoundEntries g R (entries g m P checked unused) := by
  intro z ok i a acc
  obtain ⟨hv,he,_⟩ := tied g m P checked unused z i ok acc
  exact ⟨hv,he⟩

open V2.Sound.RO V2.ZK5.Campaign.Seeded.Online.Wire

theorem simLength (f : I → PublicPayment)
    (c : V2.ZK3.Campaign.Seeded.Online.Wire.Client I V n r)
    (tr : Exchange.Trace) (l : List I) (store : V2.ZK5.Campaign.Deferred.Store)
    (o : Live.CampaignOut I V)
    (ho : o ∈ (interact v2EquivF_comp f (Sample.logClient c tr l) store).support) :
    o.2.1.length = l.length + n := by
  induction c generalizing tr l store with
  | done =>
    simp only [Sample.logClient,interact,PMF.support_map] at ho
    obtain ⟨_,_,rfl⟩ := ho
    rfl
  | ask b c ih =>
    simp only [Sample.logClient,interact] at ho
    obtain ⟨_,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    exact ih _ _ _ _ h
  | pay i c ih =>
    simp only [Sample.logClient,interact] at ho
    obtain ⟨_,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    have e := ih _ _ _ _ h
    rw [List.length_cons] at e
    omega

variable (send : Submit g)
local notation "G" => extended g send

theorem replayLength (rec : Recovery G) (proj : projection g send rec) (x : Keys h)
    (t : Live.Tape n r) (ht : t ∈ (simWorldLaw v2EquivF_comp n r).support) :
    (view G rec (x,t)).2.length = n := by
  have v : view G rec (x,t) ∈ ((Sample.sim g x).map (projectView ∘ label)).support := by
    rw [proj x,PMF.support_map]
    exact ⟨t,ht,rfl⟩
  rw [PMF.support_map] at v
  obtain ⟨o,ho,eq⟩ := v
  have sz := simLength (Sample.convert ∘ g.wallet x) (plan g x).client [] []
    V2.ZK5.Campaign.Seeded.Online.start o ho
  rw [← eq]
  simpa only [Function.comp_apply,projectView,label,List.length_map,List.length_nil,zero_add] using sz

#print axioms tied
#print axioms bound
#print axioms simLength
#print axioms replayLength
end V2Model.B3.Hist
