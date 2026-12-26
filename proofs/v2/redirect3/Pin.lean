import redirect3.Campaign

noncomputable section
namespace V2Model.Redirect3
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
namespace Pin
variable {I V : Type} {h n r k Q : ℕ} (g : Game offset I V h n r k)

structure Wallet where
  verifier : g.accept = V2.Campaign.Pin3.accepts r
  data : ∀ x, Live.HonestData (g.wallet x)
  geom : ∀ x j, (data x j).1 = v2Geometry
  link : ∀ x j, opening (data x j).2.1.val = (g.spend x j).input offset x
  seeds : ∀ x, PMF (Randomness (universeFor traceOrder v2EquivF_comp (g.wallet x)
    (data x) (record (plan g x).client [] [])) n)
  entropy : ∀ x, CSPRNGUniform (seeds x)
  masked : ∀ x j, IsRealMasked v2EquivF_comp (statement (g.wallet x j))
    (coeffWitness (data x j).2.1.1)
    (rustActOf (statement (g.wallet x j)).statement (coeffWitness (data x j).2.1.1))
    (data x j).2.2.2

variable (W : Wallet g)
def dist (x : Keys h) := runWith traceOrder v2EquivF_comp (g.wallet x) (W.data x)
  (record (plan g x).client [] []) (W.seeds x)

def simulated (x : Keys h) :=
  Wire.interact v2EquivF_comp (g.wallet x) (record (plan g x).client [] []) start

theorem privacy (law : PMF (Keys h)) :
    Close (Live.jointCampaign law (dist g W)) (Live.jointCampaign law (simulated g))
      (pin3PrivacyBound n r 0 0) := by
  rw [Live.pin3PrivacyBound_eq]
  refine PrivateDraws.constant law _ _ fun x => ?_
  exact Close.map (runningPrivacy v2EquivF_comp (g.wallet x) (W.data x)
    (record (plan g x).client [] []) (W.seeds x) (W.entropy x) r 0 0 (by omega)
    (W.masked x)) (fun out => (x,out))

def recovery (W : Wallet g) : Recovery g where
  observe b := Live.seen b.family b.client
  recover b := Live.candidates b.family b.client b.submit
  ok x sw := Live.batchOK (g.wallet x) (plan g x).client k sw
  opened x sw ok := by
    intro b v i acc fr
    rw [W.verifier] at acc
    have batch := ok 1 (by have := i.isLt; omega) (fun _ => b.submit v i)
      (fun _ => ⟨fr,acc⟩)
    obtain ⟨_,y,got,valid,_⟩ := batch.1 0
    have eq : (runBatch (Live.sim b.family b.client sw).tr_pure_final
        (b.submit v)).val i = some y := by
      rw [runBatch,bind_val,tabM_val] at got ⊢
      exact got
    exact ⟨opening y,congrArg (Option.map V2.Redirect.opening) eq,opened valid.1⟩

include W in
theorem serial (x : Keys h) (j : I) :
    nf ((g.spend x j).input offset x) = (g.wallet x j).data.nullifier := by
  rw [← W.link]
  exact opened (s := (g.wallet x j).data.toStatement) (D := (W.data x j).1)
    (Payment.Pin3.extractTrace (W.data x j).2.1.property).1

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


variable (law : PMF (Keys h))
abbrev run := Live.jointCampaign law (dist g W)

theorem requests (out : Keys h × Live.CampaignOut I V) (mem : out ∈ (run g W law).support) :
    out.2.1.length = r ∧ out.2.2.1.length = n ∧ n ≤ 2^20 := by
  obtain ⟨x,_,hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
  rw [PMF.support_map] at hx
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
  have e := recordLength _ (W.data x) _ _ z.2 [] [] v hz
  exact ⟨e.1,e.2,g.limit⟩

structure Meter (Q : ℕ) where
  keys : WalletKeysIndependentUniform law
  runs : PMF ((Keys h × Live.CampaignOut I V) × List (Work.Call k))
  projection : runs.map Prod.fst = run g W law
  log : ∀ z ∈ runs.support, z.2.filterMap Work.requestOf = z.1.2.1
  budget : ∀ z ∈ runs.support, Work.charge z.2 ≤ Q

theorem simulate (a : Meter g W law Q) : Simulation g (recovery g W) law (dist g W) Q where
  keys := a.keys
  reads := by
    obtain ⟨z,hz⟩ := a.runs.support_nonempty
    have mem : z.1 ∈ (run g W law).support := by
      rw [← a.projection,PMF.support_map]
      exact ⟨z,hz,rfl⟩
    rw [← (requests g W law _ mem).1,← a.log z hz]
    exact (Work.count_le _).trans (a.budget z hz)
  transfer x P := Live.simulate_of_close (g.wallet x) (plan g x).client k (dist g W x)
    (runningPrivacy v2EquivF_comp (g.wallet x) (W.data x)
      (record (plan g x).client [] []) (W.seeds x) (W.entropy x) r 0 0
      (by omega) (W.masked x)) P

#print axioms privacy
#print axioms recovery
#print axioms serial
#print axioms requests
#print axioms simulate
end Pin
end V2Model.Redirect3
