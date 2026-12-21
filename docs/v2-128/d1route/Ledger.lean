import d1route.Wallet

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

def recovery (W : Wallet g) : Recovery g where
  observe b := Live.seen b.family b.client
  recover b := Live.candidates b.family b.client b.submit
  ok _ sw := sw ∈ (simWorldLaw v2EquivF_comp n r).support ∧
    Live.batchOK (g.wallet _) (plan g _).client k sw
  opened x sw ok := by
    intro b v i acc fr
    rw [W.verifier] at acc
    have batch := ok.2 1 (by have := i.isLt; omega) (fun _ => b.submit v i)
      (fun _ => ⟨fr,acc⟩)
    obtain ⟨_,y,got,valid,_⟩ := batch.1 0
    have eq : (V2.Campaign.Pin3.runBatch (Live.sim b.family b.client sw).tr_pure_final
        (b.submit v)).val i = some y := by
      rw [V2.Campaign.Pin3.runBatch,bind_val,tabM_val] at got ⊢
      exact got
    exact ⟨opening y,congrArg (Option.map V2.Redirect.opening) eq,openedD1 valid.1⟩

open Bridge (extractEntry entry_valid entry_nullifier)
variable (W : Wallet g)

def witness (x : Keys h) (sw : Live.Tape n r) (i : Fin k) : Option (V2.Sound.IOP.Witness V2.Sound.M) :=
  let b := plan g x
  let v := Live.seen b.family b.client sw
  let a := b.submit v i
  if Live.fresh b.family v a then
    (V2.Campaign.Pin3.runBatch (Live.sim b.family b.client sw).tr_pure_final (b.submit v)).val i
  else
    match v.2.find? fun j =>
        decide (publicBytes a.pay a.env = publicBytes (b.family j).data (b.family j).envelope) with
    | some j => some (W.data x j).2.1.val
    | none => none

theorem extra (x : Keys h) (j : I) :
    D1TraceExtra (g.wallet x j).data.toStatement (W.data x j).2.1.val :=
  (Payment.Pin3.extractTrace (W.data x j).2.1.property).2

/-- Recover from the common batch, or use the first matching honest request. -/
theorem valid (x : Keys h) (sw : Live.Tape n r) (i : Fin k)
    (ok : (recovery g W).ok x sw)
    (acc : let v := view g (recovery g W) (x,sw)
           g.accept v.1 ((plan g x).submit v i)) :
    let b := plan g x
    let a := b.submit (Live.seen b.family b.client sw) i
    ∃ y, witness g W x sw i = some y ∧
      D1AirRelation a.pay.toStatement v2Geometry y := by
  intro b a
  let v := Live.seen b.family b.client sw
  change g.accept v.1 a at acc
  rw [W.verifier] at acc
  unfold witness
  dsimp only
  by_cases fr : Live.fresh b.family v a
  · rw [ite_eq_left fr]
    have batch := ok.2 1 (by have := i.isLt; omega) (fun _ => a) (fun _ => ⟨fr,acc⟩)
    obtain ⟨_,y,got,val,_⟩ := batch.1 0
    have eq : (V2.Campaign.Pin3.runBatch (Live.sim b.family b.client sw).tr_pure_final (b.submit v)).val i = some y := by
      rw [V2.Campaign.Pin3.runBatch,bind_val,tabM_val] at got ⊢
      exact got
    exact ⟨y,eq,val⟩
  · rw [ite_eq_right fr]
    let pred := fun j => decide
      (publicBytes a.pay a.env = publicBytes (b.family j).data (b.family j).envelope)
    have hit : (v.2.find? pred).isSome := by
      rw [List.find?_isSome]
      unfold Live.fresh at fr
      push Not at fr
      obtain ⟨j,hj,eq⟩ := fr
      exact ⟨j,hj,decide_eq_true eq⟩
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hit
    have e : pred j = true := List.find?_some hj
    have bytes : publicBytes a.pay a.env = publicBytes (b.family j).data (b.family j).envelope :=
      of_decide_eq_true e
    have replay := Live.replayValid (Q := r) b.family (fun _ _ => a) (W.data x)
      (W.geom x) (extra g W x) (v.1,[j]) i acc (fun h => h j (by simp) bytes)
    obtain ⟨l,hl,val⟩ := replay
    have same : l = j := List.mem_singleton.mp hl
    subst l
    refine ⟨_,?_,val⟩
    change (match v.2.find? pred with
      | some u => some (W.data x u).2.1.val | none => none) = _
    rw [hj]

variable (p : Pool g)

def entry (z : Sample h n r) : Slot k → SpendEntry
  | .inl e => e
  | .inr i =>
      let a := (plan g z.1).submit (view g (recovery g W) z) i
      extractEntry a ((witness g W z.1 z.2 i).getD (fun _ _ => 0))

def ledger (z : Sample h n r) : CampaignLedger :=
  let v := view g (recovery g W) z
  ⟨p.deposits z.1 v,(p.slots z.1 v).map (entry g W z)⟩

theorem ledgerValid (z : Sample h n r) (ok : (recovery g W).ok z.1 z.2) :
    LedgerValid (profile d1) (ledger g W p z) := by
  let v := view g (recovery g W) z
  refine ⟨fun i hi => let h := (p.positions z.1 v).valid i hi; ⟨h.1, h.2.1, h.2.2.1⟩,
    (p.positions z.1 v).distinctPos,?_,?_⟩
  · intro j hj
    have mem := List.getElem_mem hj
    obtain ⟨s,hs,e⟩ := List.mem_map.mp mem
    rw [← e]
    cases s with
    | inl a => exact p.prior z.1 v a hs
    | inr i =>
      have acc := p.accepted z.1 v i hs
      obtain ⟨y,got,val⟩ := valid g W z.1 z.2 i ok acc
      rw [W.verifier] at acc
      simp only [entry,got,Option.getD_some]
      exact (entry_valid acc.1.1 val).1
  · have distinct : ((ledger g W p z).spends.map fun e => e.pub.nullifier).Nodup := by
      have same : (fun s => (entry g W z s).pub.nullifier) = serialOf g z.1 v := by
        funext s
        cases s with
        | inl => rfl
        | inr i => exact entry_nullifier _ _
      change (((p.slots z.1 v).map (entry g W z)).map fun e => e.pub.nullifier).Nodup
      rw [List.map_map,Function.comp_def,same]
      exact p.markers z.1 v
    intro i j hi hj ne eq
    apply ne
    have inj := List.nodup_iff_injective_get.mp distinct
    have same := @inj ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ (by simpa using eq)
    exact congrArg Fin.val same

def spends : Spends g (recovery g W) where
  extract z i := entry g W z (.inr i)
  correct z ok i := by
    intro a acc
    obtain ⟨y,got,val⟩ := valid g W z.1 z.2 i ok acc
    rw [W.verifier] at acc
    simp only [entry,got,Option.getD_some]
    exact ⟨Bridge.entry_nullifier _ _,(Bridge.entry_valid acc.1.1 val).1⟩

def unsound (x : Keys h) (v : View I) :=
  let b := plan g x
  ¬ Live.explained b.family b.client b.submit (W.data x) v


theorem explained (x : Keys h) (sw : Live.Tape n r)
    (ok : (recovery g W).ok x sw) :
    ¬ unsound g W x (view g (recovery g W) (x,sw)) := by
  intro bad
  exact bad ⟨Live.replayValid _ _ (W.data x) (W.geom x) (extra g W x) _,
    sw,ok.1,rfl,ok.2⟩

/-- These are the two registry conditions on one ledger at one key vector. -/
structure Registered (x : Keys h) (L : CampaignLedger) (bs : List (Note h)) : Prop where
  present : ∀ b ∈ bs, b.backed d1 x L
  complete : ∀ c ∈ notes L, ∀ j, c.owner = owner (x j) →
    ∃ b ∈ bs, b.origin = c.origin ∧ b.key = j ∧ b.path.salt d1 x = c.salt

def Registry :=
  ∀ z, (recovery g W).ok z.1 z.2 →
    Registered z.1 (ledger g W p z) (targets g z.1 (view g (recovery g W) z))

def history (reg : Registry g W p) : History g (recovery g W) :=
  ⟨ledger g W p,ledgerValid g W p,fun z ok => (reg z ok).present⟩

/-- Quantify over the actual created notes and every accepted slot. -/
def intact (z : Sample h n r) :=
  let v := view g (recovery g W) z
  ∀ i, let a := (plan g z.1).submit v i
       let e := entry g W z (.inr i)
       g.accept v.1 a → ∀ c ∈ notes (ledger g W p z), ∀ j, c.owner = owner (z.1 j) →
       (inputCommitment24 modelPoseidon24Ops e.pub e.wit = c.commitment ∨
         a.pay.nullifier = nf (joinInput (z.1 j) c.salt)) →
       ∃ l ∈ v.2, (g.spend z.1 l).origin = c.origin ∧ sameBytes a (g.wallet z.1 l)

def joint (x : Keys h) (v : View I) :=
  unsound g W x v ∨ win g x v ∨
    ¬ ∃ sw ∈ (simWorldLaw v2EquivF_comp n r).support,
      view g (recovery g W) (x,sw) = v ∧ (recovery g W).ok x sw ∧
      LedgerValid (profile d1) (ledger g W p (x,sw)) ∧
      ¬ repeated (ledger g W p (x,sw)) ∧ intact g W p (x,sw)

theorem cover (reg : Registry g W p) (x : Keys h) (v : View I) (bad : joint g W p x v) :
    fullLoss g (recovery g W) (history g W p reg) (spends g W) x v := by
  by_cases red : win g x v
  · exact .inl red
  right
  rintro ⟨sw,hs,rfl,ok,distinct,clean⟩
  have good := ledgerValid g W p (x,sw) ok
  rcases bad with missing | diverted | no
  · exact explained g W x sw ok missing
  · exact red diverted
  apply no
  refine ⟨sw,hs,rfl,ok,good,distinct,?_⟩
  intro i a e acc c hc j own same
  obtain ⟨b,hb,orig,key,salt⟩ := (reg (x,sw) ok).complete c hc j own
  by_contra denied
  have unauth : ¬ authorised g x (view g (recovery g W) (x,sw)) b a := by
    rintro ⟨l,hl,eq,bytes⟩
    exact denied ⟨l,hl,eq.trans orig,bytes⟩
  rcases same with cm | nfEq
  · have own' : c.owner = owner (x b.key) := by rw [key]; exact own
    exact clean ⟨i,acc,b,hb,c,hc,orig.symm,salt.symm,own',cm,unauth⟩
  · exact red ⟨i,acc,b,hb,by rw [Note.input,key,salt]; exact nfEq,unauth⟩

#print axioms recovery
#print axioms valid
#print axioms ledgerValid
#print axioms explained
#print axioms spends
#print axioms history
#print axioms cover
end V2Model.D1Route
