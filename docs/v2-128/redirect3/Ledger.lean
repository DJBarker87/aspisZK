import redirect3.Pin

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
open V2.Helper3 V2.Sound.RO V2.ZK3.Campaign.Seeded
open V2.Cost V2.Cost.CostM V2.Cost3
namespace Pin
variable {I V : Type} {h n r k Q : ℕ} (g : Game offset I V h n r k)

open Bridge (extractEntry entry_valid entry_nullifier)
variable (W : Wallet g)

def witness (x : Keys h) (sw : Live.Tape n r) (i : Fin k) : Option (V2.Sound.IOP.Witness V2.Sound.M) :=
  let b := plan g x
  let v := Live.seen b.family b.client sw
  let a := b.submit v i
  if Live.fresh b.family v a then
    (runBatch (Live.sim b.family b.client sw).tr_pure_final (b.submit v)).val i
  else
    match v.2.find? fun j =>
        decide (publicBytes a.pay a.env = publicBytes (b.family j).data (b.family j).envelope) with
    | some j => some (W.data x j).2.1.val
    | none => none

theorem extra (x : Keys h) (j : I) :
    Pin3TraceExtra (g.wallet x j).data.toStatement (W.data x j).2.1.val :=
  (Payment.Pin3.extractTrace (W.data x j).2.1.property).2

/-- Recover from the common batch, or use the first matching honest request. -/
theorem valid (x : Keys h) (sw : Live.Tape n r) (i : Fin k)
    (ok : (recovery g W).ok x sw)
    (acc : let v := view g (recovery g W) (x,sw)
           g.accept v.1 ((plan g x).submit v i)) :
    let b := plan g x
    let a := b.submit (Live.seen b.family b.client sw) i
    ∃ y, witness g W x sw i = some y ∧
      Pin3AirRelation a.pay.toStatement v2Geometry y := by
  intro b a
  let v := Live.seen b.family b.client sw
  change g.accept v.1 a at acc
  rw [W.verifier] at acc
  unfold witness
  dsimp only
  by_cases fr : Live.fresh b.family v a
  · rw [ite_eq_left fr]
    change Live.batchOK b.family b.client k sw at ok
    have batch := ok 1 (by have := i.isLt; omega) (fun _ => a) (fun _ => ⟨fr,acc⟩)
    obtain ⟨_,y,got,val,_⟩ := batch.1 0
    have eq : (runBatch (Live.sim b.family b.client sw).tr_pure_final (b.submit v)).val i = some y := by
      rw [runBatch,bind_val,tabM_val] at got ⊢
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

abbrev Slot (k : ℕ) := SpendEntry ⊕ Fin k

def serialOf (x : Keys h) (v : View I) : Slot k → Key
  | .inl e => e.pub.nullifier
  | .inr i => ((plan g x).submit v i).pay.nullifier

/-- Record prior authenticated spends and the slots the pool settled, in order. -/
structure Pool where
  deposits : Keys h → View I → List DepositNote
  positions : ∀ x v, PoolDepositsValid v2FaerieSaltSpec (deposits x v)
  slots : Keys h → View I → List (Slot k)
  prior : ∀ x v e, .inl e ∈ slots x v → ProfileSpendRelation (profile offset) e.pub e.wit
  accepted : ∀ x v i, .inr i ∈ slots x v → g.accept v.1 ((plan g x).submit v i)
  markers : ∀ x v, ((slots x v).map (serialOf g x v)).Nodup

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
    LedgerValid (profile offset) (ledger g W p z) := by
  let v := view g (recovery g W) z
  refine ⟨(p.positions z.1 v).valid,(p.positions z.1 v).distinctPos,?_,?_⟩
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

def history (reg : ∀ z, (recovery g W).ok z.1 z.2 →
    ∀ b ∈ targets g z.1 (view g (recovery g W) z), b.backed offset z.1 (ledger g W p z)) :
    History g (recovery g W) := ⟨ledger g W p,ledgerValid g W p,reg⟩

#print axioms valid
#print axioms ledgerValid
#print axioms history
end Pin
end V2Model.Redirect3
