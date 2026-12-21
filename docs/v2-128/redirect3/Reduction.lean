import redirect3.Game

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

variable {h n r k : ℕ} {I V : Type} {f : Derive} (g : Game f I V h n r k)

/-- The extraction interface distinguishes the proof system from the salt rule.
The candidate list is computed without access to the honest notes. -/
structure Recovery where
  observe : Live.Plan I V n r k → Live.Tape n r → View I
  recover : Live.Plan I V n r k → Live.Tape n r → Answers k
  ok : Keys h → Live.Tape n r → Prop
  opened : ∀ x sw, ok x sw →
    let b := plan g x
    let v := observe b sw
    ∀ i, g.accept v.1 (b.submit v i) → Live.fresh b.family v (b.submit v i) →
      ∃ y, recover b sw i = some y ∧ nf y = (b.submit v i).pay.nullifier

abbrev Sample (h n r : ℕ) := Keys h × Live.Tape n r
variable (R : Recovery g)

def view (z : Sample h n r) := R.observe (plan g z.1) z.2
def answers (z : Sample h n r) := R.recover (plan g z.1) z.2
def inputs (z : Sample h n r) :=
  (targets g z.1 (view g R z)).map (Note.input f z.1) ++
  (List.finRange k).filterMap (answers g R z)

/-- Evaluate each nullifier once, then compare stored fields. -/
def collision (xs : List Input20) : Option NullifierPair :=
  let rows := xs.map fun x => (x,nf x)
  ((rows.product rows).find? fun e => decide (e.1.1 ≠ e.2.1 ∧ e.1.2 = e.2.2)).map
    fun e => ⟨e.1.1,e.2.1⟩

theorem findCollision {xs : List Input20} {a b : Input20} (ha : a ∈ xs) (hb : b ∈ xs)
    (ne : a ≠ b) (eq : nf a = nf b) :
    ∃ p, collision xs = some p ∧ p.valid := by
  let rows := xs.map fun x => (x,nf x)
  let test := fun e : (Input20 × Key) × (Input20 × Key) =>
    decide (e.1.1 ≠ e.2.1 ∧ e.1.2 = e.2.2)
  have hit : ((rows.product rows).find? test).isSome := by
    rw [List.find?_isSome]
    exact ⟨((a,nf a),(b,nf b)),List.mem_product.mpr
      ⟨List.mem_map_of_mem ha,List.mem_map_of_mem hb⟩,decide_eq_true ⟨ne,eq⟩⟩
  obtain ⟨⟨u,v⟩,res⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨hu,hv⟩ := List.mem_product.mp (List.mem_of_find?_eq_some res)
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
  exact ⟨⟨x,y⟩,congrArg (Option.map fun e : (Input20 × Key) × (Input20 × Key) => NullifierPair.mk e.1.1 e.2.1) res,
    by
      change x ≠ y ∧ nf x = nf y
      have proof := List.find?_some res
      exact of_decide_eq_true proof⟩

def nfHit (z : Sample h n r) := success (collision ∘ inputs g R) NullifierHashCR_24 z
def ownerHit (z : Sample h n r) := guessed z.1 (answers g R z)

structure History where
  ledger : Sample h n r → CampaignLedger
  valid : ∀ z, R.ok z.1 z.2 → LedgerValid (profile f) (ledger z)
  registered : ∀ z, R.ok z.1 z.2 → ∀ b ∈ targets g z.1 (view g R z),
    b.backed f z.1 (ledger z)

variable (H : History g R)

def saltHit (z : Sample h n r) := success (reduceSalt ∘ H.ledger) (SaltFamilyCR_24 f) z

/-- A fresh spend opens the protected serial. In the replay case we compare
origins as well as inputs, so even a duplicate at an unrequested note counts. -/
theorem classify (z : Sample h n r) (ok : R.ok z.1 z.2)
    (bad : win g z.1 (view g R z)) :
    ownerHit g R z ∨ nfHit g R z ∨ saltHit g R H z := by
  let x := z.1
  let v := view g R z
  let p := plan g x
  obtain ⟨i,acc,b,hb,eq,unauth⟩ := bad
  let a := p.submit v i
  have mem (d) (hd : d ∈ targets g x v) : d.input f x ∈ inputs g R z :=
    List.mem_append_left _ (List.mem_map_of_mem hd)
  by_cases fresh : Live.fresh p.family v a
  · obtain ⟨y,got,op⟩ := R.opened x z.2 ok i acc fresh
    by_cases same : y = b.input f x
    · exact .inl ⟨i,y,got,b.key,by rw [same]; exact keyPart_joinInput (x b.key) (b.path.salt f x)⟩
    · have hy : y ∈ inputs g R z := List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨i,List.mem_finRange _,got⟩)
      exact .inr (.inl (findCollision hy (mem b hb) same (op.trans eq)))
  · unfold Live.fresh at fresh
    push Not at fresh
    obtain ⟨j,hj,bytes⟩ := fresh
    let d := g.spend x j
    have hd : d ∈ targets g x v := List.mem_append_left _ (List.mem_map_of_mem hj)
    have serial : a.pay.nullifier = (g.wallet x j).data.nullifier :=
      Classical.byContradiction fun ne => publicBytes_ne_of_nullifier_ne ne bytes
    by_cases same : d.input f x = b.input f x
    · obtain ⟨u,hu,ou,su,_⟩ := H.registered z ok d hd
      obtain ⟨w,hw,ow,sw,_⟩ := H.registered z ok b hb
      have diff : u.origin ≠ w.origin := fun e =>
        unauth ⟨j,hj,ou.symm.trans (e.trans ow),bytes⟩
      have ss := (joinInput_injective same).2
      exact .inr (.inr (extract (H.valid z ok)
        ⟨u,hu,w,hw,diff,su.trans (ss.trans sw.symm)⟩))
    · exact .inr (.inl (findCollision (mem d hd) (mem b hb) same
        ((g.serial x j).trans (serial.symm.trans eq))))

theorem scanSize (z : Sample h n r) :
    (inputs g R z).length ≤ (targets g z.1 (view g R z)).length + k := by
  rw [inputs,List.length_append,List.length_map]
  exact Nat.add_le_add_left ((List.length_filterMap_le _ _).trans_eq List.length_finRange) _

#print axioms findCollision
#print axioms classify
#print axioms scanSize
end V2Model.Redirect3
