import redirect3.Bound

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

open V2.Funds.UtxoConservation24
namespace D1

variable {I V : Type} {h n r k : ℕ} (g : Game d1 I V h n r k)
    (R : Recovery g) (H : History g R) (E : Spends g R)

def Complete :=
  ∀ z, R.ok z.1 z.2 →
    ∀ c ∈ notes (H.ledger z), ∀ j, c.owner = owner (z.1 j) →
      ∃ b ∈ targets g z.1 (view g R z),
        b.origin = c.origin ∧ b.key = j ∧ b.path.salt d1 z.1 = c.salt

def intact (z : Sample h n r) :=
  let v := view g R z
  ∀ i, let a := (plan g z.1).submit v i
       let e := E.extract z i
       g.accept v.1 a → ∀ c ∈ notes (H.ledger z), ∀ j, c.owner = owner (z.1 j) →
       (inputCommitment24 modelPoseidon24Ops e.pub e.wit = c.commitment ∨
         a.pay.nullifier = nf (joinInput (z.1 j) c.salt)) →
       ∃ l ∈ v.2, (g.spend z.1 l).origin = c.origin ∧ sameBytes a (g.wallet z.1 l)

def joint (x : Keys h) (v : View I) :=
  win g x v ∨ ¬ ∃ sw ∈ (simWorldLaw v2EquivF_comp n r).support,
    view g R (x,sw) = v ∧ R.ok x sw ∧ LedgerValid (profile d1) (H.ledger (x,sw)) ∧
    ¬ repeated (H.ledger (x,sw)) ∧ intact g R H E (x,sw)

theorem cover (reg : Complete g R H) (x : Keys h) (v : View I) (bad : joint g R H E x v) :
    fullLoss g R H E x v := by
  by_cases red : win g x v
  · exact .inl red
  right
  rintro ⟨sw,hs,rfl,ok,distinct,clean⟩
  apply bad.resolve_left red
  refine ⟨sw,hs,rfl,ok,H.valid _ ok,distinct,?_⟩
  intro i a e acc c hc j own same
  obtain ⟨b,hb,orig,key,salt⟩ := reg (x,sw) ok c hc j own
  by_contra denied
  have unauth : ¬ authorised g x (view g R (x,sw)) b a := by
    rintro ⟨l,hl,eq,bytes⟩
    exact denied ⟨l,hl,eq.trans orig,bytes⟩
  rcases same with cm | nfEq
  · have own' : c.owner = owner (x b.key) := by rw [key]; exact own
    exact clean ⟨i,acc,b,hb,c,hc,orig.symm,salt.symm,own',cm,unauth⟩
  · exact red ⟨i,acc,b,hb,by rw [Note.input,key,salt]; exact nfEq,unauth⟩

#print axioms cover
end D1
end V2Model.Redirect3

namespace V2Model
open Redirect3 FG V2.Campaign V2.Redirect2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- D1 requires simulation soundness for its own proof system. -/
theorem secureD1Adaptive {I V S O : Type} [Fintype S] {h n r k Q u : ℕ} [NeZero h]
    {curve : ℕ → ℚ} (g : Game d1 I V h n r k) (R : Recovery g)
    (H : History g R) (E : Spends g R) (reg : D1.Complete g R H)
    (law : PMF (Keys h)) (dist : Keys h → PMF (Live.CampaignOut I V))
    (s : Simulation g R law dist Q) (w : Checks g R H law Q u 6)
    (b : Binding g R H E law Q u curve)
    (ideal : D1.Model (Live.simTapeJoint law n r) (answers g R) S O (Q+u)) :
    let K := keyCost (6*h) h k (Q+u) 6
    let actual := Live.jointCampaign law dist
    mass actual (liftEvent (V := V) (win g)) ≤ bound n Q u 6 K ∧
    mass actual (liftEvent (V := V) (D1.joint g R H E)) ≤ fullBound n Q u 6 K curve := by
  have full := d1Spends law dist g R H E s w b ideal
  exact ⟨(d1Campaign law dist g R H s w ideal).1,
    (V2.SimSound3.yes_pure_decide_le _ _ _ (fun z bad => D1.cover g R H E reg z.1 _ bad)).trans full⟩

#print axioms secureD1Adaptive
end V2Model
