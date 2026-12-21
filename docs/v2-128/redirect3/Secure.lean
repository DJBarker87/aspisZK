import redirect3.Ledger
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
namespace Pin
variable {I V : Type} {h n r k Q : ℕ} (g : Game offset I V h n r k)
    (W : Wallet g) (p : Pool g) (law : PMF (Keys h))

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

theorem sound (a : Meter g W law Q) :
    mass (run g W law) (liftEvent (V := V) (unsound g W)) ≤ min 1 (Work.error n Q) := by
  refine le_min (yes_le_one _) ((Redirect3.transfer g (recovery g W) law (dist g W)
    (simulate g W law a) (unsound g W) (fun _ => False) ?_).trans_eq ?_)
  · intro x sw hs bad ok
    exact bad ⟨Live.replayValid _ _ (W.data x) (W.geom x) (extra g W x) _,sw,hs,rfl,ok⟩
  · simp [V2.Campaign.mass,V2.ZK.yes,PMF.map_apply]

/-- Link both directions. In particular the inventory cannot omit an honest
note for which the attacker requested no proof. -/
structure Registry : Prop where
  present : ∀ z, (recovery g W).ok z.1 z.2 →
    ∀ b ∈ targets g z.1 (view g (recovery g W) z), b.backed offset z.1 (ledger g W p z)
  complete : ∀ z, (recovery g W).ok z.1 z.2 →
    ∀ c ∈ notes (ledger g W p z), ∀ j, c.owner = owner (z.1 j) →
    ∃ b ∈ targets g z.1 (view g (recovery g W) z),
      b.origin = c.origin ∧ b.key = j ∧ b.path.salt offset z.1 = c.salt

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
      LedgerValid (profile offset) (ledger g W p (x,sw)) ∧
      NoEmptyCommitment modelPoseidon24Ops (ledger g W p (x,sw)) ∧
      ¬ repeated (ledger g W p (x,sw)) ∧ intact g W p (x,sw)

theorem cover (reg : Registry g W p) (x : Keys h) (v : View I) (bad : joint g W p x v) :
    fullLoss g (recovery g W) (history g W p reg.present) (spends g W) x v := by
  by_cases red : win g x v
  · exact .inl red
  right
  rintro ⟨sw,hs,rfl,ok,distinct,clean⟩
  have good := ledgerValid g W p (x,sw) ok
  rcases bad with missing | diverted | no
  · exact missing ⟨Live.replayValid _ _ (W.data x) (W.geom x) (extra g W x) _,sw,hs,rfl,ok⟩
  · exact red diverted
  apply no
  refine ⟨sw,hs,rfl,ok,good,pin3_no_empty_commitment _ _ _ good,distinct,?_⟩
  intro i a e acc c hc j own same
  obtain ⟨b,hb,orig,key,salt⟩ := reg.complete (x,sw) ok c hc j own
  by_contra denied
  have unauth : ¬ authorised g x (view g (recovery g W) (x,sw)) b a := by
    rintro ⟨l,hl,eq,bytes⟩
    exact denied ⟨l,hl,eq.trans orig,bytes⟩
  rcases same with cm | nfEq
  · have own' : c.owner = owner (x b.key) := by rw [key]; exact own
    exact clean ⟨i,acc,b,hb,c,hc,orig.symm,salt.symm,own',cm,unauth⟩
  · exact red ⟨i,acc,b,hb,by rw [Note.input,key,salt]; exact nfEq,unauth⟩

#print axioms spends
#print axioms sound
#print axioms cover
end Pin
end V2Model.Redirect3

namespace V2Model
open Redirect3 Redirect3.Pin FG V2.Campaign V2.Redirect2 V2.ZK3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Companion to secure for adaptive PIN-3 campaigns, without a public schedule. -/
theorem secureAdaptive {I V S O : Type} [Fintype S] {h n r k Q u : ℕ} [NeZero h]
    {curve : ℕ → ℚ} (g : Game offset I V h n r k) (W : Wallet g) (p : Pool g)
    (reg : Registry g W p) (law : PMF (Keys h)) (a : Redirect3.Pin.Meter g W law Q)
    (w : Checks g (recovery g W) (history g W p reg.present) law Q u 4)
    (b : Binding g (recovery g W) (history g W p reg.present) (spends g W) law Q u curve)
    (ideal : Offset.Model (Live.simTapeJoint law n r) (answers g (recovery g W)) S O (Q+u)) :
    let K := keyCost (3*h) h k (Q+u) 4
    let actual := Redirect3.Pin.run g W law
    mass actual (liftEvent (V := V) (unsound g W)) ≤ min 1 (Work.error n Q) ∧
    mass actual (liftEvent (V := V) (win g)) ≤ bound n Q u 4 K ∧
    Close actual (Live.jointCampaign law (simulated g)) (pin3PrivacyBound n r 0 0) ∧
    mass actual (liftEvent (V := V) (Redirect3.Pin.joint g W p)) ≤ fullBound n Q u 4 K curve := by
  have s := simulate g W law a
  have keys := Offset.estimate _ _ ideal
  have full := allSpends g _ _ _ law _ s w b _ keys
  exact ⟨sound g W law a,redirect g _ _ law _ s w _ keys,privacy g W law,
    (V2.SimSound3.yes_pure_decide_le _ _ _ (fun z bad => cover g W p reg z.1 _ bad)).trans full⟩

#print axioms secureAdaptive
end V2Model
