import fgred.Reduction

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

variable {h n r k : ℕ} {I V : Type}

/-- A wallet follows either output recursively, starts from a pool deposit,
or receives a note whose salt was derived by an external spender.
The key index can change at every hop. -/
inductive Path (h : ℕ)
  | deposit (lane : Fin 8) (position : Fin (2^20))
  | output (parent : Path h) (spentBy : Fin h) (recipient : Bool)
  | external (salt : Key)

def Path.received {h : ℕ} (f : Derive) (spender parentSalt : Key) (recipient : Bool := true) :
    Path h :=
  .external (f recipient spender parentSalt)

def Path.salt (f : Derive) (x : Keys h) : Path h → Key
  | .deposit l i => v2FaerieSaltSpec.depositSalt l i
  | .output p j b => f b (x j) (p.salt f x)
  | .external s => s

theorem Path.salt_external (f : Derive) (x : Keys h) (s : Key) :
    (Path.external s).salt f x = s := rfl

theorem Path.salt_received (f : Derive) (x : Keys h) (spender parentSalt : Key)
    (recipient : Bool) :
    (Path.received f spender parentSalt recipient).salt f x =
      f recipient spender parentSalt := rfl

structure Note (h : ℕ) where
  path : Path h
  key : Fin h
  origin : NoteOrigin

def Note.input (f : Derive) (x : Keys h) (a : Note h) :=
  joinInput (x a.key) (a.path.salt f x)

def Note.backed (f : Derive) (x : Keys h) (L : CampaignLedger) (a : Note h) :=
  ∃ c ∈ notes L, c.origin = a.origin ∧ c.salt = a.path.salt f x ∧ c.owner = owner (x a.key)

structure Disclosure where
  payment : PublicPayment
  /-- The derived salt and the recipient's full auxiliary data, including
  the decrypted amount and any delivery metadata. -/
  received : Option (Key × Bytes)

/-- The request can encode the preceding history. The client sees a delivery
and the actual proof result before choosing the next hash or payment. -/
inductive Dialogue (I V : Type) : ℕ → ℕ → Type
  | done (out : PMF V) : Dialogue I V 0 0
  | ask {n r : ℕ} (b : Bytes) (next : V2.Sound.RO.Digest → Dialogue I V n r) : Dialogue I V n (r+1)
  | pay {n r : ℕ} (i : I) (next : Disclosure → Result → Dialogue I V n r) : Dialogue I V (n+1) r

def compile (answer : I → Disclosure) :
    {n r : ℕ} → Dialogue I V n r → Client I V n r
  | _,_,.done out => .done out
  | _,_,.ask b next => .ask b fun y => compile answer (next y)
  | _,_,.pay i next => .pay i fun res => compile answer (next (answer i) res)

structure Game (f : Derive) (I V : Type) (h n r k : ℕ) where
  start : Type
  initialView : Keys h → start
  wallet : Keys h → I → PublicPayment
  spend : Keys h → I → Note h
  recipient : I → Bool
  plaintext : Keys h → I → Bytes
  strategy : start → Dialogue I V n r
  submit : start → View I → List Disclosure → Fin k → Offer
  accept : Trace → Offer → Prop
  inventory : Keys h → View I → List (Note h)
  serial : ∀ x j, nf ((spend x j).input f x) = (wallet x j).data.nullifier
  limit : n ≤ 2^20

variable {f : Derive} (g : Game f I V h n r k)

def answer (x : Keys h) (j : I) : Disclosure :=
  let a := g.spend x j
  let p := g.wallet x j
  ⟨p, if g.recipient j && p.data.transfer then
      some (f true (x a.key) (a.path.salt f x),g.plaintext x j) else none⟩

def plan (x : Keys h) : Live.Plan I V n r k :=
  ⟨g.wallet x, compile (answer g x) (g.strategy (g.initialView x)),
   fun v => g.submit (g.initialView x) v (v.2.map (answer g x))⟩

def targets (x : Keys h) (v : View I) :=
  v.2.map (g.spend x) ++ g.inventory x v

def sameBytes (a : Offer) (p : PublicPayment) :=
  publicBytes a.pay a.env = publicBytes p.data p.envelope

def authorised (x : Keys h) (v : View I) (b : Note h) (a : Offer) :=
  ∃ j ∈ v.2, (g.spend x j).origin = b.origin ∧ sameBytes a (g.wallet x j)

/-- No freshness test in the winning event. Inventory includes notes for which
the wallet never received a proof request. -/
def win (x : Keys h) (v : View I) :=
  ∃ i, let a := (plan g x).submit v i
       g.accept v.1 a ∧
       ∃ b ∈ targets g x v, a.pay.nullifier = nf (b.input f x) ∧ ¬ authorised g x v b a

def changed (u w : Payment.Public) :=
  u.transfer ≠ w.transfer ∨ (u.transfer = true ∧ u.recipient ≠ w.recipient) ∨
  (u.transfer = false ∧ (u.destination ≠ w.destination ∨ u.amount ≠ w.amount)) ∨
  u.fee ≠ w.fee ∨ u.payout ≠ w.payout

theorem binds {a : Offer} {p : PublicPayment} (diff : changed a.pay p.data) :
    ¬ sameBytes a p := by
  intro e
  rcases diff with h | ⟨h,d⟩ | ⟨h,d|d⟩ | h | h
  · exact publicBytes_ne_of_transfer_ne h e
  · exact publicBytes_ne_of_recipient_ne h d e
  · exact publicBytes_ne_of_destination_ne h d e
  · exact publicBytes_ne_of_amount_ne h d e
  · exact publicBytes_ne_of_fee_ne h e
  · exact publicBytes_ne_of_payout_ne h e

/-- If the wallet issues conflicting instructions for the same origin, a replay
of either counts as authorised. With a single instruction every change wins. -/
theorem alteration (x : Keys h) (v : View I) (i : Fin k) (j : I) (hj : j ∈ v.2)
    (unique : ∀ l ∈ v.2, (g.spend x l).origin = (g.spend x j).origin →
      (g.wallet x l).data = (g.wallet x j).data)
    (acc : g.accept v.1 ((plan g x).submit v i))
    (eq : ((plan g x).submit v i).pay.nullifier = (g.wallet x j).data.nullifier)
    (diff : changed ((plan g x).submit v i).pay (g.wallet x j).data) : win g x v := by
  refine ⟨i,acc,g.spend x j,List.mem_append_left _ (List.mem_map_of_mem hj),
    eq.trans (g.serial x j).symm,?_⟩
  rintro ⟨l,hl,orig,bytes⟩
  exact binds (p := g.wallet x l) (by rw [unique l hl orig]; exact diff) bytes

theorem unrequested (x : Keys h) (v : View I) (i : Fin k) (b : Note h)
    (mem : b ∈ g.inventory x v) (none : ∀ j ∈ v.2, (g.spend x j).origin ≠ b.origin)
    (acc : g.accept v.1 ((plan g x).submit v i))
    (eq : ((plan g x).submit v i).pay.nullifier = nf (b.input f x)) : win g x v := by
  refine ⟨i,acc,b,List.mem_append_right _ mem,eq,?_⟩
  rintro ⟨j,hj,same,_⟩
  exact none j hj same

#print axioms Path.salt_external
#print axioms Path.salt_received
#print axioms binds
#print axioms alteration
#print axioms unrequested
end V2Model.Redirect3
