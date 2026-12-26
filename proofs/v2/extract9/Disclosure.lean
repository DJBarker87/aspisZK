import extract8.Campaign

noncomputable section
namespace V2Model.Extract9
open V2Model.B3 V2Model.B3.Hist Redirect3 FG V2.Redirect V2.Redirect2
open V2.Campaign V2.SimSound3 V2.Cost2 V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h n r k : ℕ}

/-- Public owner digests and adaptive wallet queries. Both output salts
are available to the reduction even when only the recipient learns a salt. -/
structure Interface (h : ℕ) where
  pk : Fin h → Key
  serial : Fin h → Key → Key
  output : Fin h → Key → Bool → Key

def expose (x : Keys h) : Interface h where
  pk j := owner (x j)
  serial j salt := nf (joinInput (x j) salt)
  output j salt b := d1 b (x j) salt

def saltOf (p : Interface h) : Redirect3.Path h → Key
  | .deposit l i => v2FaerieSaltSpec.depositSalt l i
  | .external s => s
  | .output prev j b => p.output j (saltOf p prev) b

theorem path_eq (x : Keys h) (a : Redirect3.Path h) :
    saltOf (expose x) a = a.salt d1 x := by
  induction a with
  | deposit | external => rfl
  | output prev j b ih => rw [saltOf,ih]; rfl

variable (g : Game d1 I V h n r k)

/-- Only the wallet has to implement these functions of the interface.
The strategy, reply continuations and final submission remain arbitrary. -/
structure Wallet where
  start : Interface h → g.start
  payment : Interface h → I → PublicPayment
  note : Interface h → I → Note h
  text : Interface h → I → Bytes
  initial : ∀ x, GoodKey x → start (expose x) = g.initialView x
  payments : ∀ x, GoodKey x → payment (expose x) = g.wallet x
  notes : ∀ x, GoodKey x → note (expose x) = g.spend x
  texts : ∀ x, GoodKey x → text (expose x) = g.plaintext x

variable (w : Wallet g)

theorem serial_eq (x : Keys h) (ok : GoodKey x) (i : I) :
    let a := w.note (expose x) i
    (expose x).serial a.key (saltOf (expose x) a.path) =
      (w.payment (expose x) i).data.nullifier := by
  dsimp only
  rw [w.notes x ok,w.payments x ok,path_eq]
  exact g.serial x i

def reply (p : Interface h) (i : I) : Disclosure :=
  let a := w.note p i
  let b := w.payment p i
  ⟨b, if g.recipient i && b.data.transfer then
    some (p.output a.key (saltOf p a.path) true, w.text p i) else none⟩

theorem reply_eq (x : Keys h) (ok : GoodKey x) :
    reply g w (expose x) = answer g x := by
  funext i
  dsimp only [reply]
  rw [w.notes x ok,w.payments x ok,w.texts x ok,path_eq]
  rfl

variable (send : Submit g)
local notation "G" => extended g send

def dialogue (p : Interface h) : Live.Plan (I × Option V) V n r k :=
  let start := w.start p
  let respond := fun i : I × Option V => reply g w p i.1
  ⟨fun i => w.payment p i.1, compile respond (relabel (g.strategy start)), fun v =>
    let ds := v.2.map respond
    match v.2.head?.bind Prod.snd with
    | none => g.submit start (erase v) ds
    | some y => send start (erase v) ds y⟩

theorem dialogue_eq (x : Keys h) (ok : GoodKey x) :
    dialogue g w send (expose x) = plan G x := by
  unfold dialogue
  rw [w.initial x ok,w.payments x ok,reply_eq g w x ok]
  rfl

variable (P : ReplayLog (I × Option V) V n r k)

/-- All slots are returned, with no test for readiness or acceptance. -/
def solve (p : Interface h) (t : Live.Tape n r) : Answers k :=
  let b := dialogue g w send p
  Extract7.read (P.trace b t,b.submit (P.observe b t))

theorem solve_eq (valid : ∀ z a, g.accept z a → V2.Sound.IOP.Payment.validPublic a.pay)
    (x : Keys h) (ok : GoodKey x) (t : Live.Tape n r) :
    solve g w send P (expose x) t = answers G (recovery G (batch G P valid)) (x,t) := by
  unfold solve
  rw [dialogue_eq g w send x ok]
  rfl

#print axioms path_eq
#print axioms serial_eq
#print axioms reply_eq
#print axioms dialogue_eq
#print axioms solve_eq
end V2Model.Extract9
