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

namespace Example
inductive Request | transfer | spendChange | retry deriving DecidableEq

/-- The first response determines both the next SHA request and the next
proof request. A client can include earlier replies in a later request. -/
def follow (d : Disclosure) (res : Result) : Request :=
  match d.received,res with
  | some _, .proof _ _ => .spendChange
  | _,_ => .retry

def two : Dialogue Request Unit 2 1 :=
  .pay .transfer fun d res =>
    .ask ((d.received.map Prod.snd).getD []) fun _ =>
      .pay (follow d res) fun _ _ => .done (PMF.pure ())

variable {f : Derive} {k : ℕ} (g : Game f Request Unit 2 2 1 k) (x : Keys 2)

theorem adaptive (toClient : g.recipient .transfer = true)
    (paid : (g.wallet x .transfer).data.transfer = true)
    (j : Fin 8) (bytes : Bytes) :
    let d := answer g x .transfer
    follow d (.proof j bytes) = .spendChange ∧ follow d .exhausted = .retry := by
  simp [follow,answer,toClient,paid]

def deposit : Path 2 := .deposit 0 0
def change : Path 2 := .output deposit 0 false

theorem twoHops (first : g.spend x .transfer = ⟨deposit,0,.deposit 0 0 0⟩)
    (second : g.spend x .spendChange = ⟨change,1,.spendChange 0⟩)
    (toClient : g.recipient .transfer = true)
    (paid : (g.wallet x .transfer).data.transfer = true) :
    let salt := v2FaerieSaltSpec.depositSalt 0 0
    (answer g x .transfer).received = some (f true (x 0) salt,g.plaintext x .transfer) ∧
    (g.wallet x .spendChange).data.nullifier = nf (joinInput (x 1) (f false (x 0) salt)) := by
  constructor
  · simp only [answer,toClient,paid,first,Bool.and_self,↓reduceIte]; rfl
  · rw [← g.serial,second]; rfl

/-- The smallest instance with a client-selected hash after a wallet reply. -/
theorem compiled (a : Request → Disclosure) :
    compile a two = .pay .transfer (fun res =>
      .ask (((a .transfer).received.map Prod.snd).getD []) fun _ =>
        .pay (follow (a .transfer) res) fun _ => .done (PMF.pure ())) := rfl

/-- An external spender with key `spender` and input salt `parentSalt` pays an honest
key `x 0`; the honest recipient then spends the received note and gets change. -/
def externalNote (f : Derive) (spender parentSalt : Key) : Path 2 :=
  Path.received f spender parentSalt true

def externalChange (f : Derive) (spender parentSalt : Key) : Path 2 :=
  .output (externalNote f spender parentSalt) 0 false

theorem externalHop (spender parentSalt : Key)
    (first : g.spend x .transfer = ⟨externalNote f spender parentSalt, 0, .transferRecipient 0⟩)
    (second : g.spend x .spendChange = ⟨externalChange f spender parentSalt, 1, .spendChange 1⟩) :
    let extSalt := f true spender parentSalt
    (g.wallet x .transfer).data.nullifier = nf (joinInput (x 0) extSalt) ∧
    (g.wallet x .spendChange).data.nullifier = nf (joinInput (x 1) (f false (x 0) extSalt)) := by
  constructor
  · rw [← g.serial, first]; rfl
  · rw [← g.serial, second]; rfl

#print axioms adaptive
#print axioms twoHops
#print axioms compiled
#print axioms externalHop
end Example
end V2Model.Redirect3
