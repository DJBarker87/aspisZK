import extract9.Preimage

/- Reconstruct both payments of b3witness/ChainExample from the owner
digest, two serials and D1 outputs. No secret witness enters the solver. -/
noncomputable section
namespace V2Model.Extract9.Chain
open V2Model.B3 V2Model.B3Witness.Chain V2Model.B3.Hist Redirect3 FG V2.Redirect2
open V2.Campaign V2.SimSound3 V2.Cost2 V2.Sound.IOP V2.Sound
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable (p : Interface 1)

def initial : DepositNote := ⟨0,0,by decide,by decide,p.pk 0,1000,77,salt0⟩

def recipient := modelPoseidon24Ops.noteCommitment recipOwner ((600 : ℕ) : M) 77
  (p.output 0 salt0 true)
def change := modelPoseidon24Ops.noteCommitment (p.pk 0) ((363 : ℕ) : M) 77
  (p.output 0 salt0 false)
def nextChange := modelPoseidon24Ops.noteCommitment (p.pk 0) ((76 : ℕ) : M) 77
  (p.output 0 (p.output 0 salt0 false) false)

def first := pairHash true (recipient p) (change p)
def second := pairHash false (nextChange p) zeroDigest24

def transfer : Payment.Public :=
  { pay0 0 with
    anchor := fold false ((initial p).commitment modelPoseidon24Ops) 24 path0
    nullifier := p.serial 0 salt0
    recipient := recipient p
    change := change p
    nextRoot := merklePathFold modelPoseidon24Ops.nodeCompress (first p) 20
      (fun i => (false, Payment.emptyAt i.val))
    after := fun i => if i = 0 then first p else Payment.emptyAt i }

def withdrawal : Payment.Public :=
  { pay1 0 with
    anchor := fold true (change p) 24 (fun i =>
      if i.val = 0 then (true, recipient p)
      else (false, emptyNode modelPoseidon24Ops.nodeCompress zeroDigest24 (i.val - 1)))
    nullifier := p.serial 0 (p.output 0 salt0 false)
    change := nextChange p
    nextRoot := merklePathFold modelPoseidon24Ops.nodeCompress (second p) 20
      (fun i => if i.val = 0 then (true, first p) else (false, Payment.emptyAt i.val))
    frontier := (transfer p).after
    after := fun i => if i = 1 then
        (merkleStep modelPoseidon24Ops.nodeCompress (second p) true (first p) : Payment.Digest)
      else Payment.emptyAt i
    current := (transfer p).nextRoot }

theorem data_eq (x : X) :
    transfer (expose x) = pay0 x ∧ withdrawal (expose x) = pay1 x := ⟨rfl,rfl⟩

def wrap (d : Payment.Public) : PublicPayment :=
  if ok : Payment.validPublic d then ⟨d,ok,⟨1, fun _ => 187, ⟨0, by decide⟩⟩,fun _ => 0⟩ else req0 0

theorem requests (x : X) :
    wrap (transfer (expose x)) = req0 x ∧ wrap (withdrawal (expose x)) = req1 x := by
  rw [(data_eq x).1,(data_eq x).2]
  exact ⟨dite_eq_left (valid0 x),dite_eq_left (valid1 x)⟩

variable {V : Type} {n r k : ℕ}
    (client : (PublicPayment × PublicPayment) → Dialogue (Fin 2) V n r)
    (submit : (PublicPayment × PublicPayment) → View (Fin 2) → List Disclosure → Fin k → Offer)
    (limit : n ≤ 2^20)

def game : Game d1 (Fin 2) V 1 n r k where
  start := PublicPayment × PublicPayment
  initialView := chainGame.initialView
  wallet := chainGame.wallet
  spend := chainGame.spend
  recipient := chainGame.recipient
  plaintext := chainGame.plaintext
  strategy := client
  submit := submit
  accept := B3Replay.acceptsB3 2517
  inventory := chainGame.inventory
  serial := chainGame.serial
  limit := limit

def wallet : Extract9.Wallet (game client submit limit) where
  start p := (wrap (transfer p),wrap (withdrawal p))
  payment p i := if i = 0 then wrap (transfer p) else wrap (withdrawal p)
  note _ i := if i = 0 then target0 else target1
  text _ _ := []
  initial x _ := Prod.ext (requests x).1 (requests x).2
  payments x _ := by
    funext i
    rw [(requests x).1,(requests x).2]
    rfl
  notes _ _ := rfl
  texts _ _ := rfl

local notation "G" => game client submit limit
theorem adaptive (send : Submit G) (P : ReplayLog (Fin 2 × Option V) V n r k)
    {E : Execution 1 n r k} {level m Q u : ℕ}
    (pre : OwnerPreD1 E level) (bill : paid G (wallet client submit limit) send P E m Q u)
    (enough : 1 + 5*m ≤ Extract7.budget Q u n k)
    (len : ∀ x t, (P.trace (plan (extended G send) x) t).length ≤ Q + 1124*n)
    (serial : V2.Campaign.mass (Live.simTapeJoint (Extract7.keys 1) n r)
      (nfHit (extended G send) (recovery (extended G send)
        (batch (extended G send) P (fun _ _ ha => ha.1)))) ≤
      B3.Together.cappedWork level (Extract7.budget Q u n k + 4)) :
    eps G send P (fun _ _ ha => ha.1) ≤
      ownerBound level 1 k m (Extract7.budget Q u n k) +
        B3.Together.cappedWork level (Extract7.budget Q u n k + 4) :=
  eps_le G (wallet client submit limit) send P _ pre bill enough
    (fun z => B3.Joint3.stepsExt_le_workExt _ _ z (len z.1 z.2)) serial

#print axioms data_eq
#print axioms requests
#print axioms wallet
#print axioms adaptive
end V2Model.Extract9.Chain
