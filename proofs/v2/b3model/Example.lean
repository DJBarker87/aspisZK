import b3model.Adaptive

noncomputable section
namespace V2Model.B3.One
open Redirect3 FG V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.IOP V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev X := Keys 1
def salt := v2FaerieSaltSpec.depositSalt 0 0
def deposit (x : X) : DepositNote := ⟨0,0,by decide,by decide,owner (x 0),10,77,salt⟩
def cm (x : X) := (deposit x).commitment modelPoseidon24Ops
def change (x : X) := modelPoseidon24Ops.noteCommitment (owner (x 0)) 0 77
  (d1 false (x 0) salt)

def path (i : Fin 24) : Bool × Digest24 :=
  (false,emptyNode modelPoseidon24Ops.nodeCompress zeroDigest24 (i.val-1))

def wit (x : X) : SpendWitnessB3 :=
  ⟨x 0,salt,10,10,0,zeroDigest24,zeroDigest24,owner (x 0),d1 false (x 0) salt,
   ⟨cm x,zeroDigest24,false⟩,path⟩

def leaf (x : X) : Payment.Digest := pairHash false (change x) zeroDigest24

/-- Append to a fresh lane at index zero. -/
def pay (x : X) : Payment.Public where
  transfer := false
  asset := 77
  fee := 0
  amount := 10
  anchor := fold false (cm x) 24 path
  nullifier := nf (joinInput (x 0) salt)
  recipient := zeroDigest24
  change := change x
  nextRoot := merklePathFold modelPoseidon24Ops.nodeCompress (leaf x) 20
    (fun i => (false,Payment.emptyAt i.val))
  appendIndex := 0
  frontier := Payment.emptyAt
  after i := if i = 0 then leaf x else Payment.emptyAt i
  pool := fun _ => 65
  domain := fun _ => 85
  payout := 0
  destination := fun _ => 136
  livePool := fun _ => 65
  liveDomain := fun _ => 85
  sequenceNumber := 0
  next := 1
  current := Payment.emptyAt 20

theorem valid (x : X) : Payment.validPublic (pay x) := by
  have nz (a : Fin 256) (ha : a ≠ 0) : (fun _ : Fin 32 => a) ≠ 0 :=
    fun e => ha (congrFun e 0)
  refine ⟨⟨nz 65 (by decide),nz 85 (by decide),?_,iff_of_true rfl rfl,
    fun _ => ⟨?_,?_,nz 136 (by decide)⟩⟩,⟨rfl,rfl,rfl,?_,rfl,?_⟩,
    ⟨?_,fun _ => rfl,fun _ _ _ => rfl⟩,⟨?_,?_,?_⟩⟩
  · change (0 : M).val < 2^30; decide
  · change 0 < (10 : M).val; decide
  · change (10 : M).val < 2^30; decide
  · exact Nat.zero_lt_succ _
  · intro j _ hj
    have hz : Payment.carry (pay x).toStatement = 0 := by
      change ((List.range 20).find? fun j => !(Nat.testBit 0 j)).getD 20 = 0
      decide
    rw [hz] at hj
    change (if j = 0 then (leaf x : Payment.Digest) else Payment.emptyAt j) =
      if _ then Payment.emptyAt j else Payment.emptyAt j
    rw [ite_self]; exact ite_eq_right hj
  · exact Nat.zero_le _
  · change 1 ≤ 2^20; decide
  · exact fun h => (Nat.one_ne_zero h).elim
  · intro j _ hj
    have ne : j ≠ 0 := by intro eq; subst j; change Nat.testBit 1 0 = false at hj; revert hj; decide
    exact ite_eq_right ne

def request (x : X) : PublicPayment := ⟨pay x,valid x,⟨1, fun _ => 187, ⟨0, by decide⟩⟩,fun _ => 0⟩

theorem payment (x : X) : Spend (pubOf (request x)) (wit x) := by
  refine ⟨⟨rfl,?_,?_,?_,?_,rfl,fun h => by contradiction,?_⟩,rfl,fun h => by contradiction⟩
  · change 10 = 10 + 0 + (0 : M).val
    decide
  · change change x = modelPoseidon24Ops.noteCommitment (owner (x 0))
      ((0 : ℕ) : M) 77 (d1 false (x 0) salt)
    rw [Nat.cast_zero]
    rfl
  · change (10 : M).val = 10
    decide
  · rfl
  · rfl

def target : Note 1 := ⟨.deposit 0 0,0,.deposit 0 0 0⟩
def offer (p : PublicPayment) : Offer :=
  ⟨p.data,p.envelope,[],[],fun _ => 0,⟨fun _ => 0,0⟩⟩

/-- The model client requests one withdrawal and resubmits the exact public payment.
The inventory records the checkpoint before settlement. -/
def game : Game d1 Unit Unit 1 1 0 1 where
  start := PublicPayment
  initialView := request
  wallet x _ := request x
  spend _ _ := target
  recipient _ := false
  plaintext _ _ := []
  strategy _ := .pay () fun _ _ => .done (PMF.pure ())
  submit p _ _ _ := offer p
  accept _ a := ∃ x, a = offer (request x)
  inventory _ _ := []
  serial _ _ := rfl
  limit := by decide

def wallet : Wallet game := ⟨fun x _ => wit x,fun x _ => payment x,fun _ _ => rfl,fun _ _ => rfl⟩

def recovery : Recovery game where
  observe _ _ := ([],[()])
  recover _ _ _ := none
  ok _ _ := True
  opened _ _ _ := by
    intro b v i _ fresh
    exact (fresh () (by change () ∈ [()]; simp) rfl).elim

def entries : SpendsB3 game recovery where
  extractB3 z _ := ⟨pubOf (request z.1),wit z.1⟩
  correct z _ _ := fun _ => ⟨rfl,payment z.1⟩

theorem bound : BoundEntries game recovery entries := by
  intro z _ i a _
  exact ⟨(Payment.validated _ _).mpr ⟨valid z.1,rfl⟩,rfl⟩

def book : HistoryB3 game recovery where
  ledger z := ⟨[deposit z.1],[]⟩
  valid z _ := by
    refine ⟨?_,?_,by simp,by simp⟩
    · intro i hi
      have eq : i = 0 := by simp at hi; omega
      subst i
      exact ⟨by change 0 < (10 : ℕ); decide,(deposit z.1).validPos,rfl⟩
    · intro i j hi hj
      simp only [List.length_singleton] at hi hj
      exact fun ne => (ne (by omega)).elim
  registered z _ b hb := by
    change b ∈ [target] at hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨_,List.mem_cons_self ..,rfl,rfl,rfl⟩

theorem registry : Complete game recovery book := by
  intro z _ c hc j _
  simp only [book,notesB3,createdNotesB3,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,
    List.map_nil,List.flatMap_nil,List.append_nil,List.mem_singleton] at hc
  subst c
  exact ⟨target,List.mem_cons_self ..,rfl,Subsingleton.elim _ _,rfl⟩

#print axioms payment
#print axioms bound
#print axioms registry
end V2Model.B3.One
