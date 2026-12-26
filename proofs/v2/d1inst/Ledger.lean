import d1inst.Withdrawal
noncomputable section
namespace V2Model.D1Inst.Chain
open V2.Sound V2.Redirect2 FG V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def keys : Keys 1 := fun _ => dig sk

def deposit : DepositNote :=
  ⟨3,0,by decide,by decide,dig pk,1000,77,dig dep⟩

local notation "H" => modelPoseidon24Ops.nodeCompress

/-- The pair at position zero has 20 empty siblings in its lane. -/
def empty (i : ℕ) := emptyNode H zeroDigest24 i

def firstPath (i : Fin 24) : Bool × Digest24 :=
  match i.val with
  | 0 => (false,zeroDigest24)
  | 21 => (true,empty 20)
  | 22 => (true,empty 21)
  | 23 => (false,empty 22)
  | j => (false,empty (j-1))

/-- Lane 3 lies in the left half of the forest. The transfer appends
to lane 5, so the last sibling for the change spend is the old left half. -/
def leftHalf := pairLeafFold24 modelPoseidon24Ops false (dig inputCM) 23 (fun i => firstPath i.castSucc)

def secondPath (i : Fin 24) : Bool × Digest24 :=
  match i.val with
  | 0 => (true,dig receivedCM)
  | 21 => (true,empty 20)
  | 22 => (false,empty 21)
  | 23 => (true,leftHalf)
  | j => (false,empty (j-1))

def transfer : SpendEntry where
  pub := ⟨.privateTransfer,77,pairLeafFold24 modelPoseidon24Ops false (dig inputCM) 24 firstPath,
    dig nfA,some (dig receivedCM),dig changeCM,0,37,⟨rfl,rfl⟩⟩
  wit := ⟨dig sk,dig dep,1000,600,363,dig recipient,dig delivery,dig pk,dig changeA,
    ⟨dig inputCM,zeroDigest24,false,trivial⟩,firstPath⟩

def withdrawal : SpendEntry where
  pub := ⟨.withdrawal,77,pairLeafFold24 modelPoseidon24Ops true (dig changeCM) 24 secondPath,
    dig nfB,none,dig finalCM,300,37,⟨rfl,by decide⟩⟩
  wit := ⟨dig sk,dig changeA,363,300,26,zeroDigest24,zeroDigest24,dig pk,dig changeB,
    ⟨dig receivedCM,dig changeCM,true,trivial⟩,secondPath⟩

theorem lanes : deposit.lane = 3 ∧ (transfer.pub.nullifier 0).val % 8 = 5 := by decide

theorem inputA : inputCommitment24 modelPoseidon24Ops transfer.pub transfer.wit = dig inputCM := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((1000 : ℕ) : M) 77 (dig dep) = _
  rw [pkEq]
  exact inputCMEq

theorem inputB : inputCommitment24 modelPoseidon24Ops withdrawal.pub withdrawal.wit = dig changeCM := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((363 : ℕ) : M) 77 (dig changeA) = _
  rw [pkEq]
  exact changeCMEq

theorem funded : inputCommitment24 modelPoseidon24Ops transfer.pub transfer.wit =
      deposit.commitment modelPoseidon24Ops ∧
    inputCommitment24 modelPoseidon24Ops withdrawal.pub withdrawal.wit =
      transfer.pub.changeCommitment ∧ withdrawal.wit.inputValue = transfer.wit.changeValue ∧
    withdrawal.wit.salt = transfer.wit.changeSalt ∧ withdrawal.wit.sk = transfer.wit.sk :=
  ⟨inputA.trans inputCMEq.symm,inputB,rfl,rfl,rfl⟩

theorem validA : ProfileSpendRelation (profile d1) transfer.pub transfer.wit := by
  refine ⟨⟨nfAEq.symm,rfl,changeCMEq.symm,?_,inputA.symm,rfl,
    fun h => absurd h (by decide),?_⟩,changeAEq.symm,fun _ => deliveryEq.symm⟩
  · exact congrArg some receivedCMEq.symm
  · rw [inputA]
    rfl

theorem validB : ProfileSpendRelation (profile d1) withdrawal.pub withdrawal.wit := by
  refine ⟨⟨nfBEq.symm,rfl,finalCMEq.symm,rfl,inputB.symm,rfl,fun _ => rfl,?_⟩,
    changeBEq.symm,fun h => absurd h (by decide)⟩
  · rw [inputB]
    rfl

def history : CampaignLedger := ⟨[deposit],[transfer,withdrawal]⟩

theorem valid : LedgerValid (profile d1) history where
  depositsValid i hi := by
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact ⟨(by decide : 0 < deposit.value.val),deposit.validPos,depEq.symm⟩
  depositsDistinctPos i j hi hj ne := by
    change i < 1 at hi
    change j < 1 at hj
    omega
  spendsValid i hi := by
    change i < 2 at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact validA
    · exact validB
  spendsDistinctNullifiers i j hi hj ne := by
    change i < 2 at hi
    change j < 2 at hj
    have diff : dig nfA ≠ dig nfB := fun eq => absurd (congrFun eq 0) (by decide)
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact diff
    · exact Ne.symm diff

#print axioms lanes
#print axioms funded
#print axioms valid
end V2Model.D1Inst.Chain
