import AspisHonestAppend
import R1SpendRelation
import R1SemanticPublicWire

/-! A positive-value withdrawal spend, constructed from data only. Hashes,
membership and append recurrences remain symbolic; no digest is evaluated.
This is the existing model relation, not a source or chronological-tree theorem. -/
set_option autoImplicit false
namespace AspisRefine.HonestSpend
open R0P AspisR1 AspisPool.V7PairLeafOccupancy
abbrev M31 := AspisV8R15.ExactTowerBase.M31Exact

/-- Free data only: no validity, check or acceptance fields. -/
structure Data where
  asset : M31
  sk : R0P.Digest M31
  salt : R0P.Digest M31
  changeOwner : R0P.Digest M31
  changeSalt : R0P.Digest M31
  pool : SemanticPublicWire.Bytes32
  domain : SemanticPublicWire.Bytes32
  destination : SemanticPublicWire.Bytes32

def inputCommitment (d : Data) : R0P.Digest M31 :=
  noteCommitment (ownerKey d.sk) 2 d.asset d.salt

def change (d : Data) : R0P.Digest M31 :=
  noteCommitment d.changeOwner 1 d.asset d.changeSalt

def path : Fin 24 → Bool × R0P.Digest M31 := fun _ => (false, fun _ => 0)

def witness (d : Data) : SpendRelation.Wspend where
  inputValue := ⟨2, by omega⟩
  outputValue := ⟨1, by omega⟩
  changeValue := ⟨1, by omega⟩
  sk := d.sk
  salt := d.salt
  path := path
  pair := singleOutputPair (inputCommitment d)
  recipientOwner := fun _ => 0
  recipientSalt := fun _ => 0
  changeOwner := d.changeOwner
  changeSalt := d.changeSalt

def seed (d : Data) : R0P.Public M31 where
  variant := .withdrawal
  anchor := merkleRoot (inputCommitment d) path
  nullifier := nullifierHash d.sk d.salt
  assetId := d.asset
  recipient := none
  change := change d
  withdrawalAmount := some 1
  nextPairIndex := 0
  snapshotFrontier := fun _ => fun _ => 0
  nextRoot := fun _ => 0
  nextFrontier := fun _ => fun _ => 0
  pool := d.pool.val
  deploymentDomain := d.domain.val
  destination := some d.destination.val
  fee_amount := 0
  fee_payout_token_account := fun _ => 0
  delivery_digest := fun _ => 0
  anchor_sequence := 0

def outputPair (d : Data) : R0P.Digest M31 := nodeCompress (change d) (fun _ => 0)

def statement (d : Data) : R0P.Public M31 := HonestAppend.finish (seed d) (outputPair d)

theorem public_canonical (d : Data) : PublicOptionShape.canonical (statement d) := by
  simp [PublicOptionShape.canonical, statement, HonestAppend.finish, seed,
    PublicOptionShape.bindingLengths, PublicOptionShape.feeCanonical, d.pool.property, d.domain.property,
    d.destination.property]

theorem input_relation (d : Data) :
    InputWitnessCore.Relation (statement d) ((witness d).inputValue.val : M31)
      (witness d).sk (witness d).salt (witness d).path (witness d).pair := by
  constructor
  · exact singleOutputPair_valid (inputCommitment d)
  · exact first_slot_is_spendable _
  · rfl
  · rfl
  · rfl
  · rfl

theorem public_append (d : Data) : SpendRelation.AppendBinding (statement d) :=
  HonestAppend.finish_binding (seed d) (outputPair d) rfl

/-- The unchanged spend predicate, proved from constructed witness/statement data. -/
theorem honest_public_spend (d : Data) : SpendRelation.Rspend (statement d) (witness d) := by
  refine ⟨public_canonical d, input_relation d, ?_, ?_, ?_, public_append d⟩
  · rfl
  · rfl
  · rfl

/-- The output is a single occupied slot with a canonical empty second slot. -/
theorem output_pair_valid (d : Data) : (singleOutputPair (change d)).Valid :=
  singleOutputPair_valid _

def zeroBytes : SemanticPublicWire.Bytes32 := ⟨List.replicate 32 0, List.length_replicate⟩

def explicitData : Data where
  asset := 0
  sk := fun _ => 0
  salt := fun _ => 0
  changeOwner := fun _ => 0
  changeSalt := fun _ => 0
  pool := zeroBytes
  domain := zeroBytes
  destination := zeroBytes

/-- A fully explicit inhabitant; no validity or hash assumption. -/
theorem explicit_spend : SpendRelation.Rspend (statement explicitData) (witness explicitData) :=
  honest_public_spend explicitData

#print axioms public_canonical
#print axioms input_relation
#print axioms public_append
#print axioms honest_public_spend
#print axioms output_pair_valid
#print axioms explicit_spend
end AspisRefine.HonestSpend
