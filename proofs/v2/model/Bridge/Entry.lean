import model.Bridge.Spend
import model.Bridge.Simulation

noncomputable section
namespace V2Model.Bridge
open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


open V2.Campaign V2.Sound.Geom

/- Only the values on validated traces enter the ledger. The default
preserves the public commitment fields even outside that domain. -/
private def pubOfOffer (a : Offer) : PublicPayment24 where
  kind := if a.pay.transfer then .privateTransfer else .withdrawal
  assetId := a.pay.asset
  anchorRoot := zeroDigest24
  nullifier := a.pay.nullifier
  recipientCommitment := if a.pay.transfer then some a.pay.recipient else none
  changeCommitment := a.pay.change
  withdrawnAmount := if a.pay.transfer then ⟨0, by decide⟩ else ⟨1, by decide⟩
  feeAmount := ⟨0, by decide⟩
  kindShape := by
    cases h : a.pay.transfer with
    | false => simp
    | true => exact ⟨rfl, rfl⟩

private def unused : SpendWitness24 :=
  ⟨zeroDigest24, zeroDigest24, 0, 0, 0, zeroDigest24, zeroDigest24, zeroDigest24,
   zeroDigest24, ⟨zeroDigest24, zeroDigest24, false, fun _ => rfl, by simp⟩,
   fun _ => (false,zeroDigest24)⟩

def extractEntry (a : Offer) (y : Witness M) : SpendEntry :=
  if h : validate a.pay = some a.pay.toStatement ∧ Pin3AirRelation a.pay.toStatement v2Geometry y
  then ⟨publicPaymentOfValidated _ _ h.1, readRows a.pay.toStatement y⟩
  else ⟨pubOfOffer a,unused⟩

theorem entry_nullifier (a : Offer) (y : Witness M) :
    (extractEntry a y).pub.nullifier = a.pay.nullifier := by
  unfold extractEntry; split <;> rfl

theorem entry_change (a : Offer) (y : Witness M) :
    (extractEntry a y).pub.changeCommitment = a.pay.change := by
  unfold extractEntry; split <;> rfl

theorem entry_recipient (a : Offer) (y : Witness M) (ht : a.pay.transfer = true) :
    (extractEntry a y).pub.recipientCommitment = some a.pay.recipient := by
  unfold extractEntry; split <;> exact ite_eq_left ht

theorem entry_valid {a : Offer} {y : Witness M}
    (hv : validate a.pay = some a.pay.toStatement) (ha : Pin3AirRelation a.pay.toStatement v2Geometry y) :
    ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
      (extractEntry a y).pub (extractEntry a y).wit ∧
    (extractEntry a y).wit.sk = rowDigest y 12 0 ∧ (extractEntry a y).wit.salt = noteSalt y 28 ∧
    (extractEntry a y).wit.changeSalt = noteSalt y 492 ∧ (extractEntry a y).wit.recipientSalt = noteSalt y 444 := by
  rw [extractEntry,dite_eq_left (And.intro hv ha)]
  exact readRows_valid _ _ _ _ hv ha

#print axioms entry_valid
end V2Model.Bridge
