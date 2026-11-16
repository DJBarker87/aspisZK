import R1PublicSourceRawMap
import PIN2_PublicWireTeeth

/-! A model-domain counterexample to the pre-PIN2 decode-only helper.
The five named full-byte equalities are unaffected by this counterexample. -/
set_option autoImplicit false
namespace AspisR1.BindRawDecodeCounterexample
open SemanticPublicWire

def zeroBytes : Bytes32 := ⟨List.replicate 32 0, by simp⟩
def common : Common :=
  { anchor := fun _ => 0, nullifier := fun _ => 0, assetId := 0,
    change := fun _ => 0, nextPairIndex := 0, snapshotFrontier := fun _ _ => 0,
    nextRoot := fun _ => 0, nextFrontier := fun _ _ => 0,
    pool := zeroBytes, deploymentDomain := zeroBytes, destination := some zeroBytes }
def wire : Wire := .transfer common (fun _ => 0)
def raw : PublicSourceRaw.Public := PublicSourceRaw.rawPublic wire

theorem serialize_success : PublicSourceRaw.serialize raw = some (encode wire) :=
  PublicSourceRawMap.serialize_rawPublic wire

theorem nonzero : PublicSourceRaw.NonzeroWithdrawal raw := True.intro

theorem decode_rejects : PublicByteCodec.decode (encode wire) = none := by
  rw [PublicCodecAgreement.decode_eq_parsePublic]
  exact PIN2PublicWireTeeth.transfer_with_destination_rejected common (fun _ => 0) zeroBytes rfl

/-- No output can satisfy the conclusion promised by the old helper. -/
theorem no_decoded_wire : ¬ ∃ w, PublicSourceRaw.toWire raw = some w ∧
    PublicByteCodec.decode (encode wire) = some (toPublic w) := by
  rintro ⟨w, _, h⟩
  rw [decode_rejects] at h
  cases h

#print axioms serialize_success
#print axioms nonzero
#print axioms decode_rejects
#print axioms no_decoded_wire
end AspisR1.BindRawDecodeCounterexample
