import BindRecordedGates

set_option autoImplicit false
namespace AspisR1.BindRecordedTeeth
open SemanticPublicWire
theorem readDigest_append (d : SemanticPublicWire.Digest)
    (tail : List SemanticPublicWire.Byte) :
    AspisR1.PublicByteCursor.read 32 PublicFieldBlockCodec.decodeDigest
      (PublicFieldBlockCodec.encodeDigest d ++ tail) = some (d, tail) :=
  AspisR1.PublicByteCursor.read_encoded 32 PublicFieldBlockCodec.decodeDigest
    PublicFieldBlockCodec.encodeDigest d tail
    PublicFieldBlockCodec.encodeDigest_length
    PublicFieldBlockCodec.decodeDigest_encodeDigest

theorem readField_append (x : SemanticPublicWire.M31)
    (tail : List SemanticPublicWire.Byte) :
    AspisR1.PublicByteCursor.read 4 ExactLeafFieldCodec.decodeM31
      (ExactLeafFieldCodec.encodeM31 x ++ tail) = some (x, tail) :=
  AspisR1.PublicByteCursor.read_encoded 4 ExactLeafFieldCodec.decodeM31
    ExactLeafFieldCodec.encodeM31 x tail ExactLeafFieldCodec.encodeM31_length
    ExactLeafFieldCodec.decodeM31_encodeM31

theorem readIndex_append (i : PublicIndexCodec.Index)
    (tail : List SemanticPublicWire.Byte) :
    AspisR1.PublicByteCursor.read 8 PublicIndexListCodec.decode
      (PublicIndexListCodec.encode i ++ tail) = some (i, tail) :=
  AspisR1.PublicByteCursor.read_encoded 8 PublicIndexListCodec.decode
    PublicIndexListCodec.encode i tail PublicIndexListCodec.encode_length8
    PublicIndexListCodec.decode_encode

theorem readFrontier_append (f : SemanticPublicWire.Frontier)
    (tail : List SemanticPublicWire.Byte) :
    AspisR1.PublicByteCursor.read 640 PublicFieldBlockCodec.decodeFrontier
      (PublicFieldBlockCodec.encodeFrontier f ++ tail) = some (f, tail) :=
  AspisR1.PublicByteCursor.read_encoded 640 PublicFieldBlockCodec.decodeFrontier
    PublicFieldBlockCodec.encodeFrontier f tail
    PublicFieldBlockCodec.encodeFrontier_length
    PublicFieldBlockCodec.decodeFrontier_encodeFrontier

theorem readBytes32_append (b : SemanticPublicWire.Bytes32)
    (tail : List SemanticPublicWire.Byte) :
    AspisR1.PublicByteCursor.read 32 SemanticPublicWire.decodeBytes32
      (SemanticPublicWire.encodeBytes32 b ++ tail) = some (b, tail) :=
  AspisR1.PublicByteCursor.read_encoded 32 SemanticPublicWire.decodeBytes32
    SemanticPublicWire.encodeBytes32 b tail
    SemanticPublicWire.encodeBytes32_length
    SemanticPublicWire.decodeBytes32_encodeBytes32


def beforeDestination (c : Common) : List Byte :=
  PublicIndexListCodec.encode c.nextPairIndex ++
    PublicFieldBlockCodec.encodeFrontier c.snapshotFrontier ++
    PublicFieldBlockCodec.encodeDigest c.nextRoot ++
    PublicFieldBlockCodec.encodeFrontier c.nextFrontier ++
    encodeBytes32 c.pool ++ encodeBytes32 c.deploymentDomain

def beforeDestinationWire (w : Wire) : List Byte :=
  match w with
  | .transfer c r => [0] ++ header c ++ [1] ++ PublicFieldBlockCodec.encodeDigest r ++
      PublicFieldBlockCodec.encodeDigest c.change ++ [0] ++ beforeDestination c
  | .withdrawal c a => [1] ++ header c ++ [0] ++ PublicFieldBlockCodec.encodeDigest c.change ++
      [1] ++ ExactLeafFieldCodec.encodeM31 a ++ beforeDestination c

theorem decodeAfter_bad_tag (c : Common) (rest : List Byte) :
    decodeAfter c.anchor c.nullifier c.assetId c.change
      (beforeDestination c ++ 2 :: rest) = none := by
  have hbad := PIN2PublicWireTeeth.bad_destination_tag 2 rest (by decide) (by decide)
  simp [decodeAfter, beforeDestination, readIndex, readFrontier, readDigest, readBytes32,
    List.append_assoc, readIndex_append, readFrontier_append, readDigest_append,
    readBytes32_append, hbad]

theorem bad_tag_full (w : Wire) (rest : List Byte) :
    parsePublic (beforeDestinationWire w ++ 2 :: rest) = none := by
  cases w with
  | transfer c r =>
      simp [beforeDestinationWire, parsePublic, decode, decodeTransfer, header,
        readDigest, readField, expect, List.append_assoc, readDigest_append,
        readField_append, decodeAfter_bad_tag]
  | withdrawal c a =>
      simp [beforeDestinationWire, parsePublic, decode, decodeWithdrawal, header,
        readDigest, readField, expect, List.append_assoc, readDigest_append,
        readField_append, decodeAfter_bad_tag]

theorem trailing_wire (w : Wire) : parsePublic (encode w ++ [0]) = none := by
  let wp : PublicByteCodec.WirePublic := ⟨toPublic w, PublicCodecAgreement.toPublic_wireOK w⟩
  have he := PublicCodecAgreement.encode_toPublic_eq_wire_encode w
  rw [PublicByteCodec.encode, dif_pos (PublicCodecAgreement.toPublic_wireOK w)] at he
  have he' : PublicByteCodec.publicCodec.emit wp = encode w := Option.some.inj he
  rw [← he']
  exact PIN2PublicWireTeeth.trailing_rejected wp [0] (by simp)

namespace transfer
open BindRecordedGates.transfer
theorem appended_rejected : parsePublic (recordedPublicBytes ++ [0]) = none := by
  rw [← encoded_recorded]
  exact trailing_wire expectedWire

theorem prefix_recorded : beforeDestinationWire expectedWire = recordedPrefix := by
  simp only [beforeDestinationWire, expectedWire, header, beforeDestination, common,
    encodeBytes32, anchor_bytes, nullifier_bytes, asset_bytes, change_bytes,
    snapshot_frontier_bytes, next_root_bytes, next_frontier_bytes, index_bytes, recipient_bytes]
  simp only [recordedPrefix, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

def badTagBytes : List Byte := recordedPrefix ++ 2 :: ([] : List Byte)
theorem bad_tag_rejected : parsePublic badTagBytes = none := by
  rw [badTagBytes, ← prefix_recorded]
  exact bad_tag_full expectedWire _
def destinationAddedBytes : List Byte := recordedPrefix ++ 1 :: BindRecordedGates.withdrawal.destination.val

theorem destination_added_rejected : parsePublic destinationAddedBytes = none := by
  have he : encode (.transfer { common with destination := some BindRecordedGates.withdrawal.destination }
      recipient) = destinationAddedBytes := by
    simp only [encode, header, afterBytes, bindingBytes, common, encodeBytes32,
      encodeDestination, anchor_bytes, nullifier_bytes, asset_bytes, recipient_bytes,
      change_bytes, snapshot_frontier_bytes, next_root_bytes, next_frontier_bytes, index_bytes]
    simp only [destinationAddedBytes, recordedPrefix, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append]
  rw [← he]
  exact PIN2PublicWireTeeth.transfer_with_destination_rejected _ _ _ rfl
#print axioms appended_rejected
#print axioms bad_tag_rejected
#print axioms destination_added_rejected
end transfer

namespace withdrawal
open BindRecordedGates.withdrawal
theorem appended_rejected : parsePublic (recordedPublicBytes ++ [0]) = none := by
  rw [← encoded_recorded]
  exact trailing_wire expectedWire

theorem prefix_recorded : beforeDestinationWire expectedWire = recordedPrefix := by
  simp only [beforeDestinationWire, expectedWire, header, beforeDestination, common,
    encodeBytes32, anchor_bytes, nullifier_bytes, asset_bytes, change_bytes,
    snapshot_frontier_bytes, next_root_bytes, next_frontier_bytes, index_bytes, amount_bytes]
  simp only [recordedPrefix, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

def badTagBytes : List Byte := recordedPrefix ++ 2 :: destination.val
theorem bad_tag_rejected : parsePublic badTagBytes = none := by
  rw [badTagBytes, ← prefix_recorded]
  exact bad_tag_full expectedWire _
def destinationRemovedBytes : List Byte := recordedPrefix ++ [0]

theorem destination_removed_rejected : parsePublic destinationRemovedBytes = none := by
  have he : encode (.withdrawal { common with destination := none } amount) =
      destinationRemovedBytes := by
    simp only [encode, header, afterBytes, bindingBytes, common, encodeBytes32,
      encodeDestination, anchor_bytes, nullifier_bytes, asset_bytes, amount_bytes,
      change_bytes, snapshot_frontier_bytes, next_root_bytes, next_frontier_bytes, index_bytes]
    simp only [destinationRemovedBytes, recordedPrefix, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append]
  rw [← he]
  exact PIN2PublicWireTeeth.withdrawal_without_destination_rejected _ _ rfl
#print axioms appended_rejected
#print axioms bad_tag_rejected
#print axioms destination_removed_rejected
end withdrawal
end AspisR1.BindRecordedTeeth
