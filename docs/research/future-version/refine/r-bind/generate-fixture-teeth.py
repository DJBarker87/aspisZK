import pathlib,re,sys,difflib
p=pathlib.Path('docs/research/future-version/lean/refine/bind');base=(p/'R1SemanticPublicWireRoundTrip.lean').read_text();helpers=base[base.index('private theorem readDigest_append'):base.index('private theorem readDestination_append')].replace('private theorem','theorem')
s='''import BindRecordedGates

set_option autoImplicit false
namespace AspisR1.BindRecordedTeeth
open SemanticPublicWire
'''+helpers+'''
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
'''
for k in ['transfer','withdrawal']:
 s+='\nnamespace '+k+'\nopen BindRecordedGates.'+k+'\n'
 s+='''theorem appended_rejected : parsePublic (recordedPublicBytes ++ [0]) = none := by
  rw [← encoded_recorded]
  exact trailing_wire expectedWire

theorem prefix_recorded : beforeDestinationWire expectedWire = recordedPrefix := by
  simp only [beforeDestinationWire, expectedWire, header, beforeDestination, common,
    encodeBytes32, anchor_bytes, nullifier_bytes, asset_bytes, change_bytes,
    snapshot_frontier_bytes, next_root_bytes, next_frontier_bytes, index_bytes'''+(', recipient_bytes' if k=='transfer' else ', amount_bytes')+''']
  simp only [recordedPrefix, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

def badTagBytes : List Byte := recordedPrefix ++ 2 :: '''+('([] : List Byte)' if k=='transfer' else 'destination.val')+'''
theorem bad_tag_rejected : parsePublic badTagBytes = none := by
  rw [badTagBytes, ← prefix_recorded]
  exact bad_tag_full expectedWire _
'''
 if k=='transfer':
  s+='''def destinationAddedBytes : List Byte := recordedPrefix ++ 1 :: BindRecordedGates.withdrawal.destination.val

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
'''
 else:
  s+='''def destinationRemovedBytes : List Byte := recordedPrefix ++ [0]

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
'''
 for n in ['appended_rejected','bad_tag_rejected','destination_added_rejected' if k=='transfer' else 'destination_removed_rejected']:s+='#print axioms '+n+'\n'
 s+='end '+k+'\n'
s+='end AspisR1.BindRecordedTeeth\n';target=p/'BindRecordedTeeth.lean'
if '--write' in sys.argv: target.write_text(s)
else:
 if s != target.read_text():
  sys.exit(''.join(difflib.unified_diff(target.read_text().splitlines(True),s.splitlines(True))))
 print('Teeth generator --check: exact source identity; symbolic prefix composition retained')
