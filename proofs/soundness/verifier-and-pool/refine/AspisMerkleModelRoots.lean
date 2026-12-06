import AspisMerklePreparedRoots
import AspisMerkleEndpointDomain
import AspisParserPackedResults

/-! Identification of the two retained roots with the unchanged model carriers. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortBatchDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

theorem modelByte_eq_byteOf : Parser.modelByte = byteOf := by
  funext b
  apply Fin.ext
  rfl

/-- Decoding the bytes of a native digest and returning to the native carrier
is the identity. This uses only the fixed 32-byte width. -/
theorem decode_native_digest (root : DigestBytes) :
    bytesOf ((SemanticRecordCodec.decodeState (root.val.map byteOf)).getD (fun _ => 0)) = root := by
  have hl : (root.val.map byteOf).length = 32 := by simp [root.property]
  apply Aeneas.Std.Array.ext
  apply (Parser.map_modelByte_eq _ _).mp
  change Transcript.arrayBytes (bytesOf _) = _
  rw [Transcript.bytesOf_bytes]
  simp only [SemanticRecordCodec.decodeState,dite_eq_left hl,Option.getD_some]
  exact PrefixedStateCodec.bytes_stateOfBytes _ hl

/-- The row-2 payload accessor returns exactly the record suffix used by the
model's second committed root, including the native array conversion. -/
theorem payload_second_root (pref : r1_wire.Prefix) (payload : Slice U8) (root : DigestBytes)
    (hp : r1_wire.Prefix.payload pref 2#u8 = .ok (.Ok payload))
    (hr : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 payload = .ok (.Ok root)) :
    (((pref.records.val.map Parser.modelBytes)[2]?.getD []).drop 5) = root.val.map byteOf := by
  have hi : 2 < pref.records.val.length := by rw [pref.records.property]; decide
  have hs : payload.val = (pref.records.val[2]'hi).val.drop 5 := by
    unfold r1_wire.Prefix.payload r1_wire.Prefix.record at hp
    have hc : UScalar.cast .Usize 2#u8 = 2#usize := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_eq]
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    simp only [show (2#u8 >= 27#u8) = False from by decide,↓reduceIte,hc] at hp
    simp [lift,Array.index_usize,pref.records.property,
      core.result.Result.Insts.CoreOpsTry.branch,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      bind_ok] at hp
    split at hp <;> simp_all
    simpa only [Slice.drop,Slice.from_val,show (5#usize).val = 5 from rfl] using congrArg (fun a : Slice U8 => a.val) hp.symm
  have he : root.val = payload.val := by
    unfold core.array.TryFromArrayCopySlice.try_from at hr
    split at hr <;> simp_all
    simpa only [Array.from_val] using congrArg (fun a : DigestBytes => a.val) hr.symm
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,
    Parser.modelBytes]
  rw [he,hs]
  simp only [List.map_drop,modelByte_eq_byteOf]

/-- Both root indices consumed by merged_merkle follow from the actual
Context producer. No root identity is a premise. -/
theorem context_model_roots
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i) :
    Array.index_usize p.roots 0#usize = .ok (bytesOf (committedRoot parsed 0)) ∧
    Array.index_usize p.roots 1#usize = .ok (bytesOf (committedRoot parsed 1)) := by
  obtain ⟨source,sem,hpath,ha,hs,hn⟩ := context_prepared_source ContractNe D X pub proof H mpub parsed p g q i h
  have path := (Parser.packed_buffered_path_iff ContractNe proof source).mp hpath
  have pathCopy := path
  obtain ⟨_,_,encoded,compactY1,semanticOut,y1Out,semantic,y1,_,_,_,_,_,_,_,hpref⟩ := pathCopy
  obtain ⟨payload,root,hpay,hroot,hroots⟩ := semantic_call_roots (dig H) pub source.1.semantic () source.2 sem hpref hs
  have retain := prepared_new_roots (dig H) sem source.1 () _ g p hn
  have zero : bytesOf (committedRoot parsed 0) = source.2.c1_root := by
    have hb := Parser.packed_parse_path_root ContractNe proof source path
    have hw := (context_wire_length D X pub proof H mpub parsed p g q i h).1
    have hb' : root0 parsed = source.2.c1_root.val.map byteOf := by
      simpa only [root0,hw,Parser.modelBytes,codecModelBytes,modelByte_eq_byteOf] using hb.symm
    simp only [committedRoot,hb']
    exact decode_native_digest _
  have one : bytesOf (committedRoot parsed 1) = root := by
    have hb := payload_second_root source.2 payload root hpay hroot
    rw [← ha]
    simp only [committedRoot,show ¬ (1:Nat) = 0 from by decide,ite_false,
      Parser.abstractPackedParsed,hb]
    exact decode_native_digest _
  rw [retain,hroots,zero,one]
  constructor <;> simp [Array.index_usize,Array.make]

#print axioms modelByte_eq_byteOf
#print axioms decode_native_digest
#print axioms payload_second_root
#print axioms context_model_roots
end AspisRefine.Merkle
end
