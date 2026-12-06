import AspisMerkleAllTrees
import AspisJoinInterface
import R1PrefixedStateCodec

/-! Parser consequences and folded-root extraction for the exact join context.
The prepared roots/query identifications are separate caller obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortBatchDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- The model parser in Context supplies the wire relation and complete length;
no emitted-parser equivalence or external contract is needed for this projection. -/
theorem context_wire_length
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i) :
    parsed.wire = proof.val.map byteOf ∧ proof.val.length = 55815 := by
  have hp := h.2.1
  have hw := (Parser.parseSummed_some_iff _ _).mp hp
  have length := AspisOneTx.parsedSummed_length _ _ hp
  rw [hw.2.2.2] at length
  exact ⟨hw.2.2.2, by simpa only [codecModelBytes,List.length_map] using length⟩

/-- Context reaches an actual Prefix and semantic verifier result. The model
parse discharges caller admission; the returned Parsed is identified by parser
uniqueness. No semantic endpoint is assumed. -/
theorem context_prepared_source
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i) :
    ∃ source : verifier.View × r1_wire.Prefix, ∃ sem : r1_semantic.Verified Unit,
      Parser.packedBufferedParsePath proof source ∧
      Parser.abstractPackedParsed proof source = parsed ∧
      r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem) ∧
      verifier.Prepared.new (dig H) sem source.1 ()
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g) := by
  have hp : AspisOneTx.parseSummed (Parser.modelBytes proof) = some parsed := h.2.1
  have checks := (Parser.parseSummed_source_checks_iff ContractNe
    Parser.codecFact_M31_accepts Parser.codecFact_QM31_accepts_prefix
    Parser.codecFact_WideExact_accepts_exact proof parsed).mp hp
  have admit : Parser.PackedCallerAdmitted proof := ⟨checks.1,checks.2.1⟩
  obtain ⟨scratch,parsed',source,ha,hparse,hpath,habs,hcont⟩ :=
    (Parser.prepare_packed_ok_iff ContractNe (dig H) pub proof () .NONE _ g p admit).mp h.2.2.1
  have equal : parsed' = parsed := Option.some.inj (hparse.symm.trans hp)
  have abstracted := habs.trans equal
  have buffered := Parser.allocated_cut_buffered proof scratch source hpath
  have nativePrefix := (Parser.packed_buffered_path_iff ContractNe proof source).mp buffered
  obtain ⟨sem,hs,hn⟩ := Parser.prepare_prefix_success (dig H) pub () .NONE _ g source p hcont
  refine ⟨source,sem,buffered,abstracted,?_,hn⟩
  obtain ⟨_,_,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    _,_,_,_,_,_,_,hprefix⟩ := nativePrefix
  exact Parser.prefix_semantic_call (dig H) pub () source sem hprefix hs

/-- The folded commitment read by joinMerkle is precisely model tree 2's root.
This is a byte-carrier equality, independent of hashes or acceptance. -/
theorem folded_root_bytes (proof : Slice U8) (parsed : Parsed)
    (wire : parsed.wire = proof.val.map byteOf) (length : 7783 ≤ proof.val.length) :
    (bytesOf (committedRoot parsed 2)).val = (proof.val.drop 7751).take 32 := by
  have hl : (root2 parsed).length = 32 := by
    simp only [root2,wire,slice,List.length_take,List.length_drop,List.length_map]
    omega
  apply (Parser.map_modelByte_eq _ _).mp
  change Transcript.arrayBytes (bytesOf (committedRoot parsed 2)) = _
  rw [Transcript.bytesOf_bytes]
  simp only [committedRoot,show ¬ (2:Nat) = 0 from by decide,
    show ¬ (2:Nat) = 1 from by decide,if_false,SemanticRecordCodec.decodeState,
    dif_pos hl,Option.getD_some]
  rw [PrefixedStateCodec.bytes_stateOfBytes _ hl]
  simp only [root2,wire,slice,List.map_take,List.map_drop]
  rfl

/-- Exact source continuation after the folded-root read on the parser's domain. -/
theorem joinMerkle_folded_root (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (parsed : Parsed) (p : verifier.Prepared)
    (wire : parsed.wire = proof.val.map byteOf) (length : 7783 ≤ proof.val.length) :
    Parser.joinMerkle (dig H) pub proof () .NONE p =
      (do
        let r ← verifier.candidate.one_tx.merged_merkle (dig H) proof p
          (bytesOf (committedRoot parsed 2)) ()
        match r with
        | .Ok _ => .ok (.Ok ())
        | .Err e => .ok (.Err e)) := by
  have hl : (Parser.byteSlice proof 7751 32).val.length = 32 :=
    Parser.byteSlice_length _ _ _ length
  have hroot := folded_root_bytes proof parsed wire length
  unfold Parser.joinMerkle
  rw [Parser.offset_folded_root,Parser.offset_round1]
  simp only [verifier.candidate.one_tx.Hook.note,bind_ok]
  rw [Parser.range_index proof 7751#usize 7783#usize (by decide) (by simpa using length)]
  simp only [show (7751#usize).val = 7751 from rfl,
    show (7783#usize).val = 7783 from rfl,show 7783-7751=32 from rfl,bind_ok]
  have hr : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8
      (Parser.byteSlice proof 7751 32) = .ok (.Ok (bytesOf (committedRoot parsed 2))) := by
    simp only [core.array.TryFromArrayCopySlice.try_from,hl,show (32#usize).val = 32 from rfl,↓reduceDIte]
    congr 2
    apply Aeneas.Std.Array.ext
    simpa [Parser.byteSlice] using hroot.symm
  rw [hr]
  simp only [bind_ok,core.result.Result.unwrap]
  apply congrArg (Aeneas.Std.bind _)
  funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]

/-- A reduction lemma, NOT the requested guarded endpoint instantiation:
the three explicit prepared-carrier equalities remain to be discharged from
Context. It records exactly what the Merkle continuation itself consumes. -/
theorem context_endpoint_of_prepared_carriers
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i)
    (hq : p.queries = queriesOf q)
    (hr0 : Array.index_usize p.roots 0#usize = .ok (bytesOf (committedRoot parsed 0)))
    (hr1 : Array.index_usize p.roots 1#usize = .ok (bytesOf (committedRoot parsed 1))) :
    Join.MerkleEndpoint pub proof H p parsed q := by
  obtain ⟨wire,length⟩ := context_wire_length D X pub proof H mpub parsed p g q i h
  intro accepted
  rw [joinMerkle_folded_root pub proof H parsed p wire (by omega),Parser.bind_eq_ok_iff] at accepted
  obtain ⟨r,hr,accepted⟩ := accepted
  cases r with
  | Err e => simp at accepted
  | Ok u =>
    cases u
    exact (merged_merkle_verifyMergedAll ContractAny H proof parsed p q wire hq hr0 hr1).mp hr

#print axioms context_endpoint_of_prepared_carriers
#print axioms context_prepared_source
#print axioms context_wire_length
#print axioms folded_root_bytes
#print axioms joinMerkle_folded_root
end AspisRefine.Merkle
end
