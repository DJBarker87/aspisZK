import AspisMerkleModelRoots
import AspisDigPreparedReaders

/-! Native prepared queries and their Merkle endpoint. The causal transcript
query identification is deliberately not inferred from query legality. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortBatchDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- The strict decoder preserves every native query coordinate in order. -/
theorem queriesOf_decode (qs : Array U32 22#usize) (q : Fin 22 → Fin 262144)
    (h : LiteralQueryRead.decode (qs.val.map UScalar.val) = some q) :
    qs = queriesOf q := by
  have he := (LiteralQueryRead.decode_success _ _ h).1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp only [qs.property,queriesOf,Array.from_val,List.length_ofFn]
    rfl
  · intro j hj hk
    apply UScalar.val_eq_imp
    have hem := congrArg (fun xs : List Nat => xs[j]?) he
    simp only [List.getElem?_ofFn,List.getElem?_map] at hem
    have hj' : j < 22 := by simpa only [qs.property,show (22#usize).val = 22 from rfl] using hj
    simp only [queriesOf,Array.from_val,List.getElem_ofFn,U32.ofNatCore_val_eq]
    simpa only [dif_pos hj',List.getElem?_eq_getElem hj,Option.map_some,Option.some.injEq] using hem.symm

/-- Context supplies legal native queries; qNative is not silently identified
with q, which Context reads from the causal model transcript. -/
theorem context_native_queries
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i) :
    ∃ qNative : Fin 22 → Fin 262144,
      LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some qNative ∧
      p.queries = queriesOf qNative := by
  obtain ⟨source,sem,_,_,_,hn⟩ := context_prepared_source ContractNe D X pub proof H mpub parsed p g q i h
  obtain ⟨_,qNative,hq⟩ := Messages.prepared_new_native_readers ContractMap H sem source.1 _ g p hn
  exact ⟨qNative,hq,queriesOf_decode _ _ hq⟩

/-- The full Merkle continuation agrees with the unchanged three-tree model
at the queries actually produced by Prepared.new. The remaining caller join
is equality of these queries with Context's causal-transcript reader. -/
theorem context_native_merkle
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i) :
    ∃ qNative : Fin 22 → Fin 262144,
      LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some qNative ∧
      p.queries = queriesOf qNative ∧ Join.MerkleEndpoint pub proof H p parsed qNative := by
  obtain ⟨qNative,hdecode,hq⟩ := context_native_queries ContractNe ContractMap D X pub proof H mpub parsed p g q i h
  obtain ⟨hr0,hr1⟩ := context_model_roots ContractNe D X pub proof H mpub parsed p g q i h
  obtain ⟨wire,length⟩ := context_wire_length D X pub proof H mpub parsed p g q i h
  refine ⟨qNative,hdecode,hq,?_⟩
  intro accepted
  rw [joinMerkle_folded_root pub proof H parsed p wire (by omega),Parser.bind_eq_ok_iff] at accepted
  obtain ⟨r,hr,accepted⟩ := accepted
  cases r with
  | Err e => simp at accepted
  | Ok u =>
    cases u
    exact (merged_merkle_verifyMergedAll ContractAny H proof parsed p qNative wire hq hr0 hr1).mp hr

#print axioms queriesOf_decode
#print axioms context_native_queries
#print axioms context_native_merkle
end AspisRefine.Merkle
end
