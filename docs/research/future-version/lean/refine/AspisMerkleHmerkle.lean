import AspisMerklePreparedQueries

/-! Exact guarded Merkle join, conditional only on the named DIG query
identification and the existing external contracts. No causal-state alignment
is proved or assumed implicitly here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortBatchDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- P0-DIG's open implementation obligation: on every exact Context instance,
the ordered queries returned by the reached Prepared.new decode to the causal
transcript reader q. This is a Prop-valued definition, not an axiom or an
external-library contract. Query legality alone does not imply it. -/
def DigFact_queryIdentity : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs),
    Join.Context D X pub proof H mpub parsed p g q i →
    LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some q

/-- Exactly the hmerkle guard required by acceptance_join and Stage2Transport.
Both retained-root identifications and all three trees are discharged by the
Round-6 endpoint; only DIG's explicit query identification remains conditional. -/
theorem hmerkle
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (hqueries : DigFact_queryIdentity) :
    ∀ (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
      (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
      (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
      (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs),
      Join.Context D X pub proof H mpub parsed p g q i →
      Join.MerkleEndpoint pub proof H p parsed q := by
  intro D X pub proof H mpub parsed p g q i h
  obtain ⟨qNative,hdecode,_,hend⟩ :=
    context_native_merkle ContractNe ContractMap ContractAny D X pub proof H mpub parsed p g q i h
  have he : qNative = q := Option.some.inj
    (hdecode.symm.trans (hqueries D X pub proof H mpub parsed p g q i h))
  subst qNative
  exact hend

#print axioms hmerkle
end AspisRefine.Merkle
end
