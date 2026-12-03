import AspisStage2TransportOCALib
import AspisMerkleAllTrees
import AspisFinalRounds

/-! Exact source targets and audits, not proofs of the targets. The six
contracts do not guarantee allocation success. EntryImage is the oracle-
independent prefix/carrier relation, not verifier acceptance. No residual is
used as a premise of a source theorem in this job. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConv
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortStoredExperimentC4

/-- Stop before the verifier and emit only the source inputs. This is an
H-independent mathematical preflight, not a proved executable syntax filter. -/
def EntryImage (c : EntryContext) (input : Input) : Prop :=
  ∃ (s : Statement) (pub : Join.Public) (proof : Slice U8),
    entry (fun s pub proof => Result.ok (core.result.Result.Ok (s,pub,proof)))
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok (s,pub,proof)) ∧
    InputImage pub proof input

/-- The unrestricted requested implication, recorded to expose the missing
same-input relation. It cannot hold over arbitrary unrelated c and input. -/
def naive_entry_converse (D : LiteralByteProtocol.Decoder) : Prop :=
  ∀ c H input, Transport.ModelAccepts D H input →
    ∃ out, observed (dig H) c = .ok (.Ok out)

/-- Precise matched-entry candidate under exactly the existing six contracts.
Not proved; allocation failure is not ruled out by those contracts. -/
def matched_entry_converse : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor),
    AspisContracts.CoreArraySliceOps.sliceArrayNe →
    AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
    AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
    AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
    AspisContracts.TrustedStd.rangeClone →
    ∀ c H input, EntryImage c input → ¬ Bad D X c H input →
      Transport.ModelAccepts D H input → RustAccepts c H input

/-- S rejects without accessing H. Bad' must subsequently receive an actual
mass bound; calling an allocation failure Bad' does not make it rare. -/
def entry_converse_off_filter
    (image : EntryContext → Input) (S : EntryContext → Bool)
    (Bad' : EntryContext → (Bytes → State) → Prop) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor),
    AspisContracts.CoreArraySliceOps.sliceArrayNe →
    AspisContracts.CoreArraySliceOps.arrayMap →
    AspisContracts.CoreIteratorAny.chunksExactU8 →
    AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
    AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
    AspisContracts.TrustedStd.rangeClone →
    ∀ c H, S c = false → EntryImage c (image c) →
      ¬ Bad D X c H (image c) → ¬ Bad' c H →
      Transport.ModelAccepts D H (image c) → RustAccepts c H (image c)

/-- A usable filter must reject RAW source success, not merely fail to match
an arbitrarily supplied model image. Outside it, image selection is H-free.
The definition does not construct or certify any such S. -/
def source_filter_domain (image : EntryContext → Input) (S : EntryContext → Bool) : Prop :=
  (∀ c H, S c = true → ¬ ∃ o, observed (dig H) c = .ok (.Ok o)) ∧
  (∀ c, S c = false → EntryImage c (image c))

#check EntryImage
#check naive_entry_converse
#check matched_entry_converse
#check entry_converse_off_filter
#check source_filter_domain
-- Existing results: no new source theorem with inherited opaque axioms.
#check AspisRefine.Parser.packed_buffered_parse_iff
#print axioms AspisRefine.Parser.packed_buffered_parse_iff
#check AspisRefine.Parser.prepare_packed_model_cut
#print axioms AspisRefine.Parser.prepare_packed_model_cut
#check AspisRefine.Merkle.merged_merkle_verifyMergedAll
#print axioms AspisRefine.Merkle.merged_merkle_verifyMergedAll
#check AspisRefine.final_rounds_refines
#print axioms AspisRefine.final_rounds_refines
end AspisBlitzRustConv
