import AspisGeomDigReaders
import AspisSecondContextCells
import AspisSecondFoldRhs2

/-! Context-guarded second-fold composition with exactly the requested tree-2
literal payload-consistency event. The published off-collision interface also
needs authentication success to derive this event; see the round-6 record. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open RecordedBinaryExperimentBin (SourceInputs)

/-- The hsecond family, using the published DIG readers and named prepared alignment, with
one additional caller event: equal tree-2 parent indices have equal payloads.
No native/model leaf, geometry, alpha or rho identity is a separate premise. -/
theorem hsecond_payload_consistent
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (preparedAligned : DigFact_preparedAlignment) :
    ∀ pub proof H mpub parsed p g q i,
      Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
      (∀ a b : Fin 22, (q a).val / 4 = (q b).val / 4 →
        slice (opening parsed a.val) 672 128 = slice (opening parsed b.val) 672 128) →
      SecondFoldEndpoint openings p.queries p.rho p.alpha g geometry .NONE i.data q
        (SelectedChallengeMap.rhoOf i.rho) := by
  intro pub proof H mpub parsed p g q i ctx geometry openings fc consistent
  have cr := context_rho_canonical D X pub proof H mpub parsed p g q i ctx
  have er := (Messages.context_saved_state_rho ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx).2
  have geo := context_geometry (Messages.DigFact_queryIdentity ContractNe ContractMap) D X pub proof H mpub parsed p g q i ctx geometry openings fc
  have cells := FinalRows.context_second_cells D X pub proof H mpub parsed p g q i ctx
    geometry openings fc consistent
  obtain ⟨_,view,hview⟩ := weights_context_readers D X pub proof H mpub parsed p g q i ctx
  obtain ⟨_,_,_,_,_,ea,_⟩ := preparedAligned D X pub proof H mpub parsed p g q i ctx view hview
  have ca := (weights_context_native_inputs D X pub proof H mpub parsed p g q i ctx).2.2
  have hlen : openings.val.length = 22*832 := by
    rw [FinalRows.fold_context_openings proof p geometry openings fc]
    have hl := AspisOneTx.parsedSummed_length _ _ ctx.2.1
    rw [(AspisOneTx.parseSummed_header _ _ ctx.2.1).2] at hl
    have hp : proof.val.length = 55815 := by simpa [codecModelBytes] using hl
    exact Parser.byteSlice_length _ _ _ (by omega)
  intro sums hsums
  have result := second_fold_rhs2 openings p.queries p.rho cr p.alpha g geometry .NONE q i.data
    hlen geo cells (by simpa [Relation.arrayAt] using ca ⟨1,by scalar_tac⟩)
    (by simpa [Relation.arrayAt] using ea) sums hsums
  simpa only [er] using result

#print axioms hsecond_payload_consistent
end AspisRefine.Join
end
