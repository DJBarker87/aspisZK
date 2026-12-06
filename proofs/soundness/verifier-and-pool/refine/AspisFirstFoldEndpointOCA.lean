import AspisFirstInitialContext
import AspisFirstSelectedContext
import AspisFirstGammaContext
import AspisFirstBatch
import AspisJoinInterfaceOC

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4

/-- Exact authenticated off-collision first-fold family. Its only parameters
beyond the existing Context/FoldContext caller guards are library contracts.
W and V representations, scans, native sampler values, and powers are derived. -/
theorem hfirst_oca_proved
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) :
    ∀ pub proof H mpub parsed p g q i,
      Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
      FirstFoldEndpointOCA H parsed openings p g geometry i.data q
        (SelectedChallengeMap.rhoOf i.rho) := by
  intro pub proof H mpub parsed p g q i ctx geometry openings fc authenticated clean sums hsums hcompare
  have cr := context_rho_canonical D X pub proof H mpub parsed p g q i ctx
  have er := (Messages.context_saved_state_rho ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx).2
  have query := decoded_query_values p.queries q
    (Messages.DigFact_queryIdentity ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx)
  have hq : ∀ j : Fin 22, (p.queries.val[j.val]'(by simp)).val = (q j).val := by
    intro j
    simpa only [List.getD,List.getElem?_eq_getElem (by simp : j.val < p.queries.val.length),Option.getD_some] using query j
  have hlen : 18304 ≤ openings.val.length := by
    rw [FinalRows.fold_context_openings proof p geometry openings fc]
    have hl := AspisOneTx.parsedSummed_length _ _ ctx.2.1
    rw [(AspisOneTx.parseSummed_header _ _ ctx.2.1).2] at hl
    have hp : proof.val.length = 55815 := by simpa [codecModelBytes] using hl
    rw [Parser.byteSlice_length _ _ _ (by omega)]
  have can := weights_context_native_inputs D X pub proof H mpub parsed p g q i ctx
  obtain ⟨_,view,hview⟩ := weights_context_readers D X pub proof H mpub parsed p g q i ctx
  obtain ⟨_,_,_,_,ea,_,_⟩ := Messages.DigFact_preparedAlignment ContractNe ContractUnwrap
    D X pub proof H mpub parsed p g q i ctx view hview
  obtain ⟨cg,eg,hpowers⟩ := first_context_gamma ContractNe D X pub proof H mpub parsed p g q i ctx
  have scans (j : Fin 22) := first_native_initial_cells openings hlen j
    (first_context_prefix_canonical D X pub proof H mpub parsed p g q i ctx geometry openings fc hlen j)
  have hw := first_initial_context D X pub proof H mpub parsed p g q i ctx geometry openings fc hlen authenticated clean
  obtain ⟨sr,hv⟩ := first_selected_context D X pub proof H mpub parsed p g q i ctx geometry openings fc authenticated clean hq
  have result := first_batch_refines ContractReserve openings hlen p.queries p.rho cr p.alpha
    (by simpa only [Relation.arrayAt] using can.2.2 ⟨0,by scalar_tac⟩)
    g p.gamma cg hpowers geometry (by simpa only [compact.QUERIES] using fc.1)
    (fun j => (scans j).1) (fun w j => (scans j).2.1 w) sr sums hsums hcompare q i.data hq
    (by simpa only [Relation.arrayAt] using ea) eg hw hv
  simpa only [er,LiteralOpeningView.eK] using result

#print axioms hfirst_oca_proved
end AspisRefine.Join
end
