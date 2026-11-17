import AspisSemanticEquationEndpoint
import AspisDigFactReaders
import AspisDigRelationInputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Complete semantic endpoint outputs on the actual Context's prepared
object. This does not strengthen the source guard of the separate hsem family
in acceptance_join: Context's prepare_packed success is used here. -/
theorem context_semantic_endpoint
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (SemBFact_public_digest_packed : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      (∀ x ∈ sp.anchor.val, CanonM31 x) →
      (∀ x ∈ sp.nullifier.val, CanonM31 x) →
      (∀ a ∈ sp.recipient, ∀ x ∈ a.val, CanonM31 x) →
      (∀ x ∈ sp.change.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.live_snapshot.frontier j).val, CanonM31 x) →
      (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.candidate_afterstate.next_frontier j).val, CanonM31 x) →
      ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed sp o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup sp o s j)
    (SemBFact_evaluate_with_selectors : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      ∀ (lambda chi : aspis_core.field.QM31), CanonQM31 lambda → CanonQM31 chi →
      ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    let tr := transcript D X mpub (codecModelBytes proof) parsed H 40
    OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧
      LiteralMatchingData.read ((typedRows parsed q tr).take 33)=some i.data ∧
      R3SemanticRemainingJoins.EquationEndpoint i.decoded ((typedRows parsed q tr).take 33) i.data ∧
      LiteralQueryRead.decode i.queryBytes=some q ∧
      Join.RelationInputs proof p i.data ∧ CanonQM31 p.rho ∧
      absQM31 p.rho=SelectedChallengeMap.rhoOf i.rho := by
  dsimp only
  obtain ⟨source,sem,hsource,ha,hverify,hn⟩ := context_prepared_source ContractNe D X pub proof H mpub parsed p g q i ctx
  have hd := context_decoded_public D X pub proof H mpub parsed p g q i ctx
  obtain ⟨guard,q',i',hqr,hir,read,dec,_,_,_⟩ := DigFact_readers ContractNe ContractMap D X H pub mpub
    proof parsed source sem _ g p ctx.1 ⟨i.decoded,hd⟩ hsource ha hverify hn
  have eq : q'=q := Option.some.inj (hqr.symm.trans ctx.2.2.2.1)
  subst q'
  have ei : i'=i := Option.some.inj (hir.symm.trans ctx.2.2.2.2)
  subst i'
  have rel := DigFact_relationInputs ContractNe ContractMap ContractUnwrap D X pub proof H mpub parsed p g q i ctx
  exact ⟨guard,read,context_equation_endpoint ContractNe ContractMap ContractClone ContractUnwrap
    D X pub proof H SemBFact_public_digest_packed SemBFact_evaluate_with_selectors mpub parsed p g q i ctx,dec,rel⟩

#print axioms context_semantic_endpoint
end AspisRefine.Messages
end
