import AspisWeightsEndpoint
import AspisWeightsContextNative
import AspisWeightsEqualityTableInputs

set_option autoImplicit false
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisRefine.Relation
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open RecordedBinaryExperimentBin (SourceInputs)
noncomputable section

/-- Pending P0-DIG causal-state alignment of the actual Prepared.new output
with the same msgsOf transcript read by Context. These are exactly the seven
Round-5 obligations, not a WeightsEndpoint or weight-evaluation conclusion.
Authorized as one named hypothesis by the Round-6 lead ruling. -/
def DigFact_preparedAlignment : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : G)
    (q : Fin 22 → Fin 262144) (i : SourceInputs),
    Context D X pub proof H mpub parsed p g q i →
    ∀ (v : LiteralOpeningView.View),
    LiteralOpeningView.read (typedRows parsed q
      (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))) =
        some v →
    (∀ j, CanonQM31 (arrayAt p.semantic_alpha j)) ∧
    (∀ k, CanonQM31 (arrayAt p.z k).x ∧ CanonQM31 (arrayAt p.z k).y) ∧
    (∀ j, algebraMap QM31Exact WideExact (absQM31 (arrayAt p.semantic_alpha j)) =
      SelectedOpeningFunctionals.alpha (v.semantic.map Prod.snd) j) ∧
    (∀ k, algebraMap QM31Exact WideExact (absQM31 (arrayAt p.z k).x) = (v.circlePoints k).val.1 ∧
      algebraMap QM31Exact WideExact (absQM31 (arrayAt p.z k).y) = (v.circlePoints k).val.2) ∧
    absE (arrayAt p.alpha ⟨0,by scalar_tac⟩) = i.data.alpha0 ∧
    absE (arrayAt p.alpha ⟨1,by scalar_tac⟩) = i.data.alpha1 ∧
    absE p.kappa = i.data.kappa

/-- Exact guarded hweights family. Alignment and equality-table refinement
remain explicit implementation obligations owned by DIG and GEOM respectively.
All other endpoint premises are supplied by the proved WTS results. -/
theorem hweights
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (alignment : DigFact_preparedAlignment) (geom : GeomFact_equalityTables) :
    ∀ pub proof H mpub parsed p g q i,
      Context D X pub proof H mpub parsed p g q i → WeightsEndpoint p i.data := by
  intro pub proof H mpub parsed p g q i ctx
  obtain ⟨hread,v,hview⟩ := weights_context_readers D X pub proof H mpub parsed p g q i ctx
  obtain ⟨hvariant,hkappa,halpha⟩ := weights_context_native_inputs D X pub proof H mpub parsed p g q i ctx
  obtain ⟨hsemantic,hzcanon,esemantic,ez,ea0,ea1,ekappa⟩ :=
    alignment D X pub proof H mpub parsed p g q i ctx v hview
  exact weights_endpoint_refines p i.data _ v hread hview hvariant hsemantic hzcanon
    halpha hkappa esemantic ez ea0 ea1 ekappa (weights_equality_table_inputs geom)

#print axioms hweights
end
end AspisRefine.Join
