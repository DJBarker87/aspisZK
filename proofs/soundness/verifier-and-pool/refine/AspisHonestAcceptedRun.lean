import AspisHonestWitnessReadRun
import AspisHonestWitnessEquations
import AspisHonestFinalPartAssembly
import AspisHonestVerifyAssembly

/-! Forward acceptance of the fixed causal model witness. No acceptance,
check, semantic endpoint, collision or runtime hypothesis is supplied. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestAcceptedRun
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredDecisionDraftC4 OraclePortSelectedDraft
open HonestAcceptedWitnessData HonestCausalSchedule
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

/-- Slot bytes are constructed by the authenticated tree theorem; they carry
no assumed terminal arithmetic or acceptance. -/
theorem accepted (D : LiteralByteProtocol.Decoder) (d : HonestSpend.Data) :
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      Transport.ModelAccepts D H (HonestAcceptedWitnessData.input d n0 n1 n2) := by
  obtain ⟨n0,n1,n2,hparse,hq,_,hall,i,hi,hd,hfields,_,h33⟩ := HonestWitnessReadRun.constructed D d
  let p := stored d n0 n1 n2
  let P := run D d n0 n1 n2
  let tr := LiteralTranscript.erasePrefix P
  let rs := typedRows p HonestMergedOrder.queries tr
  have hmatch : LiteralMatchingData.read (rs.take 33) = some i.data := by
    rw [show rs.take 33 = typedRows p HonestMergedOrder.queries (AspisOneTx.take33 tr) from
      HonestDecisionAssembly.typed_take p HonestMergedOrder.queries tr 33]
    exact (input_fields p HonestMergedOrder.queries (AspisOneTx.take33 tr) i hi).2
  have he32 := HonestRestoredOpening.erased_entry D (AspisRows40.Protocol.protocol D).extract p.wire
    (HonestPublic.protocolPublic d) (semantic d) (roots d 0)
    (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)
    (HonestFinalPairs.pairs d) p 32 (by omega) (by omega)
  have hrho : i.rho = 0 := HonestDecisionAssembly.fields_rho_zero _ i hfields _ 0 he32
  have hboundary : AspisOneTx.Boundaries i.data := hd.symm ▸ HonestWitnessEquations.boundaries d n0 n1 n2
  have hsemantic : R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data :=
    hd.symm ▸ HonestWitnessEquations.semantic d n0 n1 n2 D i.decoded
  have hfirst : AspisAcceptance.FirstBatch LiteralOpeningView.eK 0 i.data HonestMergedOrder.queries :=
    hd.symm ▸ HonestWitnessEquations.first_batch d n0 n1 n2 0
  have hfinal : AspisAcceptance.FinalCheck LiteralOpeningView.eK (HonestFinalPairs.rounds d)
      (i.data.p1.eval i.data.alpha1)
      (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0 (QueryResidualBridge.values i.data HonestMergedOrder.queries))
      0 0 i.data HonestMergedOrder.queries :=
    hd.symm ▸ HonestWitnessEquations.final_check d n0 n1 n2
  have h33typed := HonestDecisionAssembly.typed_claims_entry p HonestMergedOrder.queries P _ _ _ h33
  have hz : SelectedChallengeMap.rhoOf (0 : AspisWideTower.WideExact) = 0 := rfl
  simp only [hrho,hz] at h33typed
  have hcert (j : Fin 6) : ∃ mb, rs[34+j.val]? =
      some (mb,((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact),0)) ∧
      AspisOneTx.decodePairS mb = some (HonestFinalPairs.pairs d j) :=
    HonestFinalPartAssembly.certificate_entry D (AspisRows40.Protocol.protocol D).extract p.wire
      (HonestPublic.protocolPublic d) (semantic d) (roots d 0)
      (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)
      (HonestFinalPairs.pairs d) (HonestStoredAlignment.rowTail p) p HonestMergedOrder.queries j
  have hpart := HonestFinalPartAssembly.of_pairs d rs i.data HonestMergedOrder.queries
    (i.data.p1.eval i.data.alpha1)
    (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK 0 (QueryResidualBridge.values i.data HonestMergedOrder.queries))
    h33typed rfl rfl hcert hfinal
  have hverify : AspisR33.verifySR33 rs i = true := by
    apply HonestVerifyAssembly.verify rs i hmatch hboundary hsemantic
    intro q hdecode
    have hsame : q = HonestMergedOrder.queries := Option.some.inj
      (hdecode.symm.trans ((HonestDecisionAssembly.fields_queries _ i hfields).symm.trans hq))
    subst q
    simp only [hrho,hz]
    exact ⟨hfirst,hpart⟩
  have haligned := (AspisOneTx.parsedS p.wire tr p hparse).2.2.1
  have hguard : OraclePortAdmission.Guard (AspisOneTx.take33 tr) := by
    refine ⟨?_,HonestDecisionAssembly.aligned_schedule p _ haligned,i,hfields⟩
    change P.statement.tag = 2
    rw [AspisR33.transcript_statement]
    rfl
  have hlen : tr.rounds.length = 40 := by
    simp only [tr,LiteralTranscript.erasePrefix,List.length_map,P,run,AspisR33.transcript_length]
  have hdecision : (eval H (AspisR33.dV_aspisR33 p.wire tr
      (LiteralTranscript.erase (proof d n0 n1 n2 40)))).2 = true :=
    HonestDecisionAssembly.forward H p.wire tr _ p HonestMergedOrder.queries i
      hguard hlen hparse hq hall hi hverify
  refine ⟨n0,n1,n2,?_⟩
  unfold Transport.ModelAccepts AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_eval]
  exact hdecision

/-- The original two-conjunct existential target, with decoder data only. -/
theorem model_accepted_run (D : LiteralByteProtocol.Decoder) :
    ∃ (oracle : Bytes → State) (i : OraclePortStoredExperimentC4.Input),
      Transport.ModelAccepts D oracle i ∧
      (eval oracle (AspisR33.exp D (.done i : OraclePortStoredExperimentC4.Prover))).2.2 = true := by
  obtain ⟨n0,n1,n2,ha⟩ := AspisRefine.HonestAcceptedRun.accepted D HonestSpend.explicitData
  let i := HonestAcceptedWitnessData.input HonestSpend.explicitData n0 n1 n2
  exact ⟨H,i,ha,(Transport.experiment_acceptance D (.done i) H).mpr ha⟩

#print axioms AspisRefine.HonestAcceptedRun.accepted
#print axioms AspisRefine.HonestAcceptedRun.model_accepted_run
end AspisRefine.HonestAcceptedRun
