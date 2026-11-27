import AspisHonestAcceptedWitnessData
import AspisHonestDerivedReadRun

/-! Joint parsing, authentication, input and causal row-33 read on the fixed
placed/serialized witness data and fixed certificate family. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestWitnessReadRun
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open OraclePortStoredDecisionDraftC4 OraclePortSelectedDraft
open HonestAcceptedWitnessData HonestCausalSchedule
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

theorem constructed (D : LiteralByteProtocol.Decoder) (d : HonestSpend.Data) :
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
    let result := stored d n0 n1 n2
    let P := run D d n0 n1 n2
    let tr := LiteralTranscript.erasePrefix P
    AspisOneTx.parseReachedS result.wire tr = some result ∧
    queries (AspisOneTx.take33 tr) = some HonestMergedOrder.queries ∧
    (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true) ∧
    (eval H (AspisOneTx.verifyMergedAll result HonestMergedOrder.queries)).2 = true ∧
    ∃ i, OraclePortStoredDecisionDraftC4.input result HonestMergedOrder.queries (AspisOneTx.take33 tr) = some i ∧
      i.data = data d n0 n1 n2 ∧ D0InstanceAdmission.Fields (AspisOneTx.take33 tr) i ∧
      AspisR33.read33 result.wire P = some (i.data.p1.eval i.data.alpha1,
        AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
          (QueryResidualBridge.values i.data HonestMergedOrder.queries)) ∧
      P.rounds[33]? = some (AspisR33.claimsMessage (i.data.p1.eval i.data.alpha1)
        (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
          (QueryResidualBridge.values i.data HonestMergedOrder.queries)),
        HonestCausalSchedule.challenge (HonestPublic.protocolPublic d) 33) :=
  HonestDerivedReadRun.constructed D (AspisRows40.Protocol.protocol D).extract d
    (HonestSemanticTerminal.payloads d 0)
    (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
    (c1 d) (c2 d) (folded d) salts (HonestFinalPairs.pairs d)
    (HonestRestoredFoldChecks.w1 d) (HonestRestoredFoldChecks.w2 d) (HonestRestoredFoldChecks.wV d)

#print axioms constructed
end AspisRefine.HonestWitnessReadRun
