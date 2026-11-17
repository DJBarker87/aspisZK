import AspisHonestAuthenticatedReadRun

/-! Successful actual causal row-33 read and constructor on the same parsed,
authenticated run. No terminal equation or acceptance is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestDerivedReadRun
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings HonestStoredOpening
open HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

theorem constructed (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (pairs : Fin 6 → HonestCertificate.Pair) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord) :
    let root := HonestFrozenRoots.roots H c1 c2 v s
    let sem := HonestStoredRoots.setRoot p (root 1)
    let opening := HonestStoredRoots.setFoldedRoot o (root 2)
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
      let P := HonestRestoredOpening.run D E (root 0) (HonestPublic.protocolPublic d)
        sem opening c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
      let tr := LiteralTranscript.erasePrefix P
      AspisOneTx.parseReachedS result.wire tr = some result ∧
      queries (AspisOneTx.take33 tr) = some HonestMergedOrder.queries ∧
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll result HonestMergedOrder.queries)).2 = true ∧
      ∃ i, input result HonestMergedOrder.queries (AspisOneTx.take33 tr) = some i ∧
        i.data = HonestRestoredMatching.data (root 0) sem opening c1 c2 v s n0 n1 n2 pairs HonestMergedOrder.queries ∧
        D0InstanceAdmission.Fields (AspisOneTx.take33 tr) i ∧
        AspisR33.read33 result.wire P = some (i.data.p1.eval i.data.alpha1,
          AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data HonestMergedOrder.queries)) ∧
        P.rounds[33]? = some (AspisR33.claimsMessage (i.data.p1.eval i.data.alpha1)
          (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data HonestMergedOrder.queries)),
          challenge (HonestPublic.protocolPublic d) 33) := by
  dsimp only
  let root := HonestFrozenRoots.roots H c1 c2 v s
  let sem := HonestStoredRoots.setRoot p (root 1)
  let opening := HonestStoredRoots.setFoldedRoot o (root 2)
  obtain ⟨n0,n1,n2,hparse,hq,hall,hall',i,hi,hd,hf⟩ :=
    HonestAuthenticatedReadRun.constructed D E d p o c1 c2 v s pairs word1 word2 wordV
  let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
  let P := HonestRestoredOpening.run D E (root 0) (HonestPublic.protocolPublic d)
    sem opening c1 c2 v s n0 n1 n2 pairs word1 word2 wordV
  have hr := AspisR33.read33Bytes_of_input result.wire (LiteralTranscript.erasePrefix P)
    result HonestMergedOrder.queries i hparse hq hi
  have hr' : AspisR33.read33 result.wire P = some (i.data.p1.eval i.data.alpha1,
      AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
        (QueryResidualBridge.values i.data HonestMergedOrder.queries)) := hr
  have hpref := (AspisR33.read33_end (AspisR33.protocolR33 D E) result.wire H
    (HonestPublic.protocolPublic d)
    (proof sem (root 0) word1 word2 wordV (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail result)))).symm.trans hr'
  have he := entry D E result.wire (HonestPublic.protocolPublic d) sem (root 0)
    word1 word2 wordV (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail result))
    40 33 (by omega) (by omega)
  rw [message,AspisR33.message_33,AspisR33.derived33_success _ _ _ _ hpref] at he
  exact ⟨n0,n1,n2,hparse,hq,hall,hall',i,hi,hd,hf,hr',he⟩

#print axioms constructed
end AspisRefine.HonestDerivedReadRun
