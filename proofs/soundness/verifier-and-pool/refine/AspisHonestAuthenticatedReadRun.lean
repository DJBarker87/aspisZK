import AspisHonestStoredAuthentication
import AspisHonestFrozenRoots
import AspisHonestRestoredAlignment

/-! Compose full parsing, byte alignment, sampled queries, authentication and
source-input readback on one actual causal run. Terminal equations remain open. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestAuthenticatedReadRun
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings HonestStoredOpening
open HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

theorem queries_of_entry (tr : RawCutTranscriptRun.ErasedPrefix)
    (b : SelectedTranscriptParams.Message) (c : LiteralTranscript.Challenge)
    (queryBytes : List Nat) (q : Fin 22 → Fin 262144)
    (he : tr.rounds[31]? = some (.payload b,c))
    (hc : c.1 = .queries (.ok queryBytes)) (hd : LiteralQueryRead.decode queryBytes = some q) :
    queries tr = some q := by
  rw [queries,he]
  change (match c.1 with
    | .queries (.ok bs) => LiteralQueryRead.decode bs
    | _ => none) = some q
  rw [hc]
  exact hd

/-- No accepted-run or check premise. The chosen oracle, actual sampler,
three Merkle calls and input reader all belong to the same full stored wire. -/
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
        D0InstanceAdmission.Fields (AspisOneTx.take33 tr) i := by
  dsimp only
  let root := HonestFrozenRoots.roots H c1 c2 v s
  have ha := HonestFrozenRoots.authenticated H p o c1 c2 v s pairs
  let sem := HonestStoredRoots.setRoot p (root 1)
  let opening := HonestStoredRoots.setFoldedRoot o (root 2)
  obtain ⟨n0,n1,n2,hparse,hall,hall'⟩ := ha
  refine ⟨n0,n1,n2,?_,?_,hall,hall',?_⟩
  · exact HonestRestoredAlignment.reached D E (root 0) sem opening c1 c2 v s n0 n1 n2 pairs
      word1 word2 wordV d
  · apply queries_of_entry _ _ (challenge (HonestPublic.protocolPublic d) 31) (HonestQueryScan.queryPrefix 22)
    · exact HonestRestoredOpening.erased_entry D E _ (HonestPublic.protocolPublic d) sem (root 0)
        word1 word2 wordV pairs _ 31 (by omega) (by omega)
    · exact query_value ⟨HonestPublic.protocolPublic d,[]⟩
        (HonestStoredAlignment.rowTail (HonestStoredRoots.result (root 0) (root 1) (root 2)
          p o c1 c2 v s n0 n1 n2 pairs) 31)
    · exact HonestQueryDecode.decode_chosen
  · exact HonestRestoredInput.source_input D E (root 0) sem opening c1 c2 v s n0 n1 n2 pairs
      HonestMergedOrder.queries word1 word2 wordV d

#print axioms queries_of_entry
#print axioms constructed
end AspisRefine.HonestAuthenticatedReadRun
