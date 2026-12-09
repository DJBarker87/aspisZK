import AspisHonestFinalRowsW5
import AspisHonestReaderAssembly
import AspisHonestRestoredMatching

/-! W5, part 4 (1 December 2026): the semantic prefix and the common opening view of A_read at
an ARBITRARY oracle.

The honest prover writes rows 0..24 with `HonestSemanticReader.rowMessage` (row 0: the trace
commitment root and C1 word; row 2: the C2 word; other rows the encoded semantic record), and the
record of row i is computed from the prefix the prover has seen (`semRule P`, Rust
`build_with_material`, whose round polynomials depend on chi, theta, mu, eta and the semantic
sumcheck challenges). `semAt` is the semantic payload the prover actually sent: row i's record of
`semRule` at the prefix of row i. No causality premise is needed.

- `sem_ordinary`: every semantic row gets an ordinary reply at every oracle (row 0 by the
  initial sampler, rows 1..24 by the plain sampler).
- `typed_semantic`: the first 25 typed rows are `HonestSemanticReader.messages semAt root w.c1
  w.c2 ch st` with the actual replies `ch`, `st` and the words `w` restored from the parsed wire.
- `semantic_read`: `LiteralSemanticPrefix.read` returns `SemanticPayloadView.pairs` of `semAt` at
  the actual challenges (`HonestSemanticReader.honest_semantic_messages_read`, generic).
- `opening_any`: `HonestReaderAssembly.opening` without its challenge-0 pins at rows 25, 26.
- `opening_read`: `LiteralOpeningView.read` of the typed rows, at every oracle, given payload
  messages at rows 25 and 26 (row 26 reply by the reseeded sampler).
Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSemanticReadW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5
attribute [local instance] Classical.propDecidable

/-- Generalised opening-view assembly: any ordinary challenges at rows 25 and 26. -/
def viewAt (w : CanonicalCutEnrichedTranscript.Words)
    (sem : List (R0P.Mask.SemMsgZ AspisWideTower.WideExact × AspisWideTower.WideExact))
    (hlen : sem.length = 25) (z0 z1 : AspisWideTower.WideExact) : LiteralOpeningView.View where
  c1 := w.c1
  c2 := w.c2
  word := LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK w.c1 w.c2
  semantic := sem
  semantic_length := hlen
  challenge25 := z0
  challenge26 := z1
  circlePoints := fun i => if i.val = 0 then
    R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf z0)
    else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf z1)
  functionals := SelectedOpeningFunctionals.functionals (E := AspisWideTower.WideExact)
    (sem.map Prod.snd)
    (fun i => if i.val = 0 then R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf z0)
      else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf z1))
  baseFunctional := SelectedOpeningFunctionals.rawBase (E := AspisWideTower.WideExact)
    (sem.map Prod.snd)
    (fun i => if i.val = 0 then R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf z0)
      else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf z1))

theorem opening_any (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (w : CanonicalCutEnrichedTranscript.Words)
    (sem : List (R0P.Mask.SemMsgZ AspisWideTower.WideExact × AspisWideTower.WideExact))
    (hlen : sem.length = 25) (hprefix : (rs.take 25).length = 25)
    (hc1 : LiteralTranscript.c1At rs = some w.c1)
    (hc2 : LiteralTranscript.c2At rs = some w.c2)
    (hsem : LiteralSemanticPrefix.read LiteralOpeningView.eK 0 (rs.take 25) = some sem)
    (z0 z1 : AspisWideTower.WideExact)
    (h25 : LiteralChallengeRead.ordinaryAt rs 25 = some z0)
    (h26 : LiteralChallengeRead.ordinaryAt rs 26 = some z1) :
    LiteralOpeningView.read rs = some (viewAt w sem hlen z0 z1) := by
  rw [LiteralOpeningView.read, dite_eq_left hprefix, hc1, hc2]
  dsimp only
  split
  · rename_i hn
    rw [hn] at hsem
    contradiction
  · rename_i actual ha
    have same : actual = sem := Option.some.inj (ha.symm.trans hsem)
    subst actual
    rw [h25, h26]
    rfl

/-- Row 26 with a payload gets an ordinary reply at every oracle (reseeded sampler). -/
theorem reseed_row (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (b : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload b) :
    ∃ v s, (eval H (LiteralByteSampler.samp 26 P m).toProgram).2 =
      (TranscriptView.Value.ordinary v, s) := by
  rw [value_unified, hm, UnifiedSampler.row_reseed, DuplexSamplers.reseeded_eval]
  exact ⟨_, _, rfl⟩

/-- Row 0 with the initial message gets an ordinary reply at every oracle. -/
theorem initial_row (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (r : State)
    (hm : LiteralTranscript.erase m = .initial r) :
    ∃ v s, (eval H (LiteralByteSampler.samp 0 P m).toProgram).2 =
      (TranscriptView.Value.ordinary v, s) := by
  rw [value_unified, hm, UnifiedSampler.row_zero, DuplexSamplers.initial_eval]
  exact ⟨_, _, rfl⟩

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (step : Step)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)

/-- The semantic payload the prover sent: row i's record, computed at row i's prefix. -/
def semAt : SemanticPrefixCodec.Full := fun i => semRule (prefixOf stored H pub step i.val) i

/-- The prover's semantic rows. -/
def SemRows : Prop := ∀ i : Fin 25, step i.val (prefixOf stored H pub step i.val) =
  HonestSemanticReader.rowMessage (semRule (prefixOf stored H pub step i.val)) root c1 c2 i

theorem msg_sem (hs : SemRows stored H pub step semRule root c1 c2) (i : Fin 25) :
    msgAt stored H pub step i.val =
      HonestSemanticReader.rowMessage (semAt stored H pub step semRule) root c1 c2 i := by
  rw [msgAt_off33 stored H pub step i.val (by have := i.isLt; omega), hs i]
  rfl

/-- Same reply shape lemma as `claims_ordinary`, for the semantic rows. -/
theorem sem_ordinary (hs : SemRows stored H pub step semRule root c1 c2) (i : Fin 25) :
    chalAt stored H pub step i.val =
      (TranscriptView.Value.ordinary (chalVal (chalAt stored H pub step i.val)),
        (chalAt stored H pub step i.val).2) := by
  have hm := msg_sem stored H pub step semRule root c1 c2 hs i
  have hi := i.isLt
  have key : ∃ v s, chalAt stored H pub step i.val = (TranscriptView.Value.ordinary v, s) := by
    by_cases h0 : i.val = 0
    · have h := initial_row H (prefixOf stored H pub step i.val) (msgAt stored H pub step i.val) root
        (by rw [hm]; simp [HonestSemanticReader.rowMessage, HonestSemanticReader.message, h0,
          LiteralTranscript.erase])
      rw [h0] at h ⊢
      simpa only [h0] using h
    · obtain ⟨b, hb⟩ : ∃ b, LiteralTranscript.erase (msgAt stored H pub step i.val) = .payload b := by
        rw [hm]
        simp only [HonestSemanticReader.rowMessage, HonestSemanticReader.message, h0, ite_false]
        split <;> exact ⟨_, rfl⟩
      exact ordinary_row H i.val h0 (by omega) (by omega) _ _ b hb
  obtain ⟨v, s, hv⟩ := key
  have hv' : chalAt stored H pub step i.val = (TranscriptView.Value.ordinary v, s) := hv
  rw [hv']
  rfl

/-- The first 25 typed rows of the honest transcript, at every oracle. -/
theorem typed_semantic (hs : SemRows stored H pub step semRule root c1 c2)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (n : Nat) (hn : 33 ≤ n) :
    ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33).take 25 =
      HonestSemanticReader.messages (semAt stored H pub step semRule) root
        (OraclePortStoredDecisionDraftC4.words p q).c1 (OraclePortStoredDecisionDraftC4.words p q).c2
        (fun i => chalVal (chalAt stored H pub step i.val)) (fun i => (chalAt stored H pub step i.val).2) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 25
  · rw [List.getElem?_take, if_pos hi,
      typed_entry p q _ i (by omega) _ _ (erased_entry D E stored H pub step n i (by omega)),
      msg_sem stored H pub step semRule root c1 c2 hs ⟨i, hi⟩,
      HonestRestoredMatching.restore_semantic _ _ _ _ _ ⟨i, hi⟩]
    simp only [HonestSemanticReader.messages, List.getElem?_ofFn, dite_eq_left hi]
    rw [← sem_ordinary stored H pub step semRule root c1 c2 hs ⟨i, hi⟩]
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [HonestSemanticReader.messages, List.length_ofFn]; omega)]

abbrev semPairs (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) :=
  SemanticPayloadView.pairs
    (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK (OraclePortStoredDecisionDraftC4.words p q).c2)
    (semAt stored H pub step semRule) (fun i => chalVal (chalAt stored H pub step i.val))

theorem semantic_read (hs : SemRows stored H pub step semRule root c1 c2)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (n : Nat) (hn : 33 ≤ n) :
    LiteralSemanticPrefix.read LiteralOpeningView.eK 0
      (((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33).take 25) =
      some (semPairs stored H pub step semRule p q) := by
  rw [typed_semantic D E stored H pub step semRule root c1 c2 hs p q n hn]
  exact HonestSemanticReader.honest_semantic_messages_read ..

theorem c1_read (hs : SemRows stored H pub step semRule root c1 c2)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (n : Nat) (hn : 33 ≤ n) :
    LiteralTranscript.c1At ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) =
      some (OraclePortStoredDecisionDraftC4.words p q).c1 := by
  unfold LiteralTranscript.c1At
  rw [typed_entry p q _ 0 (by omega) _ _ (erased_entry D E stored H pub step n 0 (by omega)),
    msg_sem stored H pub step semRule root c1 c2 hs ⟨0, by omega⟩]
  rfl

theorem c2_read (hs : SemRows stored H pub step semRule root c1 c2)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (n : Nat) (hn : 33 ≤ n) :
    LiteralTranscript.c2At ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) =
      some (OraclePortStoredDecisionDraftC4.words p q).c2 := by
  unfold LiteralTranscript.c2At
  rw [typed_entry p q _ 2 (by omega) _ _ (erased_entry D E stored H pub step n 2 (by omega)),
    msg_sem stored H pub step semRule root c1 c2 hs ⟨2, by omega⟩]
  rfl

/-- The common opening view of A_read at every oracle. Rows 25 and 26 carry payloads (the
circle records); their replies are the circle-point challenges. -/
theorem opening_read (hs : SemRows stored H pub step semRule root c1 c2)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (n : Nat) (hn : 33 ≤ n)
    (b25 b26 : SelectedTranscriptParams.Message)
    (h25 : step 25 (prefixOf stored H pub step 25) = .payload b25)
    (h26 : step 26 (prefixOf stored H pub step 26) = .payload b26) :
    ∃ z0 z1 hlen, LiteralOpeningView.read
        ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) =
      some (viewAt (OraclePortStoredDecisionDraftC4.words p q) (semPairs stored H pub step semRule p q)
        hlen z0 z1) ∧
      chalAt stored H pub step 25 = (TranscriptView.Value.ordinary z0, (chalAt stored H pub step 25).2) ∧
      chalAt stored H pub step 26 = (TranscriptView.Value.ordinary z1, (chalAt stored H pub step 26).2) := by
  obtain ⟨z0, s0, hz0, hr0⟩ := typed_ordinary D E stored H pub step p q n 25 (by omega) (by omega)
    (by omega) (by omega) (by omega) b25 h25
  have hm26 : LiteralTranscript.erase (msgAt stored H pub step 26) = .payload b26 := by
    rw [msgAt_off33 stored H pub step 26 (by omega), h26]; rfl
  obtain ⟨z1, s1, hz1⟩ := reseed_row H (prefixOf stored H pub step 26) _ b26 hm26
  have hz1' : chalAt stored H pub step 26 = (TranscriptView.Value.ordinary z1, s1) := hz1
  have hr1 : LiteralChallengeRead.ordinaryAt
      ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) 26 =
      some z1 := by
    unfold LiteralChallengeRead.ordinaryAt
    rw [typed_entry p q _ 26 (by omega) _ _ (erased_entry D E stored H pub step n 26 (by omega)), hz1']
    rfl
  have hlen : (semPairs stored H pub step semRule p q).length = 25 := by
    simp only [semPairs, SemanticPayloadView.pairs, List.length_ofFn]
  refine ⟨z0, z1, hlen, ?_, by rw [hz0], by rw [hz1']⟩
  apply opening_any _ _ _ hlen
  · simp only [List.length_take, erased, LiteralTranscript.erasePrefix, OraclePortStoredDecisionDraftC4.typedRows,
      List.length_mapIdx, List.length_map, AspisR33.transcript_length]
    omega
  · exact c1_read D E stored H pub step semRule root c1 c2 hs p q n hn
  · exact c2_read D E stored H pub step semRule root c1 c2 hs p q n hn
  · exact semantic_read D E stored H pub step semRule root c1 c2 hs p q n hn
  · exact hr0
  · exact hr1

#print axioms opening_any
#print axioms reseed_row
#print axioms initial_row
#print axioms msg_sem
#print axioms sem_ordinary
#print axioms typed_semantic
#print axioms semantic_read
#print axioms c1_read
#print axioms c2_read
#print axioms opening_read
end AspisRefine.HonestSemanticReadW5
