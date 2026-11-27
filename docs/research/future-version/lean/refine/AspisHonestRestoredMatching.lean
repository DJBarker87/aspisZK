import AspisHonestRestoredOpening
import AspisHonestReaderAssembly

/-! The common semantic/opening view and complete matching-support reader on
restored causal rows. Scalar fields are read from the same stored wire. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredMatching
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript HonestStoredOpening HonestRestoredOpening
attribute [local instance] Classical.propDecidable

/-- Restoration substitutes precisely the three attached words, preserving
all semantic bytes. The row bound is used only to exclude row 30. -/
theorem restore_semantic (w : CanonicalCutEnrichedTranscript.Words)
    (p : SemanticPrefixCodec.Full) (root : State) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (i : Fin 25) :
    restore w i.val (LiteralTranscript.erase (HonestSemanticReader.rowMessage p root word1 word2 i)) =
      HonestSemanticReader.rowMessage p root w.c1 w.c2 i := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [HonestSemanticReader.rowMessage, HonestSemanticReader.message, h0,
      LiteralTranscript.erase, restore]
  · by_cases h2 : i.val = 2
    · simp [HonestSemanticReader.rowMessage, HonestSemanticReader.message, h0,h2,
        LiteralTranscript.erase, restore]
    · simp [HonestSemanticReader.rowMessage, HonestSemanticReader.message, h0,h2,
        LiteralTranscript.erase, restore, show i.val ≠ 30 by omega]

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (r0 : State) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (q : Fin 22 → Fin 262144)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)

abbrev parsed := result r0 p o c1 c2 v s n0 n1 n2 pairs
abbrev run := transcript D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire pub p r0 word1 word2 wordV
  (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail (parsed r0 p o c1 c2 v s n0 n1 n2 pairs))) 40
abbrev rows := typedRows (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) q
  (AspisOneTx.take33 (LiteralTranscript.erasePrefix
    (run D E r0 pub p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV)))

abbrev selected := words (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) q

theorem semantic_entry (i : Fin 25) :
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV)[i.val]? =
      some (HonestSemanticReader.rowMessage p r0
        (selected r0 p o c1 c2 v s n0 n1 n2 pairs q).c1
        (selected r0 p o c1 c2 v s n0 n1 n2 pairs q).c2 i,
        ((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact),0)) := by
  simp only [rows, typedRows, List.getElem?_mapIdx, AspisOneTx.take33,
    LiteralTranscript.erasePrefix, List.getElem?_take,
    ite_eq_left (by have := i.isLt; omega : i.val < 33), List.getElem?_map]
  rw [HonestCausalTranscript.semantic_entry]
  simp only [Option.map_some, restore_semantic]

theorem semantic_prefix :
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV).take 25 =
      HonestSemanticReader.messages p r0
        (selected r0 p o c1 c2 v s n0 n1 n2 pairs q).c1
        (selected r0 p o c1 c2 v s n0 n1 n2 pairs q).c2 (fun _ => 0) (fun _ => 0) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 25
  · rw [List.getElem?_take, ite_eq_left hi,
      semantic_entry D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV ⟨i,hi⟩]
    simp only [HonestSemanticReader.messages, List.getElem?_ofFn, dite_eq_left hi]
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [HonestSemanticReader.messages, List.length_ofFn]; omega)]

abbrev semantic := SemanticPayloadView.pairs
  (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK
    (selected r0 p o c1 c2 v s n0 n1 n2 pairs q).c2) p (fun _ => 0)

theorem semantic_read :
    LiteralSemanticPrefix.read LiteralOpeningView.eK 0
      ((rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV).take 25) =
        some (semantic r0 p o c1 c2 v s n0 n1 n2 pairs q) := by
  rw [semantic_prefix]
  exact HonestSemanticReader.honest_semantic_messages_read ..

theorem c1_read : LiteralTranscript.c1At
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) =
      some (selected r0 p o c1 c2 v s n0 n1 n2 pairs q).c1 := by
  have he := semantic_entry D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV ⟨0,by omega⟩
  rw [LiteralTranscript.c1At, he]
  rfl

theorem c2_read : LiteralTranscript.c2At
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) =
      some (selected r0 p o c1 c2 v s n0 n1 n2 pairs q).c2 := by
  have he := semantic_entry D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV ⟨2,by omega⟩
  rw [LiteralTranscript.c2At, he]
  rfl

theorem v_read : LiteralTranscript.vAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) =
      some (selected r0 p o c1 c2 v s n0 n1 n2 pairs q).final := by
  have he := erased_entry D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
    pub p r0 word1 word2 wordV pairs (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 30 (by omega) (by omega)
  simp only [LiteralTranscript.vAt, rows, typedRows, List.getElem?_mapIdx, he,
    Option.map_some, Option.bind_some, restore, Nat.reduceEqDiff, ite_false, ite_true]

/-- Challenge reads retain the actual nonzero gamma image and the zero
ordinary values at the other opening rows. -/
theorem ordinary (i : Nat) (lo : 25 ≤ i) (hi : i < 31) :
    LiteralChallengeRead.ordinaryAt
      (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) i =
        some (if i = 27 then R0C.ModuloField.gamma 0 else 0) := by
  have he := erased_entry D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
    pub p r0 word1 word2 wordV pairs (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) i lo (by omega)
  simp only [LiteralChallengeRead.ordinaryAt, rows, typedRows, List.getElem?_mapIdx, he,
    Option.map_some, Option.bind_some, challenge]
  by_cases h26 : i = 26
  · subst i; rfl
  · by_cases h27 : i = 27
    · subst i; rfl
    · simp only [ite_eq_right h26, ite_eq_right (by omega : i ≠ 31), ite_eq_right h27]

/-- The exact common view, including the restored selected C1/C2 words. -/
def view : LiteralOpeningView.View :=
  HonestReaderAssembly.view (selected r0 p o c1 c2 v s n0 n1 n2 pairs q)
    (semantic r0 p o c1 c2 v s n0 n1 n2 pairs q)
    (by simp only [semantic, SemanticPayloadView.pairs, List.length_ofFn])

theorem opening_read : LiteralOpeningView.read
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) =
      some (view r0 p o c1 c2 v s n0 n1 n2 pairs q) := by
  apply HonestReaderAssembly.opening
  · rw [semantic_prefix]
    simp only [HonestSemanticReader.messages, List.length_ofFn]
  · exact c1_read ..
  · exact c2_read ..
  · exact semantic_read ..
  · exact ordinary D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV 25 (by omega) (by omega)
  · exact ordinary D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV 26 (by omega) (by omega)

abbrev data := SelectedOpeningData.data o
  (view r0 p o c1 c2 v s n0 n1 n2 pairs q).word
  (selected r0 p o c1 c2 v s n0 n1 n2 pairs q).final
  (view r0 p o c1 c2 v s n0 n1 n2 pairs q).functionals
  (view r0 p o c1 c2 v s n0 n1 n2 pairs q).baseFunctional
  (R0C.ModuloField.gamma 0) 0 0 0

theorem matching_read : LiteralMatchingData.read
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) =
      some (data r0 p o c1 c2 v s n0 n1 n2 pairs q) := by
  apply HonestReaderAssembly.matching
  · exact opening_read ..
  · exact HonestRestoredOpening.readSecond ..
  · exact at31 ..
  · exact v_read ..
  · exact ordinary D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV 27 (by omega) (by omega)
  · exact ordinary D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV 28 (by omega) (by omega)
  · exact ordinary D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV 29 (by omega) (by omega)
  · exact ordinary D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV 30 (by omega) (by omega)

#print axioms restore_semantic
#print axioms semantic_entry
#print axioms semantic_prefix
#print axioms semantic_read
#print axioms c1_read
#print axioms c2_read
#print axioms v_read
#print axioms ordinary
#print axioms opening_read
#print axioms matching_read
end AspisRefine.HonestRestoredMatching
