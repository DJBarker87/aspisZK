import AspisHonestStoredOpeningBytes

set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredOpening
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisR1.OraclePortCompactDraft SemanticCoefficientCodec
open MixedLeafEncoding FoldedLeafCodec
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (r0 : State) (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev result := HonestStoredRun.parsed r0 o.row30.1 p o.row25 o.row26 o.row27
  (inactive o) (polynomials o) c1 c2 v s n0 n1 n2 pairs

theorem row25 : rowBytes (result r0 p o c1 c2 v s n0 n1 n2 pairs) 25 = CircleRecordCodec.encode o.row25 := by
  have hl : (SemanticPrefixCodec.encodeFull p).length = 25 := by
    simp [SemanticPrefixCodec.encodeFull, SemanticPrefixCodec.entriesOf]
  simp only [rowBytes, result, HonestStoredRun.parsed, ite_true]
  rw [List.getElem?_append_right (by omega)]
  simp only [hl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  simp only [CircleRecordCodec.encode, RecordFrameCodec.frame, RecordFrameCodec.header,
    SelectedFieldSequenceCodec.encodeLow_length, HonestCompactRows.header, rowShape,
    Nat.reduceEqDiff, ite_false, ite_true, HonestCompactRows.le32_public]
  rfl

theorem row26 : rowBytes (result r0 p o c1 c2 v s n0 n1 n2 pairs) 26 = CircleRecordCodec.encode o.row26 := by
  have hl : (SemanticPrefixCodec.encodeFull p).length = 25 := by
    simp [SemanticPrefixCodec.encodeFull, SemanticPrefixCodec.entriesOf]
  simp only [rowBytes, result, HonestStoredRun.parsed, ite_true]
  rw [List.getElem?_append_right (by omega)]
  simp only [hl, Nat.reduceSub, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  simp only [CircleRecordCodec.encode, RecordFrameCodec.frame, RecordFrameCodec.header,
    SelectedFieldSequenceCodec.encodeLow_length, HonestCompactRows.header, rowShape,
    Nat.reduceEqDiff, ite_false, ite_true, HonestCompactRows.le32_public]
  rfl

/-- The five length-framed rows, including both polynomials and all 64 final claims. -/
theorem later_rows :
    rowBytes (result r0 p o c1 c2 v s n0 n1 n2 pairs) 27 = OpeningRecordCodec.encode o.row27 ∧
    rowBytes (result r0 p o c1 c2 v s n0 n1 n2 pairs) 28 = OpeningRecordCodec.encode o.row28 ∧
    rowBytes (result r0 p o c1 c2 v s n0 n1 n2 pairs) 29 = OpeningRecordCodec.encode o.row29 ∧
    rowBytes (result r0 p o c1 c2 v s n0 n1 n2 pairs) 30 = OpeningRecordCodec.encode o.row30 ∧
    rowBytes (result r0 p o c1 c2 v s n0 n1 n2 pairs) 31 = OpeningRecordCodec.encode o.row31 := by
  have hs := stage_slices r0 p o
    (HonestPackedOpenings.region c1 c2 v s ++ (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2) ++
      HonestCertificate.certificate pairs)
  dsimp only at hs
  have hw : (result r0 p o c1 c2 v s n0 n1 n2 pairs).wire =
    HonestStoredProof.front r0 o.row30.1 p o.row25 o.row26 o.row27 (inactive o) (polynomials o) ++
    (HonestPackedOpenings.region c1 c2 v s ++ (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2) ++
      HonestCertificate.certificate pairs) := by
    simp only [result, HonestStoredRun.parsed, HonestStoredRun.stored,
      HonestStoredRun.preCertificate, List.append_assoc]
  simp only [rowBytes, show ¬ (27:Nat) < 27 by omega, show ¬ (28:Nat) < 27 by omega,
    show ¬ (29:Nat) < 27 by omega, show ¬ (30:Nat) < 27 by omega,
    show ¬ (31:Nat) < 27 by omega, Nat.reduceEqDiff, ite_false, ite_true, hw,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2,
    HonestCompactValues.compactValues_expand]
  simp only [OpeningRecordCodec.encode, OpeningRecordCodec.encodePayload,
    OpeningRecordCodec.stateBytes, LengthFrameCodec.frame, framed,
    SelectedFieldSequenceCodec.encodeLow, HonestCompactRows.le32_public]
  cases h30 : o.row30
  simp only [h30, OpeningRecordCodec.encodePayload, OpeningRecordCodec.stateBytes, and_self]

#print axioms row25
#print axioms row26
#print axioms later_rows
end AspisRefine.HonestStoredOpening
