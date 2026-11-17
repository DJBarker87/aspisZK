import AspisHonestRestoredInput

/-! Construct the three commitment bytes of the full typed stored wire from
computed roots. These are byte/linkage identities, not hash assumptions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestStoredRoots
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortBatchDraft
open SemanticCoefficientCodec MixedLeafEncoding FoldedLeafCodec
open HonestStoredOpening
attribute [local instance] Classical.propDecidable

def setRoot (p : SemanticPrefixCodec.Full) (root : State) : SemanticPrefixCodec.Full :=
  fun i => if h : i.val = 2 then ⟨.c2Root root,h⟩ else p i

def setFoldedRoot (o : SelectedOpeningData.Payloads) (root : State) : SelectedOpeningData.Payloads :=
  {o with row30 := (root,o.row30.2)}

theorem root2_front (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (extra : Bytes) :
    slice (HonestStoredProof.front r0 r2 p a b y1 inactive polys ++ extra) 7751 32 = bytes r2 := by
  have h := HonestStoredSlices.middle
    (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p a b ++
      HonestCompactValues.compactValues y1 ++ HonestStoredProof.wides inactive)
    (bytes r2) (HonestStoredProof.wides polys ++ extra)
  have hl : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p a b ++
      HonestCompactValues.compactValues y1 ++ HonestStoredProof.wides inactive).length = 7751 := by
    simp only [List.length_append,HonestStoredProof.header_length,bytes_length,
      HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
      HonestStoredProof.wides_length]
  rw [hl,bytes_length] at h
  simpa only [HonestStoredProof.front,List.append_assoc] using h

variable (r0 r1 r2 : State) (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev result := HonestStoredOpening.result r0 (setRoot p r1) (setFoldedRoot o r2)
  c1 c2 v s n0 n1 n2 pairs

theorem semantic_root :
    ((result r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs).semantic[2]?.getD []).drop 5 = bytes r1 := by
  have h := HonestStoredAlignment.semantic_row r0 r2 (setRoot p r1) o.row25 o.row26 o.row27
    (inactive (setFoldedRoot o r2)) (polynomials (setFoldedRoot o r2))
    c1 c2 v s n0 n1 n2 pairs ⟨2,by omega⟩
  change (result r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs).semantic[2]?.getD [] = _ at h
  rw [h]
  simp only [setRoot, dite_eq_left rfl, SemanticRecordCodec.encode,
    SemanticRecordCodec.payloadTag, SemanticRecordCodec.payloadBytes,
    RecordFrameCodec.frame, RecordFrameCodec.header]
  have hh : (RecordFrameCodec.header 1 (bytes r1).length).length = 5 := by
    simp [RecordFrameCodec.header, PublicInitFrame.lengthBytes_length]
  change (RecordFrameCodec.header 1 (bytes r1).length ++ bytes r1).drop 5 = bytes r1
  rw [← hh, List.drop_left]

theorem roots (kind : Fin 3) :
    committedRoot (result r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs) kind.val = ![r0,r1,r2] kind := by
  have h0 := (HonestStoredAlignment.physical r0 r2 (setRoot p r1) o.row25 o.row26 o.row27
    (inactive (setFoldedRoot o r2)) (polynomials (setFoldedRoot o r2))
    c1 c2 v s n0 n1 n2 pairs).1
  have h1 := semantic_root r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs
  have h2 := root2_front r0 r2 (setRoot p r1) o.row25 o.row26 o.row27
    (inactive (setFoldedRoot o r2)) (polynomials (setFoldedRoot o r2))
    (HonestPackedOpenings.region c1 c2 v s ++ (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2) ++
      HonestCertificate.certificate pairs)
  have h2' : root2 (result r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs) = bytes r2 := by
    simpa only [result, HonestStoredOpening.result, HonestStoredRun.parsed,
      HonestStoredRun.stored, HonestStoredRun.preCertificate, root2, setFoldedRoot,
      List.append_assoc] using h2
  have h0' : root0 (result r0 r1 r2 p o c1 c2 v s n0 n1 n2 pairs) = bytes r0 := h0
  fin_cases kind <;> simp only [committedRoot, Nat.reduceEqDiff, ite_false, ite_true,
    h0',h1,h2',SemanticRecordCodec.decodeState_bytes,Option.getD_some,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> rfl

#print axioms root2_front
#print axioms semantic_root
#print axioms roots
end AspisRefine.HonestStoredRoots
