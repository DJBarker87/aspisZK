import PlatformWord
import AspisHonestExplicitAcceptW17
import CpTracePack
import CpAlignEmittedBase

/-!
# CpAlign Part 2(b) Stage 3: Front & Openings Byte-Layout Alignment (`CpAlignFrontOpenings`)

Proves the EXACT byte-for-byte structural equivalence between PVSim's
`PTOP.R2L.S8.compactProofBytesOfPublication modelPub` (bytes `8..28,359` = `28,351` bytes)
and G32's `HonestStoredRoots.result` wire (`HonestStoredProof.front` + `HonestPackedOpenings.region`),
reducing `CoreAndStageDAlign.front_openings_eq` cleanly to logical stage value equalities:

1. **Header variant word (bytes `8..16`)**: `compactVariantBytes = [2] ++ List.replicate 7 0` (`rfl`).
2. **Compaction lemma (`compactValuesBytes_encodeLow_eq`)**:
   PVSim's `compactValuesBytes` (dropping high 16 zero bytes from each 32-byte wide element)
   on G32's `FixedWidthDecoder.encode encodeLow vs` equals G32's `HonestCompactValues.compactValues vs`
   for EVERY `n` and EVERY `vs : Fin n → LowWide`!
3. **All 13 empty semantic rows (`0, 1, 3..13`)**: exact byte equality `framed4 0 [] = storedRow sem i`
   proved unconditionally.
4. **Row 2 (`r1`), Row 14 (`maskSum`), Rows 15..24 (sumcheck), Rows 25..26 (circle), Rows 27..31 (opening)**:
   exact byte equality from logical 32-byte payload equalities (the same payloads consumed by the transcript!).
5. **All 22 queried openings (`18,304` bytes = offsets `10,055..28,359`)**:
   `pub.openings.flatMap queryOpeningBytes = HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)`
   from per-query C1/C2/folded leaf payload + salt equality.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.SemanticCoefficientCodec AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisRefine
open MixedLeafEncoding FoldedLeafCodec
open HonestCompactValues HonestCompactRows HonestCompactAssembly
open HonestStoredProof HonestStoredOpening HonestStoredRoots HonestPackedOpenings
open HonestMerkleWireW5 HonestExplicitAcceptW17
open PVSim PVSim.Causal
open PTOP.R2L.S8
open CpLink CpTrace

attribute [local instance] Classical.propDecidable

/-! ## 1. Variant Word & Compaction Identities -/

theorem compactVariantBytes_eq :
    compactVariantBytes = [2] ++ List.replicate 7 0 := rfl

theorem header_drop8_eq :
    HonestStoredProof.header.drop 8 = compactVariantBytes := by
  simp [HonestStoredProof.header, AspisOneTx.summedMagic, compactVariantBytes]

private theorem le4_eq_le32 (n : Nat) :
    PVSim.Prelude.le n 4 = OraclePortCompactDraft.le32 n := by
  simp [PVSim.Prelude.le, OraclePortCompactDraft.le32, List.range_succ]

theorem compactValuesBytes_encodeLow_single (v : LowWide) :
    compactValuesBytes (encodeLow v) = compactLow v := by
  have hlen : (encodeLow v).length = 32 := by
    rw [← compactLow_pad v, List.length_append, compactLow_length, List.length_replicate]
  unfold compactValuesBytes
  rw [hlen]
  simp only [show 32 / 32 = 1 by decide, List.range_one, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.mul_zero, List.drop_zero, ← compactLow_pad v]
  rw [List.take_left' (compactLow_length v)]

theorem compactValuesBytes_encodeLow_eq {n : Nat} (vs : Fin n → LowWide) :
    compactValuesBytes (FixedWidthDecoder.encode encodeLow vs) =
      compactValues vs := by
  have hlen1 : ∀ v : LowWide, (encodeLow v).length = 32 := fun v => by
    rw [← compactLow_pad v, List.length_append, compactLow_length, List.length_replicate]
  have hlen : (FixedWidthDecoder.encode encodeLow vs).length = 32 * n := by
    simp [FixedWidthDecoder.encode, List.length_flatMap, Function.comp_def, hlen1, Nat.mul_comm]
  have hdiv : (32 * n) / 32 = n := Nat.mul_div_cancel_left n (by decide)
  unfold compactValuesBytes compactValues
  rw [hlen, hdiv]
  unfold FixedWidthDecoder.encode
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hrange, List.flatMap_map, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  have hslice : slice (FixedWidthDecoder.encode encodeLow vs) (32 * i.val) 32 = encodeLow (vs i) :=
    FixedWidthSlice.ofFn_flatMap_slice n encodeLow 32 hlen1 vs i
  unfold slice FixedWidthDecoder.encode at hslice
  have hflat : (List.ofFn vs).flatMap encodeLow =
      (List.finRange n).flatMap (fun j => encodeLow (vs j)) := by
    rw [List.ofFn_eq_map, List.flatMap_map]
  have htake : (((List.ofFn vs).flatMap encodeLow).drop (32 * i.val)).take 16 =
      ((((List.ofFn vs).flatMap encodeLow).drop (32 * i.val)).take 32).take 16 := by
    rw [List.take_take]; rfl
  rw [← hflat, htake, hslice, ← compactLow_pad (vs i), List.take_left' (compactLow_length (vs i))]

/-! ## 2. Semantic Row Serialization Alignment (Rows 0..26) -/

private theorem empty_row_eq (sem : SemanticPrefixCodec.Full) (i : Fin 25)
    (he : i.val < 2 ∨ (3 ≤ i.val ∧ i.val < 14)) :
    framed4 0 [] = storedRow sem i := by
  have htag : (rowShape i.val).1 = 0 ∧ (rowShape i.val).2 = 0 := by
    rcases he with h | ⟨h1, h2⟩
    · interval_cases h_i : i.val <;> simp [rowShape]
    · interval_cases h_i : i.val <;> simp [rowShape]
  have hp : (sem i).val = .empty := by
    have hv := (sem i).property
    cases hval : (sem i).val with
    | empty => rfl
    | c2Root _ => rw [hval] at hv; simp [SemanticRecordCodec.validRow] at hv; omega
    | maskSum _ => rw [hval] at hv; simp [SemanticRecordCodec.validRow] at hv; omega
    | polynomial _ => rw [hval] at hv; simp [SemanticRecordCodec.validRow] at hv; omega
  unfold framed4 storedRow HonestCompactRows.header physical
  simp only [hp, htag.1, htag.2, ← le4_eq_le32, List.length_nil, List.append_nil]
  rfl

private theorem row2_eq (sem : SemanticPrefixCodec.Full) (r1 : State) :
    framed4 1 (bytes r1) = storedRow (HonestStoredRoots.setRoot sem r1) ⟨2, by omega⟩ := by
  have hlen : (bytes r1).length = 32 := bytes_length r1
  unfold framed4 storedRow HonestCompactRows.header physical HonestStoredRoots.setRoot
  simp only [↓reduceDIte, rowShape, hlen, ← le4_eq_le32]
  rfl

private theorem row14_eq (sem : SemanticPrefixCodec.Full) (p : Bytes)
    (hp : p = encodeLow (SemanticPayloadView.claimPayloadAt14 sem)) :
    [⟨3, by omega⟩] ++ PVSim.Prelude.le p.length 4 ++ compactValuesBytes p =
      storedRow sem ⟨14, by omega⟩ := by
  subst hp
  rcases h14 : sem ⟨14, by omega⟩ with ⟨val, prop⟩
  cases val with
  | empty => simp [SemanticRecordCodec.validRow] at prop
  | c2Root _ => simp [SemanticRecordCodec.validRow] at prop
  | polynomial _ => simp [SemanticRecordCodec.validRow] at prop
  | maskSum v =>
    have hcl : SemanticPayloadView.claimPayloadAt14 sem = v := by
      unfold SemanticPayloadView.claimPayloadAt14
      rw [h14]
    rw [hcl]
    have hlen : (encodeLow v).length = 32 := by
      rw [← compactLow_pad v, List.length_append, compactLow_length, List.length_replicate]
    unfold storedRow HonestCompactRows.header physical
    rw [h14]
    dsimp only
    rw [hlen, compactValuesBytes_encodeLow_single v, ← le4_eq_le32]
    simp [rowShape]

private theorem row_poly_eq (sem : SemanticPrefixCodec.Full) (j : Fin 10) (p : Bytes)
    (hp : p = FixedWidthDecoder.encode encodeLow (SemanticPayloadView.coeffAt sem j)) :
    [⟨2, by omega⟩] ++ PVSim.Prelude.le p.length 4 ++ compactValuesBytes p =
      storedRow sem ⟨15 + j.val, by omega⟩ := by
  subst hp
  rcases hpj : sem ⟨15 + j.val, by omega⟩ with ⟨val, prop⟩
  cases val with
  | empty => simp [SemanticRecordCodec.validRow] at prop; omega
  | c2Root _ => simp [SemanticRecordCodec.validRow] at prop; omega
  | maskSum _ => simp [SemanticRecordCodec.validRow] at prop; omega
  | polynomial cs =>
    have hco : SemanticPayloadView.coeffAt sem j = cs := by
      unfold SemanticPayloadView.coeffAt
      rw [hpj]
    rw [hco]
    have hlen1 : ∀ v : LowWide, (encodeLow v).length = 32 := fun v => by
      rw [← compactLow_pad v, List.length_append, compactLow_length, List.length_replicate]
    have hlen : (FixedWidthDecoder.encode encodeLow cs).length = 896 := by
      simp [FixedWidthDecoder.encode, List.length_flatMap, Function.comp_def, hlen1]
    have hshape1 : (rowShape (15 + j.val)).1 = 2 := by
      fin_cases j <;> decide
    have hshape2 : (rowShape (15 + j.val)).2 = 896 := by
      fin_cases j <;> decide
    unfold storedRow HonestCompactRows.header physical
    rw [hpj]
    dsimp only
    rw [hlen, compactValuesBytes_encodeLow_eq cs, ← le4_eq_le32]
    simp only [hshape1, hshape2]
    rfl

private theorem row25_eq (a : Fin 116 → LowWide) (p : Bytes)
    (hp : p = SelectedFieldSequenceCodec.encodeLow a) :
    [⟨4, by omega⟩] ++ PVSim.Prelude.le p.length 4 ++ compactValuesBytes p =
      openingRow 25 a := by
  subst hp
  have hlen : (SelectedFieldSequenceCodec.encodeLow a).length = 3712 :=
    SelectedFieldSequenceCodec.encodeLow_length a
  unfold openingRow HonestCompactRows.header SelectedFieldSequenceCodec.encodeLow
  rw [show (FixedWidthDecoder.encode encodeLow a).length = 3712 from hlen,
    compactValuesBytes_encodeLow_eq a, ← le4_eq_le32]
  rfl

private theorem row26_eq (b : Fin 29 → LowWide) (p : Bytes)
    (hp : p = SelectedFieldSequenceCodec.encodeLow b) :
    [⟨5, by omega⟩] ++ PVSim.Prelude.le p.length 4 ++ compactValuesBytes p =
      openingRow 26 b := by
  subst hp
  have hlen : (SelectedFieldSequenceCodec.encodeLow b).length = 928 :=
    SelectedFieldSequenceCodec.encodeLow_length b
  unfold openingRow HonestCompactRows.header SelectedFieldSequenceCodec.encodeLow
  rw [show (FixedWidthDecoder.encode encodeLow b).length = 928 from hlen,
    compactValuesBytes_encodeLow_eq b, ← le4_eq_le32]
  rfl

/-- **All 27 semantic + circle rows (bytes `16..7,031` = `r0` + `6,983`-byte `storedSemantic`)**:
Exact equality from `r0`, `r1`, and logical 32-byte payloads for rows 14..26 (all 13 empty rows
`0, 1, 3..13` are discharged unconditionally!). -/
theorem compactSemanticBytes_eq_storedSemantic
    (pub : Publication) (r0 r1 : State) (sem : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b : Fin 29 → LowWide)
    (hr0 : pub.roots.1 = r0) (hr1 : pub.roots.2.1 = r1)
    (h14 : semanticPayloadOf pub.roots.2.1 pub.records 14 =
      (⟨3, by omega⟩, encodeLow (SemanticPayloadView.claimPayloadAt14 (HonestStoredRoots.setRoot sem r1))))
    (hpoly : ∀ j : Fin 10, semanticPayloadOf pub.roots.2.1 pub.records (15 + j.val) =
      (⟨2, by omega⟩, FixedWidthDecoder.encode encodeLow
        (SemanticPayloadView.coeffAt (HonestStoredRoots.setRoot sem r1) j)))
    (h25 : semanticPayloadOf pub.roots.2.1 pub.records 25 =
      (⟨4, by omega⟩, SelectedFieldSequenceCodec.encodeLow a))
    (h26 : semanticPayloadOf pub.roots.2.1 pub.records 26 =
      (⟨5, by omega⟩, SelectedFieldSequenceCodec.encodeLow b))
    (hempty : ∀ r, (r < 2 ∨ (3 ≤ r ∧ r < 14)) →
      semanticPayloadOf pub.roots.2.1 pub.records r = (0, []))
    (hrow2 : semanticPayloadOf pub.roots.2.1 pub.records 2 = (1, bytes r1)) :
    compactSemanticBytes pub.roots.1 pub.roots.2.1 pub.records =
      bytes r0 ++ storedSemantic (HonestStoredRoots.setRoot sem r1) a b := by
  unfold compactSemanticBytes storedSemantic compactPrefix
  rw [hr0]
  congr 1
  set sem' := HonestStoredRoots.setRoot sem r1
  have h27 : List.range 27 = List.range 25 ++ [25, 26] := by decide
  rw [h27, List.flatMap_append]
  congr 1
  · have h25r : List.range 25 = (List.finRange 25).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [h25r, List.flatMap_map, List.ofFn_eq_map, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases h14lt : 14 ≤ i.val
    · rw [ite_eq_left h14lt]
      by_cases hi14 : i.val = 14
      · have hfi : i = ⟨14, by omega⟩ := Fin.ext hi14
        rw [hfi, h14]
        exact row14_eq sem' _ rfl
      · have hjlt : i.val - 15 < 10 := by omega
        let j : Fin 10 := ⟨i.val - 15, hjlt⟩
        have hfi : i = ⟨15 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hfi, hpoly j]
        exact row_poly_eq sem' j _ rfl
    · rw [ite_eq_right h14lt]
      by_cases hi2 : i.val = 2
      · have hfi : i = ⟨2, by omega⟩ := Fin.ext hi2
        rw [hfi, hrow2]
        exact row2_eq sem r1
      · have he : i.val < 2 ∨ (3 ≤ i.val ∧ i.val < 14) := by omega
        rw [hempty i.val he]
        exact empty_row_eq sem' i he
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show (14 : Nat) ≤ 25 by omega, show (14 : Nat) ≤ 26 by omega, ↓reduceIte, h25, h26]
    rw [row25_eq a _ rfl, row26_eq b _ rfl]

/-! ## 3. All 22 Queried Openings Alignment (`18,304` bytes = offsets `10,055..28,359`) -/

theorem openings_region_eq
    (pub : Publication)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144)
    (hlen : pub.openings.length = 22)
    (hmatch : ∀ pos : Fin 22,
      let op := pub.openings[pos.val]'(by omega)
      op.c1.leaf.payload = encodeC1 (c1 (q pos).val) ∧
      op.c2.leaf.payload = encodeC2 (c2 (q pos).val) ∧
      op.c1.leaf.salt = s 0 (q pos).val ∧
      op.c2.leaf.salt = s 1 (q pos).val ∧
      op.folded.leaf.payload = encodeFolded (v ((q pos).val / 4)) ∧
      op.folded.leaf.salt = s 2 ((q pos).val / 4)) :
    pub.openings.flatMap queryOpeningBytes =
      HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) := by
  unfold HonestPackedOpenings.region
  have hof : pub.openings = List.ofFn (fun pos : Fin 22 => pub.openings[pos.val]'(by omega)) := by
    apply List.ext_getElem
    · simp only [hlen, List.length_ofFn]
    · intro i h1 h2; simp only [List.getElem_ofFn]
  rw [hof, List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro pos _
  obtain ⟨hc1, hc2, hs0, hs1, hfv, hs2⟩ := hmatch pos
  have hpos_div : (4 * pos.val) / 4 = pos.val := by omega
  have hpos_lt : pos.val < 22 := pos.isLt
  have hqv : HonestMerkleWireW5.qv q pos.val = (q pos).val := by
    simp [HonestMerkleWireW5.qv, Nat.mod_eq_of_lt hpos_lt]
  unfold queryOpeningBytes HonestPackedOpenings.block
  rw [hc1, hc2, hs0, hs1, hfv, hs2]
  simp only [c1Q, c2Q, vQ, sQ, hpos_div, hqv, show (0 : Nat) ≠ 2 by decide,
    show (1 : Nat) ≠ 2 by decide, ite_false, ite_true]

/-! ## 4. Complete `front_openings_eq` Assembly (Bytes `8..28,359` = `28,351` bytes) -/

/-- Extracts `(inp.stored.drop 8).take 28351` from a G32 `HonestStoredRoots.result` wire. -/
theorem stored_drop8_take28351_eq
    (r0 r1 r2 : State)
    (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) :
    let sem := HonestStoredRoots.setRoot p r1
    let o' := HonestStoredRoots.setFoldedRoot o r2
    let w := (HonestStoredRoots.result r0 r1 r2 p o
      (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) n0 n1 n2 pairs).wire
    (w.drop 8).take 28351 =
      compactVariantBytes ++ bytes r0 ++ storedSemantic sem o.row25 o.row26 ++
      compactValues o.row27 ++ encodeWide o.row28 ++
      SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes r2 ++
      SelectedFieldSequenceCodec.encodeWide o.row30.2 ++
      SelectedFieldSequenceCodec.encodeWide o.row31 ++
      HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) := by
  dsimp only
  let sem := HonestStoredRoots.setRoot p r1
  let o' := HonestStoredRoots.setFoldedRoot o r2
  let front := HonestStoredProof.front r0 r2 sem o'.row25 o'.row26 o'.row27
    (inactive o') (polynomials o')
  have hfront_eq : front =
      HonestStoredProof.header ++ bytes r0 ++ storedSemantic sem o.row25 o.row26 ++
      compactValues o.row27 ++ encodeWide o.row28 ++
      SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes r2 ++
      SelectedFieldSequenceCodec.encodeWide o.row30.2 ++
      SelectedFieldSequenceCodec.encodeWide o.row31 := by
    have hfb := HonestStoredOpening.front_bytes r0 sem o'
    simpa only [front, o', HonestStoredRoots.setFoldedRoot] using hfb
  have hfront_len : front.length = 10055 := HonestStoredProof.front_length ..
  have hreg_len : (HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)).length = 18304 :=
    HonestPackedOpenings.region_length ..
  have hwire : (HonestStoredRoots.result r0 r1 r2 p o
      (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) n0 n1 n2 pairs).wire =
      (front ++ HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)) ++
      (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2 ++ HonestCertificate.certificate pairs) := by
    simp only [HonestStoredRoots.result, HonestStoredOpening.result, HonestStoredRun.parsed,
      HonestStoredRun.stored, HonestStoredRun.preCertificate, front, o', sem,
      HonestStoredRoots.setFoldedRoot, HonestMergedWire.wire, List.append_assoc]
  have hmid_len : ((front ++ HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)).drop 8).length = 28351 := by
    rw [List.length_drop, List.length_append, hfront_len, hreg_len]
  have h8le : 8 ≤ (front ++ HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)).length := by
    rw [List.length_append, hfront_len, hreg_len]; omega
  rw [hwire, List.drop_append_of_le_length h8le, List.take_left' hmid_len]
  rw [List.drop_append_of_le_length (by rw [hfront_len]; omega : 8 ≤ front.length)]
  rw [hfront_eq]
  have hh8 : 8 ≤ HonestStoredProof.header.length := by rw [HonestStoredProof.header_length]; omega
  simp only [List.append_assoc]
  rw [List.drop_append_of_le_length hh8, header_drop8_eq]
  simp only [List.append_assoc]
  rfl

/-- **Complete `front_openings_eq` reduction**:
Discharges ALL 28,351 bytes (`8..28,359`) of `CoreAndStageDAlign.front_openings_eq` purely from:
- C1 root `r0`, C2 root `r1`, folded root `r2`,
- Logical row payloads for rows `14..31` (matching the transcript payloads),
- Leaf payloads & salts on the 22 queried openings. -/
theorem front_openings_eq_of_stage_eq
    (pub : Publication) (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (hpub : HonestCompactPub pub nodeVal)
    (r0 r1 r2 : State)
    (sem : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (q : Fin 22 → Fin 262144)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)
    (hr0 : pub.roots.1 = r0) (hr1 : pub.roots.2.1 = r1)
    (hempty : ∀ r, (r < 2 ∨ (3 ≤ r ∧ r < 14)) →
      semanticPayloadOf pub.roots.2.1 pub.records r = (0, []))
    (hrow2 : semanticPayloadOf pub.roots.2.1 pub.records 2 = (1, bytes r1))
    (h14 : semanticPayloadOf pub.roots.2.1 pub.records 14 =
      (⟨3, by omega⟩, encodeLow (SemanticPayloadView.claimPayloadAt14 (HonestStoredRoots.setRoot sem r1))))
    (hpoly : ∀ j : Fin 10, semanticPayloadOf pub.roots.2.1 pub.records (15 + j.val) =
      (⟨2, by omega⟩, FixedWidthDecoder.encode encodeLow
        (SemanticPayloadView.coeffAt (HonestStoredRoots.setRoot sem r1) j)))
    (h25 : semanticPayloadOf pub.roots.2.1 pub.records 25 =
      (⟨4, by omega⟩, SelectedFieldSequenceCodec.encodeLow o.row25))
    (h26 : semanticPayloadOf pub.roots.2.1 pub.records 26 =
      (⟨5, by omega⟩, SelectedFieldSequenceCodec.encodeLow o.row26))
    (h27 : recordPayload pub.records 27 = SelectedFieldSequenceCodec.encodeLow o.row27)
    (h28 : recordPayload pub.records 28 = encodeWide o.row28)
    (h29 : recordPayload pub.records 29 = SelectedFieldSequenceCodec.encodeWide o.row29)
    (h30 : recordPayload pub.records 30 = bytes r2 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2)
    (h31 : recordPayload pub.records 31 = SelectedFieldSequenceCodec.encodeWide o.row31)
    (hopen : ∀ pos : Fin 22,
      let op := pub.openings[pos.val]'(by rw [hpub.ops_len]; exact pos.isLt)
      op.c1.leaf.payload = encodeC1 (c1 (q pos).val) ∧
      op.c2.leaf.payload = encodeC2 (c2 (q pos).val) ∧
      op.c1.leaf.salt = s 0 (q pos).val ∧
      op.c2.leaf.salt = s 1 (q pos).val ∧
      op.folded.leaf.payload = encodeFolded (v ((q pos).val / 4)) ∧
      op.folded.leaf.salt = s 2 ((q pos).val / 4)) :
    let w := (HonestStoredRoots.result r0 r1 r2 sem o
      (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s) n0 n1 n2 pairs).wire
    (((alloc.vec.Vec.deref (compactProofVecOfPublication pub)).val.slice 0 28359).drop 8).map
      codecByte = (w.drop 8).take 28351 := by
  dsimp only
  rw [stored_drop8_take28351_eq r0 r1 r2 sem o c1 c2 v s q n0 n1 n2 pairs]
  have hvec_bytes := (compactProofVec_length_eq_57607 pub nodeVal hpub).2
  have hmap_all : (compactProofVecOfPublication pub).val.map codecByte =
      compactProofBytesOfPublication pub := by
    rw [hvec_bytes, List.map_map]
    have hcomp : codecByte ∘ byteToU8 = id := funext fun b => by
      apply Fin.ext
      simp [codecByte, byteToU8, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt b.isLt]
    rw [hcomp, List.map_id]
  have hslice_map :
      (((alloc.vec.Vec.deref (compactProofVecOfPublication pub)).val.slice 0 28359).drop 8).map codecByte =
      ((compactProofBytesOfPublication pub).take 28359).drop 8 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, List.slice, Nat.sub_zero, List.drop_zero,
      List.map_drop, List.map_take, hmap_all]
  rw [hslice_map]
  have hsem := compactSemanticBytes_eq_storedSemantic pub r0 r1 sem o.row25 o.row26 hr0 hr1
    h14 hpoly h25 h26 hempty hrow2
  have hop := openings_region_eq pub c1 c2 v s q hpub.ops_len hopen
  have h27' : compactValuesBytes (recordPayload pub.records 27) = compactValues o.row27 := by
    rw [h27]
    exact compactValuesBytes_encodeLow_eq o.row27
  set front28359 :=
    compactMagicBytes ++ compactVariantBytes ++
    (bytes r0 ++ storedSemantic (HonestStoredRoots.setRoot sem r1) o.row25 o.row26) ++
    compactValues o.row27 ++ encodeWide o.row28 ++
    SelectedFieldSequenceCodec.encodeWide o.row29 ++
    (bytes r2 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2) ++
    SelectedFieldSequenceCodec.encodeWide o.row31 ++
    HonestPackedOpenings.region (c1Q q c1) (c2Q q c2) (vQ q v) (sQ q s)
  have hfront_len : front28359.length = 28359 := by
    simp only [front28359, List.length_append, compactMagicBytes, compactVariantBytes,
      bytes_length, HonestCompactReadback.storedSemantic_length, compactValues_length,
      encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length,
      HonestPackedOpenings.region_length, List.length_cons, List.length_nil]
  have hcb : compactProofBytesOfPublication pub =
      front28359 ++
      (paddedNodeSlot (pub.openings.map QueryOpening8.c1) (sortedUniqueIndices (pub.queries.take 10) false) 146 ++
       paddedNodeSlot (pub.openings.map QueryOpening8.c2) (sortedUniqueIndices (pub.queries.take 10) false) 146 ++
       paddedNodeSlot (pub.openings.map QueryOpening8.folded) (sortedUniqueIndices (pub.queries.take 10) true) 128 ++
       paddedNodeSlot (pub.openings.map QueryOpening8.c1) (sortedUniqueIndices (pub.queries.drop 10) false) 172 ++
       paddedNodeSlot (pub.openings.map QueryOpening8.c2) (sortedUniqueIndices (pub.queries.drop 10) false) 172 ++
       paddedNodeSlot (pub.openings.map QueryOpening8.folded) (sortedUniqueIndices (pub.queries.drop 10) true) 150) := by
    unfold compactProofBytesOfPublication
    dsimp only
    rw [hsem, h27', h28, h29, h30, h31, hop]
    simp only [front28359, List.append_assoc]
  rw [hcb, List.take_left' hfront_len]
  have hm_len : compactMagicBytes.length = 8 := rfl
  simp only [front28359, List.append_assoc]
  rw [List.drop_left' hm_len]

end CpAlign
end
