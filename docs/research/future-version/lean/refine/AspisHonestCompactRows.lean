import AspisHonestCompactValues

/-! Forward compact semantic-row assembly. The generic step retains the actual
suffix parse result. All header, length and canonicality premises are discharged
for typed semantic payloads before the complete prefix theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCompactRows
open AspisR1 AspisR1.SemanticRecordCodec AspisR1.SemanticCoefficientCodec
open AspisR1.OraclePortCompactDraft AspisV8R19.SourceDuplexStep
open AspisRefine.HonestCompactValues
attribute [local instance] Classical.propDecidable

def storedSize (row : Nat) : Nat :=
  if 14 ≤ row then (rowShape row).2 / 2 else (rowShape row).2

def header (row : Nat) : List (Fin 256) :=
  ⟨(rowShape row).1 % 256, Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row).2

theorem header_length (row : Nat) : (header row).length = 5 := by
  simp [header, le32]

/-- Structural step for the unchanged parser, with arbitrary suffix behavior. -/
theorem semanticRows_cons (fuel row : Nat) (physical : List (Fin 256))
    (hlen : physical.length = storedSize row)
    (hc : 14 ≤ row → canonical physical) (tail : List (Fin 256)) :
    semanticRows (fuel+1) row (header row ++ physical ++ tail) =
      (semanticRows fuel (row+1) tail).map (fun out =>
        (header row ++ (if 14 ≤ row then expand ((rowShape row).2/32) physical
          else physical)) :: out) := by
  have hh := header_length row
  have hp : slice (header row ++ physical ++ tail) 5 (storedSize row) = physical := by
    rw [slice, List.append_assoc, ← hh, List.drop_left, ← hlen, List.take_left]
  have ht : (header row ++ physical ++ tail).take 5 = header row := by
    rw [List.append_assoc, ← hh, List.take_left]
  have hd : (header row ++ physical ++ tail).drop (5+storedSize row) = tail := by
    rw [show 5+storedSize row = (header row ++ physical).length by simp [hh, hlen], List.drop_left]
  have hb : ¬ (header row ++ physical ++ tail).length < 5 + storedSize row := by
    simp only [List.length_append]; omega
  have hcanon : ¬ (14 ≤ row ∧ ¬ canonical physical) := by tauto
  rw [semanticRows]
  change (if (header row ++ physical ++ tail).length < 5 + storedSize row then none
    else if (header row ++ physical ++ tail).take 5 ≠ header row then none
    else if 14 ≤ row ∧ ¬ canonical (slice (header row ++ physical ++ tail) 5 (storedSize row)) then none
    else (semanticRows fuel (row+1) ((header row ++ physical ++ tail).drop (5+storedSize row))).bind
      (fun out => some (((header row ++ physical ++ tail).take 5 ++
        (if 14 ≤ row then expand ((rowShape row).2/32)
          (slice (header row ++ physical ++ tail) 5 (storedSize row))
        else slice (header row ++ physical ++ tail) 5 (storedSize row))) :: out))) = _
  simp only [hb, ite_false, ht, hp, hcanon, hd, ne_eq, not_true_eq_false]
  cases semanticRows fuel (row+1) tail <;> rfl

def physical {i : Fin 25} (p : RowPayload i) : List (Fin 256) :=
  match p.val with
  | .empty => []
  | .c2Root r => bytes r
  | .maskSum v => compactLow v
  | .polynomial cs => compactValues cs

def storedRow (p : SemanticPrefixCodec.Full) (i : Fin 25) : List (Fin 256) :=
  header i.val ++ physical (p i)

def logicalRow (p : SemanticPrefixCodec.Full) (i : Fin 25) : List (Fin 256) := encode (p i)

theorem le32_public (n : Nat) : le32 n = PublicInitFrame.lengthBytes n := by
  simp [le32, PublicInitFrame.lengthBytes, List.range_succ, List.ofFn_succ]

/-- Per-row shape is derived from the existing typed codec, not assumed. -/
theorem row_shape (i : Fin 25) (p : RowPayload i) :
    (physical p).length = storedSize i.val ∧
    (14 ≤ i.val → canonical (physical p)) ∧
    header i.val ++ (if 14 ≤ i.val then expand ((rowShape i.val).2/32) (physical p)
      else physical p) = encode p := by
  have hi := i.isLt
  rcases p with ⟨p, hp⟩
  cases p with
  | empty =>
      have he : i.val ≠ 2 := by change i.val < 2 ∨ (3 ≤ i.val ∧ i.val < 14) at hp; omega
      have hl : i.val < 14 := by change i.val < 2 ∨ (3 ≤ i.val ∧ i.val < 14) at hp; omega
      have hs : rowShape i.val = (0,0) := by simp [rowShape, he, show i.val ≠ 14 by omega,
        show ¬ (15 ≤ i.val ∧ i.val ≤ 24) by omega, show i.val ≠ 25 by omega, show i.val ≠ 26 by omega]
      simp [physical, storedSize, hs, show ¬ 14 ≤ i.val by omega, header,
        encode, payloadTag, payloadBytes, RecordFrameCodec.frame, RecordFrameCodec.header, le32_public]
  | c2Root r =>
      have hr : i.val = 2 := hp
      simp [physical, storedSize, hr, rowShape, bytes_length, header, encode,
        payloadTag, payloadBytes, RecordFrameCodec.frame, RecordFrameCodec.header, le32_public]
  | maskSum v =>
      have hr : i.val = 14 := hp
      have hx : expand 1 (compactLow v) = encodeLow v := by
        simpa [expand, slice, List.take_of_length_le (compactLow_length v).le] using compactLow_pad v
      simp [physical, storedSize, hr, rowShape, compactLow_length, compactLow_canonical,
        header, hx, encode, payloadTag, payloadBytes, RecordFrameCodec.frame,
        RecordFrameCodec.header, encodeLow_length, le32_public]
  | polynomial cs =>
      have hr : 15 ≤ i.val := hp
      have hs : rowShape i.val = (2,896) := by
        simp [rowShape, show i.val ≠ 2 by omega, show i.val ≠ 14 by omega, hr, show i.val ≤ 24 by omega]
      have hx : expand 28 (compactValues cs) = encodeCoefficients cs := compactValues_expand cs
      simp [physical, storedSize, hs, show 14 ≤ i.val by omega, compactValues_length,
        compactValues_canonical, hx, header, encode, payloadTag,
        payloadBytes, RecordFrameCodec.frame, RecordFrameCodec.header,
        encodeCoefficients_length, le32_public]

/-- A constructed row followed by any tail, including a malformed tail. -/
theorem row_cons (p : SemanticPrefixCodec.Full) (i : Fin 25) (fuel : Nat)
    (tail : List (Fin 256)) :
    semanticRows (fuel+1) i.val (storedRow p i ++ tail) =
      (semanticRows fuel (i.val+1) tail).map (fun out => logicalRow p i :: out) := by
  obtain ⟨hl,hc,he⟩ := row_shape i (p i)
  simpa only [storedRow, logicalRow, he] using
    semanticRows_cons fuel i.val (physical (p i)) hl hc tail

/-- Symbolic row-count induction; no concrete prefix is reduced. -/
theorem rows_parse (p : SemanticPrefixCodec.Full) (n offset : Nat) (h : offset+n ≤ 25) :
    semanticRows n offset
      ((List.ofFn fun j : Fin n => storedRow p ⟨offset+j.val, by omega⟩).flatten) =
      some (List.ofFn fun j : Fin n => logicalRow p ⟨offset+j.val, by omega⟩) := by
  induction n generalizing offset with
  | zero => simp [semanticRows]
  | succ n ih =>
      rw [List.ofFn_succ, List.flatten_cons, List.ofFn_succ]
      dsimp only [Fin.val_zero, Nat.add_zero]
      change semanticRows (n+1) (⟨offset, by omega⟩ : Fin 25).val
        (storedRow p ⟨offset, by omega⟩ ++ _) = _
      rw [row_cons]
      have ht := ih (offset+1) (by omega)
      simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1, Option.map_some] using
        congrArg (Option.map (fun out => logicalRow p ⟨offset, by omega⟩ :: out)) ht

def compactPrefix (p : SemanticPrefixCodec.Full) : List (Fin 256) :=
  (List.ofFn (storedRow p)).flatten

/-- Corrected compact storage for the 25 semantic-reader rows expands to their
strict codec records. The two later opening rows are a separate assembly gate. -/
theorem compactPrefix_parse (p : SemanticPrefixCodec.Full) :
    semanticRows 25 0 (compactPrefix p) = some (SemanticPrefixCodec.encodeFull p) := by
  have hr := rows_parse p 25 0 (by omega)
  simp only [Nat.zero_add, Fin.eta] at hr
  simpa only [compactPrefix, SemanticPrefixCodec.encodeFull, SemanticPrefixCodec.entriesOf,
    SemanticPrefixCodec.encodeEntry, List.map_ofFn, Function.comp_def, logicalRow] using hr

#print axioms header_length
#print axioms semanticRows_cons
#print axioms le32_public
#print axioms row_shape
#print axioms row_cons
#print axioms rows_parse
#print axioms compactPrefix_parse
end AspisRefine.HonestCompactRows
end
