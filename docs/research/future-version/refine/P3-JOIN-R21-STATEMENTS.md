# Round 21 theorem statements and scope

All declarations below are mathematical/model codec helpers. None is a source refinement, semantic-check theorem, accepted-run witness or security theorem. Full namespace/open/definition context is in the linked source; definitions carry bytes, row indices, field values, literal words and challenges only. No new structure or contract is introduced.

Common data: `eK` is the existing exact-to-wide ring homomorphism parameter of the literal reader. `p : SemanticPrefixCodec.Full` is `(i : Fin 25) → RowPayload i`, a family of syntax-valid payloads, whose values remain arbitrary. `LowWide` means `x.im = 0`, the existing codec carrier. C1/C2 words, root, challenges and states are arbitrary data. These parameters do not assert a transcript, sampler, authentication or semantic equation.

Generic structural hypotheses: `semanticRows_cons` takes only physical payload length and canonical-limb bounds, discharged by `row_shape` and `openingRows_parse`; `read_rows`, `rows_parse` and `rows_parse_tail` take only the row-range bound. `row_shape`, `row_cons`, `compactPrefix_parse`, `storedSemantic_parse` and the final readback theorems assume no successful parser or reader. All other theorems have data parameters only, apart from the existing low-wide subtype invariant. No acceptance, Checks, semantic endpoint, collision-free, runtime or decoder-completeness hypothesis occurs.

## AspisHonestSemanticReader

[AspisHonestSemanticReader.lean:15](../lean/refine/AspisHonestSemanticReader.lean:15) — `encode_length_le`

```lean
theorem encode_length_le (i : Fin 25) (p : RowPayload i) :
    (encode p).length ≤ SelectedTranscriptParams.D
```

[AspisHonestSemanticReader.lean:36](../lean/refine/AspisHonestSemanticReader.lean:36) — `message_valid`

```lean
theorem message_valid (i : Fin 25) (p : RowPayload i) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word) :
    LiteralTranscript.valid i.val (message i p root c1 c2)
```

[AspisHonestSemanticReader.lean:48](../lean/refine/AspisHonestSemanticReader.lean:48) — `message_parse`

```lean
theorem message_parse
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (i : Fin 25) (p : RowPayload i) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word) :
    LiteralSemanticPrefix.parseMessage eK i (message i p root c1 c2) =
      some (SemanticPayloadView.toMessage (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p.val)
```

[AspisHonestSemanticReader.lean:93](../lean/refine/AspisHonestSemanticReader.lean:93) — `read_rows`

```lean
theorem read_rows
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact) (states : Fin 25 → State)
    (n offset : Nat) (h : offset + n ≤ 25) :
    LiteralSemanticPrefix.read eK offset
      (List.ofFn fun j : Fin n =>
        let i : Fin 25 := ⟨offset + j.val, by omega⟩
        (rowMessage p root c1 c2 i, ((.ordinary (ch i) : TranscriptView.Value AspisWideTower.WideExact), states i))) =
      some (List.ofFn fun j : Fin n =>
        let i : Fin 25 := ⟨offset + j.val, by omega⟩
        (rowSemantic eK p c2 i, ch i))
```

[AspisHonestSemanticReader.lean:124](../lean/refine/AspisHonestSemanticReader.lean:124) — `honest_semantic_messages_read`

```lean
theorem honest_semantic_messages_read
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact) (states : Fin 25 → State) :
    LiteralSemanticPrefix.read eK 0 (messages p root c1 c2 ch states) =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p ch)
```

Definitions used by these statements (exact source):

```lean
def rowBytes (i : Fin 25) (p : RowPayload i) : SelectedTranscriptParams.Message :=
  ⟨encode p, encode_length_le i p⟩
def message (i : Fin 25) (p : RowPayload i) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word) :
    LiteralTranscript.Message :=
  if i.val = 0 then .initial root c1
  else if i.val = 2 then .c2 (rowBytes i p) c2
  else .payload (rowBytes i p)
def rowMessage (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (i : Fin 25) := message i (p i) root c1 c2
def rowSemantic
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (c2 : LiteralTranscript.C2Word) (i : Fin 25) :=
  SemanticPayloadView.toMessage (fun _ => LiteralSemanticPrefix.c2Pair eK c2) (p i).val
def messages (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact) (states : Fin 25 → State) :=
  List.ofFn fun i => (rowMessage p root c1 c2 i, ((.ordinary (ch i) : TranscriptView.Value AspisWideTower.WideExact), states i))
```

## AspisHonestCompactValues

[AspisHonestCompactValues.lean:18](../lean/refine/AspisHonestCompactValues.lean:18) — `compactLow_length`

```lean
theorem compactLow_length (v : LowWide) : (compactLow v).length = 16
```

[AspisHonestCompactValues.lean:21](../lean/refine/AspisHonestCompactValues.lean:21) — `compactLow_canonical`

```lean
theorem compactLow_canonical (v : LowWide) : canonical (compactLow v)
```

[AspisHonestCompactValues.lean:27](../lean/refine/AspisHonestCompactValues.lean:27) — `high_zero`

```lean
theorem high_zero (v : LowWide) :
    (pairExactEquiv.symm v.val).2 = fun _ => 0
```

[AspisHonestCompactValues.lean:40](../lean/refine/AspisHonestCompactValues.lean:40) — `compactLow_pad`

```lean
theorem compactLow_pad (v : LowWide) :
    compactLow v ++ List.replicate 16 0 = encodeLow v
```

[AspisHonestCompactValues.lean:53](../lean/refine/AspisHonestCompactValues.lean:53) — `compactValues_length`

```lean
theorem compactValues_length {n : Nat} (vs : Fin n → LowWide) :
    (compactValues vs).length = 16 * n
```

[AspisHonestCompactValues.lean:58](../lean/refine/AspisHonestCompactValues.lean:58) — `compactValues_slice`

```lean
theorem compactValues_slice {n : Nat} (vs : Fin n → LowWide) (i : Fin n) :
    slice (compactValues vs) (16 * i.val) 16 = compactLow (vs i)
```

[AspisHonestCompactValues.lean:62](../lean/refine/AspisHonestCompactValues.lean:62) — `compactValues_canonical`

```lean
theorem compactValues_canonical {n : Nat} (vs : Fin n → LowWide) :
    canonical (compactValues vs)
```

[AspisHonestCompactValues.lean:71](../lean/refine/AspisHonestCompactValues.lean:71) — `compactValues_expand`

```lean
theorem compactValues_expand {n : Nat} (vs : Fin n → LowWide) :
    expand n (compactValues vs) = FixedWidthDecoder.encode encodeLow vs
```

Definitions used by these statements (exact source):

```lean
def compactLow (v : LowWide) : List (Fin 256) :=
  List.ofFn (encodeQM31LE (pairExactEquiv.symm v.val).1)
def compactValues {n : Nat} (vs : Fin n → LowWide) : List (Fin 256) :=
  FixedWidthDecoder.encode compactLow vs
```

## AspisHonestCompactRows

[AspisHonestCompactRows.lean:20](../lean/refine/AspisHonestCompactRows.lean:20) — `header_length`

```lean
theorem header_length (row : Nat) : (header row).length = 5
```

[AspisHonestCompactRows.lean:24](../lean/refine/AspisHonestCompactRows.lean:24) — `semanticRows_cons`

```lean
theorem semanticRows_cons (fuel row : Nat) (physical : List (Fin 256))
    (hlen : physical.length = storedSize row)
    (hc : 14 ≤ row → canonical physical) (tail : List (Fin 256)) :
    semanticRows (fuel+1) row (header row ++ physical ++ tail) =
      (semanticRows fuel (row+1) tail).map (fun out =>
        (header row ++ (if 14 ≤ row then expand ((rowShape row).2/32) physical
          else physical)) :: out)
```

[AspisHonestCompactRows.lean:65](../lean/refine/AspisHonestCompactRows.lean:65) — `le32_public`

```lean
theorem le32_public (n : Nat) : le32 n = PublicInitFrame.lengthBytes n
```

[AspisHonestCompactRows.lean:69](../lean/refine/AspisHonestCompactRows.lean:69) — `row_shape`

```lean
theorem row_shape (i : Fin 25) (p : RowPayload i) :
    (physical p).length = storedSize i.val ∧
    (14 ≤ i.val → canonical (physical p)) ∧
    header i.val ++ (if 14 ≤ i.val then expand ((rowShape i.val).2/32) (physical p)
      else physical p) = encode p
```

[AspisHonestCompactRows.lean:106](../lean/refine/AspisHonestCompactRows.lean:106) — `row_cons`

```lean
theorem row_cons (p : SemanticPrefixCodec.Full) (i : Fin 25) (fuel : Nat)
    (tail : List (Fin 256)) :
    semanticRows (fuel+1) i.val (storedRow p i ++ tail) =
      (semanticRows fuel (i.val+1) tail).map (fun out => logicalRow p i :: out)
```

[AspisHonestCompactRows.lean:115](../lean/refine/AspisHonestCompactRows.lean:115) — `rows_parse`

```lean
theorem rows_parse (p : SemanticPrefixCodec.Full) (n offset : Nat) (h : offset+n ≤ 25) :
    semanticRows n offset
      ((List.ofFn fun j : Fin n => storedRow p ⟨offset+j.val, by omega⟩).flatten) =
      some (List.ofFn fun j : Fin n => logicalRow p ⟨offset+j.val, by omega⟩)
```

[AspisHonestCompactRows.lean:136](../lean/refine/AspisHonestCompactRows.lean:136) — `compactPrefix_parse`

```lean
theorem compactPrefix_parse (p : SemanticPrefixCodec.Full) :
    semanticRows 25 0 (compactPrefix p) = some (SemanticPrefixCodec.encodeFull p)
```

Definitions used by these statements (exact source):

```lean
def storedSize (row : Nat) : Nat :=
  if 14 ≤ row then (rowShape row).2 / 2 else (rowShape row).2
def header (row : Nat) : List (Fin 256) :=
  ⟨(rowShape row).1 % 256, Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row).2
def physical {i : Fin 25} (p : RowPayload i) : List (Fin 256) :=
  match p.val with
  | .empty => []
  | .c2Root r => bytes r
  | .maskSum v => compactLow v
  | .polynomial cs => compactValues cs
def storedRow (p : SemanticPrefixCodec.Full) (i : Fin 25) : List (Fin 256) :=
  header i.val ++ physical (p i)
def logicalRow (p : SemanticPrefixCodec.Full) (i : Fin 25) : List (Fin 256) := encode (p i)
def compactPrefix (p : SemanticPrefixCodec.Full) : List (Fin 256) :=
  (List.ofFn (storedRow p)).flatten
```

## AspisHonestCompactAssembly

[AspisHonestCompactAssembly.lean:13](../lean/refine/AspisHonestCompactAssembly.lean:13) — `rows_parse_tail`

```lean
theorem rows_parse_tail (p : SemanticPrefixCodec.Full) (n offset fuel : Nat)
    (h : offset+n ≤ 25) (tail : List (Fin 256)) :
    semanticRows (n+fuel) offset
      ((List.ofFn fun j : Fin n => storedRow p ⟨offset+j.val, by omega⟩).flatten ++ tail) =
      (semanticRows fuel (offset+n) tail).map (fun rest =>
        (List.ofFn fun j : Fin n => logicalRow p ⟨offset+j.val, by omega⟩) ++ rest)
```

[AspisHonestCompactAssembly.lean:42](../lean/refine/AspisHonestCompactAssembly.lean:42) — `openingRows_parse`

```lean
theorem openingRows_parse (a : Fin 116 → LowWide) (b : Fin 29 → LowWide) :
    semanticRows 2 25 (openingRow 25 a ++ openingRow 26 b) =
      some [header 25 ++ FixedWidthDecoder.encode encodeLow a,
        header 26 ++ FixedWidthDecoder.encode encodeLow b]
```

[AspisHonestCompactAssembly.lean:69](../lean/refine/AspisHonestCompactAssembly.lean:69) — `storedSemantic_parse`

```lean
theorem storedSemantic_parse (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b : Fin 29 → LowWide) :
    semanticRows 27 0 (storedSemantic p a b) =
      some (SemanticPrefixCodec.encodeFull p ++
        [header 25 ++ FixedWidthDecoder.encode encodeLow a,
         header 26 ++ FixedWidthDecoder.encode encodeLow b])
```

[AspisHonestCompactAssembly.lean:83](../lean/refine/AspisHonestCompactAssembly.lean:83) — `honest_compact_rows_read`

```lean
theorem honest_compact_rows_read
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (a : Fin 116 → LowWide) (b : Fin 29 → LowWide)
    (root : AspisV8R19.SourceDuplexStep.State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact)
    (states : Fin 25 → AspisV8R19.SourceDuplexStep.State) :
    semanticRows 27 0 (storedSemantic p a b) =
      some (SemanticPrefixCodec.encodeFull p ++
        [header 25 ++ FixedWidthDecoder.encode encodeLow a,
         header 26 ++ FixedWidthDecoder.encode encodeLow b]) ∧
    LiteralSemanticPrefix.read eK 0
      (HonestSemanticReader.messages p root c1 c2 ch states) =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p ch)
```

Definitions used by these statements (exact source):

```lean
def openingRow (row : Nat) {n : Nat} (vs : Fin n → LowWide) : List (Fin 256) :=
  header row ++ compactValues vs
def storedSemantic (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b : Fin 29 → LowWide) : List (Fin 256) :=
  compactPrefix p ++ (openingRow 25 a ++ openingRow 26 b)
```

## AspisHonestCompactReadback

[AspisHonestCompactReadback.lean:12](../lean/refine/AspisHonestCompactReadback.lean:12) — `storedRow_length`

```lean
theorem storedRow_length (p : SemanticPrefixCodec.Full) (i : Fin 25) :
    (storedRow p i).length = 5 + storedSize i.val
```

[AspisHonestCompactReadback.lean:17](../lean/refine/AspisHonestCompactReadback.lean:17) — `compactPrefix_length`

```lean
theorem compactPrefix_length (p : SemanticPrefixCodec.Full) :
    (compactPrefix p).length = 4653
```

[AspisHonestCompactReadback.lean:23](../lean/refine/AspisHonestCompactReadback.lean:23) — `storedSemantic_length`

```lean
theorem storedSemantic_length (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b : Fin 29 → LowWide) :
    (storedSemantic p a b).length = 6983
```

[AspisHonestCompactReadback.lean:43](../lean/refine/AspisHonestCompactReadback.lean:43) — `honest_compact_rows_read`

```lean
theorem honest_compact_rows_read
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (a : Fin 116 → LowWide) (b : Fin 29 → LowWide)
    (root : AspisV8R19.SourceDuplexStep.State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact)
    (states : Fin 25 → AspisV8R19.SourceDuplexStep.State) :
    readCompact eK (storedSemantic p a b) root c1 c2 ch states =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p ch)
```

Definitions used by these statements (exact source):

```lean
def readCompact
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (raw : List (Fin 256)) (root : AspisV8R19.SourceDuplexStep.State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact)
    (states : Fin 25 → AspisV8R19.SourceDuplexStep.State) := do
  let expanded ← semanticRows 27 0 raw
  let p ← SemanticPrefixCodec.decodeFull (expanded.take 25)
  LiteralSemanticPrefix.read eK 0 (HonestSemanticReader.messages p root c1 c2 ch states)
```

