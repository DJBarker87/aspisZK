# Round 31 theorem statements and context

All declarations below are model/codec/construction theorems, not emitted-source refinement or acceptance. Full elaborated binders are retained in the imported audit receipt (P3-JOIN-R31-COMPILES.json, final-audit-1). Each file below includes its variable and definition context, so local helper hypotheses are visible. The audit file contains no new theorem.

## AspisHonestAuthenticatedReadRun.lean

- `queries_of_entry`: `docs/research/future-version/lean/refine/AspisHonestAuthenticatedReadRun.lean:21`
- `constructed`: `docs/research/future-version/lean/refine/AspisHonestAuthenticatedReadRun.lean:36`

```lean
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
```

## AspisHonestAuthenticationAssembly.lean

- `fixed_bytes`: `docs/research/future-version/lean/refine/AspisHonestAuthenticationAssembly.lean:18`
- `root_vector`: `docs/research/future-version/lean/refine/AspisHonestAuthenticationAssembly.lean:23`
- `leaf_wire`: `docs/research/future-version/lean/refine/AspisHonestAuthenticationAssembly.lean:27`
- `three`: `docs/research/future-version/lean/refine/AspisHonestAuthenticationAssembly.lean:31`

```lean
import AspisHonestStoredRoots

/-! All three authentication calls and successful full parsing on one typed
stored wire. Roots and slots are constructed from the same total oracle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestAuthenticationAssembly
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

def fixed {n : Nat} (b : Bytes) (h : b.length = n) : Fin n → Fin 256 :=
  fun i => b[i.val]'(by rw [h]; exact i.isLt)

theorem fixed_bytes {n : Nat} (b : Bytes) (h : b.length = n) : List.ofFn (fixed b h) = b := by
  apply List.ext_getElem (by simpa using h.symm)
  intro i h1 h2
  simp only [List.getElem_ofFn, fixed]

theorem root_vector (root : Nat → State) (kind : Fin 3) :
    ![root 0,root 1,root 2] kind = root kind.val := by
  fin_cases kind <;> rfl

theorem leaf_wire (p p' : Parsed) (kind pos : Nat) (h : p.wire = p'.wire) :
    leaf p kind pos = leaf p' kind pos := by
  simp only [leaf,opening,h]

theorem three (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (h0 : (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMerged p q 0)).2 = true)
    (h1 : (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMerged p q 1)).2 = true)
    (h2 : (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMerged p q 2)).2 = true) :
    (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll p q)).2 = true := by
  simp only [AspisOneTx.verifyMergedAll, AspisOneTx.mergedPrograms, List.map_cons,
    List.map_nil, OraclePortShortCircuit.short, eval_bind,
    h0,h1,h2,AspisV8R19.MemoizedProgramLaw.eval,ite_true]

#print axioms three
#print axioms fixed_bytes
#print axioms root_vector
#print axioms leaf_wire
end AspisRefine.HonestAuthenticationAssembly
```

## AspisHonestEncodingAppend.lean

- `encode_add`: `docs/research/future-version/lean/refine/AspisHonestEncodingAppend.lean:9`

```lean
import AspisHonestStoredProof

set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestEncodingAppend
open AspisR1

/-- Concatenation is proved with symbolic dimensions, before using 8 or 71. -/
theorem encode_add {A B : Type} (encode : A → List B) {n m : Nat}
    (a : Fin n → A) (b : Fin m → A) :
    FixedWidthDecoder.encode encode (Fin.addCases a b) =
      FixedWidthDecoder.encode encode a ++ FixedWidthDecoder.encode encode b := by
  simp [FixedWidthDecoder.encode, List.ofFn_add, Fin.addCases, Fin.castLE]

#print axioms encode_add
end AspisRefine.HonestEncodingAppend
```

## AspisHonestFrozenRoots.lean

- `authenticated`: `docs/research/future-version/lean/refine/AspisHonestFrozenRoots.lean:16`

```lean
import AspisHonestStoredAuthentication

/-! A named transparent root computation. Consumers keep this definition
locally opaque while composing already-proved root and authentication facts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFrozenRoots
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisR1
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings

def roots (H : Bytes → State) (c1 : Nat → C1) (c2 : Nat → C2)
    (v : Nat → Folded) (s : Nat → Nat → State) : Nat → State :=
  fun kind => HonestSparseTree.layer H (fun i => H (preimage c1 c2 v s kind i)) 18 0

theorem authenticated (H : Bytes → State) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads) (c1 : Nat → C1) (c2 : Nat → C2)
    (v : Nat → Folded) (s : Nat → Nat → State) (pairs : Fin 6 → HonestCertificate.Pair) :
    let root := roots H c1 c2 v s
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
      AspisOneTx.parseSummed result.wire = some result ∧
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll result HonestMergedOrder.queries)).2 = true := by
  exact HonestStoredAuthentication.authenticated H p o c1 c2 v s pairs

#print axioms authenticated
end AspisRefine.HonestFrozenRoots
```

## AspisHonestInputAssembly.lean

- `input_of_fields`: `docs/research/future-version/lean/refine/AspisHonestInputAssembly.lean:17`
- `fields_of_entries`: `docs/research/future-version/lean/refine/AspisHonestInputAssembly.lean:28`
- `fields_query`: `docs/research/future-version/lean/refine/AspisHonestInputAssembly.lean:40`
- `statement`: `docs/research/future-version/lean/refine/AspisHonestInputAssembly.lean:57`

```lean
import AspisHonestRestoredMatching

/-! The actual byte-derived source-input reader succeeds on the constructed
run. No terminal equations or acceptance are supplied as input premises. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestInputAssembly
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript HonestStoredOpening HonestRestoredOpening
attribute [local instance] Classical.propDecidable

/-- Symbolic forward direction of the unchanged data-choice reader. -/
theorem input_of_fields (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (data : MatchingSupport.Data AspisWideTower.WideExact)
    (fields : ∃ i, D0InstanceAdmission.Fields tr i)
    (read : LiteralMatchingData.read (typedRows parsed q tr) = some data) :
    ∃ i, input parsed q tr = some i ∧ i.data = data ∧ D0InstanceAdmission.Fields tr i := by
  refine ⟨OraclePortDataChoiceDraft.withData (Classical.choose fields) data,?_,rfl,?_⟩
  · rw [input, dite_eq_left fields, read]
    rfl
  · exact Classical.choose_spec fields

/-- The public/late field predicate is assembled from syntax observations. -/
theorem fields_of_entries (tr : RawCutTranscriptRun.ErasedPrefix)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (data : MatchingSupport.Data AspisWideTower.WideExact)
    (b31 b32 : SelectedTranscriptParams.Message) (queryBytes : List Nat)
    (state31 state32 : State) (rho : AspisWideTower.WideExact)
    (hp : SemanticPublicWire.parsePublic tr.statement.pubBytes = some decoded)
    (h31 : tr.rounds[31]? = some (.payload b31,(.queries (.ok queryBytes),state31)))
    (h32 : tr.rounds[32]? = some (.payload b32,(.ordinary rho,state32))) :
    D0InstanceAdmission.Fields tr ⟨decoded,data,.payload b31,queryBytes,state31,.payload b32,rho,state32⟩ := by
  refine ⟨hp,h31,h32,?_,?_⟩ <;> simp [LiteralTranscript.valid]

/-- Keep the query continuation symbolic while assembling the field witness. -/
theorem fields_query (tr : RawCutTranscriptRun.ErasedPrefix)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (data : MatchingSupport.Data AspisWideTower.WideExact)
    (b31 b32 : SelectedTranscriptParams.Message) (queryBytes : List Nat)
    (c31 : LiteralTranscript.Challenge) (state32 : State) (rho : AspisWideTower.WideExact)
    (hp : SemanticPublicWire.parsePublic tr.statement.pubBytes = some decoded)
    (h31 : tr.rounds[31]? = some (.payload b31,c31))
    (hq : c31.1 = .queries (.ok queryBytes))
    (h32 : tr.rounds[32]? = some (.payload b32,(.ordinary rho,state32))) :
    ∃ i, D0InstanceAdmission.Fields tr i := by
  have hc : c31 = (.queries (.ok queryBytes),c31.2) := Prod.ext hq rfl
  refine ⟨⟨decoded,data,.payload b31,queryBytes,c31.2,.payload b32,rho,state32⟩,?_⟩
  apply fields_of_entries tr decoded data b31 b32 queryBytes c31.2 state32 rho hp
  · rw [← hc]; exact h31
  · exact h32

/-- Statement projection with a symbolic row count, avoiding run reduction. -/
theorem statement (pr : AspisR33.ProtocolR33) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 pr stored H pub pf n))).statement = pub := by
  simp only [AspisOneTx.take33, LiteralTranscript.erasePrefix, AspisR33.transcript_statement]

#print axioms statement
#print axioms fields_query
#print axioms fields_of_entries
#print axioms input_of_fields
end AspisRefine.HonestInputAssembly
```

## AspisHonestReaderAssembly.lean

- `opening`: `docs/research/future-version/lean/refine/AspisHonestReaderAssembly.lean:37`
- `matching`: `docs/research/future-version/lean/refine/AspisHonestReaderAssembly.lean:59`

```lean
import AspisHonestRestoredOpening

/-! Symbolic reader assembly. Local codec observations are parameters here;
the concrete consumer independently proves each one from constructed bytes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestReaderAssembly
open AspisR1
open AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

def view (w : CanonicalCutEnrichedTranscript.Words)
    (semantic : List (R0P.Mask.SemMsgZ AspisWideTower.WideExact × AspisWideTower.WideExact))
    (hlen : semantic.length = 25) : LiteralOpeningView.View where
  c1 := w.c1
  c2 := w.c2
  word := LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    w.c1
    w.c2
  semantic := semantic
  semantic_length := hlen
  challenge25 := 0
  challenge26 := 0
  circlePoints := fun i => if i.val = 0 then
    R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf 0)
    else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf 0)
  functionals := SelectedOpeningFunctionals.functionals (E := AspisWideTower.WideExact)
    ((semantic).map Prod.snd)
    (fun i => if i.val = 0 then R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf 0)
      else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf 0))
  baseFunctional := SelectedOpeningFunctionals.rawBase (E := AspisWideTower.WideExact)
    ((semantic).map Prod.snd)
    (fun i => if i.val = 0 then R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf 0)
      else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf 0))


theorem opening (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (w : CanonicalCutEnrichedTranscript.Words)
    (sem : List (R0P.Mask.SemMsgZ AspisWideTower.WideExact × AspisWideTower.WideExact))
    (hlen : sem.length = 25) (hprefix : (rs.take 25).length = 25)
    (hc1 : LiteralTranscript.c1At rs = some w.c1)
    (hc2 : LiteralTranscript.c2At rs = some w.c2)
    (hsem : LiteralSemanticPrefix.read LiteralOpeningView.eK 0 (rs.take 25) = some sem)
    (h25 : LiteralChallengeRead.ordinaryAt rs 25 = some 0)
    (h26 : LiteralChallengeRead.ordinaryAt rs 26 = some 0) :
    LiteralOpeningView.read rs = some (view w sem hlen) := by
  rw [LiteralOpeningView.read, dite_eq_left hprefix, hc1, hc2]
  dsimp only
  split
  · rename_i hn
    rw [hn] at hsem
    contradiction
  · rename_i actual ha
    have same : actual = sem := Option.some.inj (ha.symm.trans hsem)
    subst actual
    rw [h25,h26]
    rfl

theorem matching (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (v : LiteralOpeningView.View) (o : SelectedOpeningData.Payloads)
    (V : LiteralTranscript.VWord) (gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
    (hopen : LiteralOpeningView.read rs = some v)
    (hstaged : LiteralOpeningStages.readSecond rs =
      some ⟨⟨⟨⟨o.row25,o.row26,o.row27⟩,o.row28⟩,o.row29⟩,o.row30⟩)
    (h31 : LiteralOpeningStages.readAt rs 31 (OpeningRecordCodec.decode .final) = some o.row31)
    (hv : LiteralTranscript.vAt rs = some V)
    (hg : LiteralChallengeRead.ordinaryAt rs 27 = some gamma)
    (hk : LiteralChallengeRead.ordinaryAt rs 28 = some kappa)
    (h0 : LiteralChallengeRead.ordinaryAt rs 29 = some alpha0)
    (h1 : LiteralChallengeRead.ordinaryAt rs 30 = some alpha1) :
    LiteralMatchingData.read rs = some
      (SelectedOpeningData.data o v.word V v.functionals v.baseFunctional gamma kappa alpha0 alpha1) := by
  simp only [LiteralMatchingData.read, hopen, hstaged, h31, hv, hg, hk, h0, h1, Option.bind_some]
  rfl

#print axioms opening
#print axioms matching
end AspisRefine.HonestReaderAssembly
```

## AspisHonestRestoredAlignment.lean

- `reached`: `docs/research/future-version/lean/refine/AspisHonestRestoredAlignment.lean:33`

```lean
import AspisHonestRestoredInput

/-! Byte alignment at the restored reader's interface, transporting the stored
wire projection before applying the existing symbolic alignment theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredAlignment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript HonestStoredOpening HonestRestoredOpening
attribute [local instance] Classical.propDecidable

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


theorem reached (d : HonestSpend.Data) :
    AspisOneTx.parseReachedS (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
      (LiteralTranscript.erasePrefix
        (run D E r0 (HonestPublic.protocolPublic d) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV)) =
      some (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) := by
  have hw : (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire =
      HonestStoredRun.stored r0 o.row30.1 p o.row25 o.row26 o.row27
        (inactive o) (polynomials o) c1 c2 v s n0 n1 n2 pairs := rfl
  unfold run
  rw [hw]
  exact HonestStoredAlignment.reached r0 o.row30.1 p o.row25 o.row26 o.row27
    (inactive o) (polynomials o) c1 c2 v s n0 n1 n2 pairs D E d word1 word2 wordV

#print axioms reached
end AspisRefine.HonestRestoredAlignment
```

## AspisHonestRestoredInput.lean

- `fields`: `docs/research/future-version/lean/refine/AspisHonestRestoredInput.lean:39`
- `source_input`: `docs/research/future-version/lean/refine/AspisHonestRestoredInput.lean:63`

```lean
import AspisHonestRestoredMatching
import AspisHonestInputAssembly

/-! The actual byte-derived source-input reader succeeds on the constructed
run. No terminal equations or acceptance are supplied as input premises. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredInput
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript HonestStoredOpening HonestRestoredOpening
attribute [local instance] Classical.propDecidable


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


abbrev erased := AspisOneTx.take33 (LiteralTranscript.erasePrefix
  (run D E r0 pub p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV))

include q in
theorem fields (d : HonestSpend.Data) :
    ∃ i, D0InstanceAdmission.Fields
      (erased D E r0 (HonestPublic.protocolPublic d) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV) i := by
  apply HonestInputAssembly.fields_query _ (HonestSpend.statement d)
    (HonestRestoredMatching.data r0 p o c1 c2 v s n0 n1 n2 pairs q)
    (HonestStoredAlignment.rowTail (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 31)
    (HonestStoredAlignment.rowTail (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 32)
    (HonestQueryScan.queryPrefix 22) queryChallenge 0 0
  · rw [HonestInputAssembly.statement]
    exact HonestPublic.parse_bytes d
  · have he := erased_entry D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
      (HonestPublic.protocolPublic d) p r0 word1 word2 wordV pairs
      (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 31 (by omega) (by omega)
    simpa only [challenge, Nat.reduceEqDiff, ite_false, ite_true] using he
  · exact query_value ⟨HonestPublic.protocolPublic d,[]⟩
      (HonestStoredAlignment.rowTail (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 31)
  · have he := erased_entry D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
      (HonestPublic.protocolPublic d) p r0 word1 word2 wordV pairs
      (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 32 (by omega) (by omega)
    simpa only [challenge, Nat.reduceEqDiff, ite_false, ite_true] using he

/-- The restored input succeeds and contains the exact matching data already
read from all semantic and opening rows. The public parse/late fields are
independently established above; no acceptance or check premise is retained. -/
theorem source_input (d : HonestSpend.Data) :
    ∃ i, input (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) q
        (erased D E r0 (HonestPublic.protocolPublic d) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV) = some i ∧
      i.data = HonestRestoredMatching.data r0 p o c1 c2 v s n0 n1 n2 pairs q ∧
      D0InstanceAdmission.Fields
        (erased D E r0 (HonestPublic.protocolPublic d) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV) i := by
  apply HonestInputAssembly.input_of_fields
  · exact fields D E r0 p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV d
  · exact HonestRestoredMatching.matching_read D E r0 (HonestPublic.protocolPublic d)
      p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV

#print axioms fields
#print axioms source_input
end AspisRefine.HonestRestoredInput
```

## AspisHonestRestoredMatching.lean

- `restore_semantic`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:19`
- `semantic_entry`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:52`
- `semantic_prefix`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:64`
- `semantic_read`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:82`
- `c1_read`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:89`
- `c2_read`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:96`
- `v_read`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:103`
- `ordinary`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:113`
- `opening_read`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:133`
- `matching_read`: `docs/research/future-version/lean/refine/AspisHonestRestoredMatching.lean:152`

```lean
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
```

## AspisHonestRestoredOpening.lean

- `readAt_restore`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:18`
- `erased_entry`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:35`
- `readAt`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:70`
- `at25`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:84`
- `at26`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:90`
- `at27`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:96`
- `at28`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:102`
- `at29`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:108`
- `at30`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:114`
- `at31`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:120`
- `readSecond`: `docs/research/future-version/lean/refine/AspisHonestRestoredOpening.lean:126`

```lean
import AspisHonestStoredOpening

/-! Forward staged payload readback on byte-restored rows of the actual causal
run. The words are those selected from the stored openings by the model. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredOpening
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript HonestStoredOpening
attribute [local instance] Classical.propDecidable

/-- A payload restored at an opening row retains the exact strict codec input,
including the second-word constructor at row 30. -/
theorem readAt_restore {A : Type} (decode : Bytes → Option A)
    (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (i : Nat) (lo : 25 ≤ i) (hi : i < 33)
    (b : SelectedTranscriptParams.Message) (c : LiteralTranscript.Challenge)
    (entry : tr.rounds[i]? = some (.payload b,c)) :
    LiteralOpeningStages.readAt (typedRows parsed q tr) i decode = decode b.val := by
  simp only [LiteralOpeningStages.readAt, typedRows, List.getElem?_mapIdx,
    entry, Option.map_some, Option.bind_some, restore]
  rw [ite_eq_right (by omega : i ≠ 2)]
  by_cases h30 : i = 30
  · subst i
    simp only [ite_true, LiteralTranscript.valid, ite_true, LiteralTranscript.erase]
  · simp [h30, LiteralTranscript.valid, LiteralTranscript.erase,
      show i ≠ 0 by omega, show i ≠ 2 by omega, hi]

/-- The reached erased payload at each opening row is the stored row's bytes;
no reduction of the forty-row transcript is used. -/
theorem erased_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (root : State) (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word)
    (wordV : LiteralTranscript.VWord) (pairs : Fin 6 → HonestCertificate.Pair)
    (parsed : Parsed) (i : Nat) (lo : 25 ≤ i) (hi : i < 33) :
    (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (transcript D E stored pub p root word1 word2 wordV
        (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed)) 40))).rounds[i]? =
      some (.payload (HonestStoredAlignment.rowTail parsed i),challenge pub i) := by
  simp only [AspisOneTx.take33, LiteralTranscript.erasePrefix,
    List.getElem?_take, ite_eq_left hi, List.getElem?_map]
  rw [entry D E stored pub p root word1 word2 wordV
    (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed)) 40 i (by omega) (by omega)]
  rw [message, AspisR33.message_off33 D E stored _ i _ (by omega)]
  simp only [proof, dite_eq_right (by omega : ¬ i < 25), HonestCertificate.tail,
    dite_eq_right (by omega : ¬ (34 ≤ i ∧ i < 40)), Option.map_some]
  split <;> rfl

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

/-- A symbolic row-index helper, independently discharged by the full parser. -/
theorem readAt {A : Type} (decode : Bytes → Option A) (i : Nat) (lo : 25 ≤ i) (hi : i < 33) :
    LiteralOpeningStages.readAt
      (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) i decode =
        decode (rowBytes (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) i) := by
  have he := erased_entry D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
    pub p r0 word1 word2 wordV pairs (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) i lo hi
  have hr := readAt_restore decode (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) q _ i lo hi _ _ he
  have hp := HonestStoredRun.stored_parse r0 o.row30.1 p o.row25 o.row26 o.row27
    (inactive o) (polynomials o) c1 c2 v s n0 n1 n2 pairs
  have hb := Messages.parsed_row_bounds _ _ hp i (by omega) hi
  change (rowBytes (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) i).length ≤ SelectedTranscriptParams.D at hb
  rw [HonestStoredAlignment.rowTail, Messages.bounded_exact _ hb] at hr
  exact hr

theorem at25 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 25 (CircleRecordCodec.decode 0) = some o.row25 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 25 (by omega) (by omega)]
  rw [HonestStoredOpening.row25]
  exact CircleRecordCodec.decode_encode _

theorem at26 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 26 (CircleRecordCodec.decode 1) = some o.row26 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 26 (by omega) (by omega)]
  rw [HonestStoredOpening.row26]
  exact CircleRecordCodec.decode_encode _

theorem at27 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 27 (OpeningRecordCodec.decode .gamma) = some o.row27 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 27 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).1]
  exact OpeningRecordCodec.decode_encode _

theorem at28 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 28 (OpeningRecordCodec.decode .kappa) = some o.row28 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 28 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).2.1]
  exact OpeningRecordCodec.decode_encode _

theorem at29 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 29 (OpeningRecordCodec.decode .first) = some o.row29 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 29 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).2.2.1]
  exact OpeningRecordCodec.decode_encode _

theorem at30 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 30 (OpeningRecordCodec.decode .second) = some o.row30 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 30 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).2.2.2.1]
  exact OpeningRecordCodec.decode_encode _

theorem at31 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 31 (OpeningRecordCodec.decode .final) = some o.row31 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 31 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).2.2.2.2]
  exact OpeningRecordCodec.decode_encode _

theorem readSecond :
    LiteralOpeningStages.readSecond
      (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) =
        some ⟨⟨⟨⟨o.row25,o.row26,o.row27⟩,o.row28⟩,o.row29⟩,o.row30⟩ := by
  unfold LiteralOpeningStages.readSecond LiteralOpeningStages.readFirst
    LiteralOpeningStages.readKappa LiteralOpeningStages.readGamma
  rw [at25 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at26 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at27 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at28 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at29 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at30 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rfl

#print axioms readAt_restore
#print axioms erased_entry
#print axioms readAt
#print axioms at25
#print axioms at26
#print axioms at27
#print axioms at28
#print axioms at29
#print axioms at30
#print axioms at31
#print axioms readSecond
end AspisRefine.HonestRestoredOpening
```

## AspisHonestStoredAuthentication.lean

- `authenticated`: `docs/research/future-version/lean/refine/AspisHonestStoredAuthentication.lean:22`

```lean
import AspisHonestStoredRoots
import AspisHonestAuthenticationAssembly

/-! All three authentication calls and successful full parsing on one typed
stored wire. Roots and slots are constructed from the same total oracle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestStoredAuthentication
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortBatchDraft
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings HonestStoredOpening
open HonestAuthenticationAssembly
attribute [local instance] Classical.propDecidable

/-- A complete parsed/authenticated wire, with no root, leaf, slot, parser,
acceptance, collision or runtime hypothesis. Typed semantic/opening values
remain data, and their terminal equations remain a separate obligation. -/
theorem authenticated (H : Bytes → State) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads) (c1 : Nat → C1) (c2 : Nat → C2)
    (v : Nat → Folded) (s : Nat → Nat → State) (pairs : Fin 6 → HonestCertificate.Pair) :
    let root := fun kind => HonestSparseTree.layer H
      (fun i => H (preimage c1 c2 v s kind i)) 18 0
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
      AspisOneTx.parseSummed result.wire = some result ∧
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll result HonestMergedOrder.queries)).2 = true := by
  dsimp only
  let root := fun kind => HonestSparseTree.layer H
    (fun i => H (preimage c1 c2 v s kind i)) 18 0
  obtain ⟨b0,l0,a0⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 0) 0
  obtain ⟨b1,l1,a1⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 1) 1
  obtain ⟨b2,l2,a2⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 2) 2
  have l0' : b0.length = 32*296 := l0
  have l1' : b1.length = 32*296 := l1
  have l2' : b2.length = 32*254 := l2
  let n0 := fixed b0 l0'
  let n1 := fixed b1 l1'
  let n2 := fixed b2 l2'
  let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
  let sem := HonestStoredRoots.setRoot p (root 1)
  let openingData := HonestStoredRoots.setFoldedRoot o (root 2)
  let front := HonestStoredProof.front (root 0) (root 2) sem openingData.row25 openingData.row26 openingData.row27
    (inactive openingData) (polynomials openingData)
  have frontLen : front.length = 10055 := HonestStoredProof.front_length ..
  have wire : result.wire = HonestMergedWire.wire front (region c1 c2 v s) b0 b1 b2
      (HonestCertificate.certificate pairs) := by
    simp only [result, HonestStoredRoots.result, HonestStoredOpening.result,
      HonestStoredRun.parsed, HonestStoredRun.stored, HonestStoredRun.preCertificate,
      front, openingData, sem, HonestStoredRoots.setFoldedRoot, n0,n1,n2, fixed_bytes,
      HonestMergedWire.wire, List.append_assoc]
  have leaves (kind : Fin 3) (pos : Fin 22) : leaf result kind.val pos.val =
      preimage c1 c2 v s kind.val (index HonestMergedOrder.queries kind.val pos.val) := by
    have h := leaf_read c1 c2 v s front (b0 ++ b1 ++ b2 ++ HonestCertificate.certificate pairs)
      frontLen [] pos kind
    apply (leaf_wire result ⟨front ++ region c1 c2 v s ++
      (b0 ++ b1 ++ b2 ++ HonestCertificate.certificate pairs),[]⟩ kind.val pos.val
      (by simpa only [HonestMergedWire.wire] using wire)).trans
    exact h
  have roots (kind : Fin 3) : committedRoot result kind.val = root kind.val := by
    have h := HonestStoredRoots.roots (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs kind
    exact h.trans (root_vector root kind)
  have slots (kind : Fin 3) : slice result.wire (AspisOneTx.mergedStart kind.val)
      (32*AspisOneTx.mergedCapacity kind.val) = ![b0,b1,b2] kind := by
    rw [wire]
    exact HonestMergedWire.slots_read _ _ _ _ _ _ frontLen (region_length ..) l0' l1' l2' kind
  have all (kind : Fin 3) : (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true := by
    fin_cases kind
    · exact a0 result (leaves 0) (roots 0) (slots 0)
    · exact a1 result (leaves 1) (roots 1) (slots 1)
    · exact a2 result (leaves 2) (roots 2) (slots 2)
  refine ⟨n0,n1,n2,?_,all,?_⟩
  · exact HonestStoredRun.stored_parse ..
  · exact three H result HonestMergedOrder.queries
      (all ⟨0,by omega⟩) (all ⟨1,by omega⟩) (all ⟨2,by omega⟩)

#print axioms authenticated
end AspisRefine.HonestStoredAuthentication
```

## AspisHonestStoredOpening.lean

- `row25`: `docs/research/future-version/lean/refine/AspisHonestStoredOpening.lean:21`
- `row26`: `docs/research/future-version/lean/refine/AspisHonestStoredOpening.lean:32`
- `later_rows`: `docs/research/future-version/lean/refine/AspisHonestStoredOpening.lean:44`

```lean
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
```

## AspisHonestStoredOpeningBytes.lean

- `inactive_bytes`: `docs/research/future-version/lean/refine/AspisHonestStoredOpeningBytes.lean:26`
- `polynomial_bytes`: `docs/research/future-version/lean/refine/AspisHonestStoredOpeningBytes.lean:37`
- `front_bytes`: `docs/research/future-version/lean/refine/AspisHonestStoredOpeningBytes.lean:43`
- `stage_slices`: `docs/research/future-version/lean/refine/AspisHonestStoredOpeningBytes.lean:53`

```lean
import AspisHonestStoredAlignment
import R1SelectedOpeningData
import AspisHonestEncodingAppend
import AspisHonestStoredSlices

/-! Symbolic serialization of all opening-stage payloads in the complete stored
wire. These are model codec identities; no arithmetic or acceptance premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredOpening
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisR1.OraclePortCompactDraft SemanticCoefficientCodec
open MixedLeafEncoding FoldedLeafCodec
open HonestEncodingAppend
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


def inactive (o : SelectedOpeningData.Payloads) : Fin 8 → AspisWideTower.WideExact :=
  fun i => Fin.addCases (m := 1) (n := 7) (motive := fun _ => AspisWideTower.WideExact) (fun _ => o.row28) o.row29 i

def polynomials (o : SelectedOpeningData.Payloads) : Fin 71 → AspisWideTower.WideExact :=
  fun i => Fin.addCases (m := 7) (n := 64) (motive := fun _ => AspisWideTower.WideExact) o.row30.2 o.row31 i

theorem inactive_bytes (o : SelectedOpeningData.Payloads) :
    HonestStoredProof.wides (inactive o) =
      encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29 := by
  change FixedWidthDecoder.encode FoldedLeafCodec.encodeWide
    (Fin.addCases (fun _ : Fin 1 => o.row28) (o.row29 : Fin 7 → AspisWideTower.WideExact)) = _
  rw [encode_add]
  have h : FixedWidthDecoder.encode FoldedLeafCodec.encodeWide
      (fun _ : Fin 1 => o.row28) = encodeWide o.row28 := by rfl
  rw [h]
  rfl

theorem polynomial_bytes (o : SelectedOpeningData.Payloads) :
    HonestStoredProof.wides (polynomials o) =
      SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 :=
  encode_add FoldedLeafCodec.encodeWide (o.row30.2 : Fin 7 → AspisWideTower.WideExact)
    (o.row31 : Fin 64 → AspisWideTower.WideExact)

theorem front_bytes (r0 : State) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads) :
    HonestStoredProof.front r0 o.row30.1 p o.row25 o.row26 o.row27 (inactive o) (polynomials o) =
      HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++
      HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++
      SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++
      SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 := by
  simp only [HonestStoredProof.front, inactive_bytes, polynomial_bytes, List.append_assoc]

/-- Every physical stage slice, with arbitrary packed/node/certificate suffix. -/
theorem stage_slices (r0 : State) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads) (extra : Bytes) :
    let w := HonestStoredProof.front r0 o.row30.1 p o.row25 o.row26 o.row27 (inactive o) (polynomials o) ++ extra
    slice w 7031 464 = HonestCompactValues.compactValues o.row27 ∧
    slice w 7495 32 = encodeWide o.row28 ∧
    slice w 7527 224 = SelectedFieldSequenceCodec.encodeWide o.row29 ∧
    slice w 7751 256 = bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2 ∧
    slice w 8007 2048 = SelectedFieldSequenceCodec.encodeWide o.row31 := by
  dsimp only
  rw [front_bytes]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26) (HonestCompactValues.compactValues o.row27) (encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 ++ extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26).length = 7031 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (HonestCompactValues.compactValues o.row27).length = 464 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27) (encodeWide o.row28) (SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 ++ extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27).length = 7495 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (encodeWide o.row28).length = 32 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28) (SelectedFieldSequenceCodec.encodeWide o.row29) (bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 ++ extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28).length = 7527 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (SelectedFieldSequenceCodec.encodeWide o.row29).length = 224 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29) (bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2) (SelectedFieldSequenceCodec.encodeWide o.row31 ++ extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29).length = 7751 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2).length = 256 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2) (SelectedFieldSequenceCodec.encodeWide o.row31) (extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2).length = 8007 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (SelectedFieldSequenceCodec.encodeWide o.row31).length = 2048 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h

#print axioms inactive_bytes
#print axioms polynomial_bytes
#print axioms front_bytes
#print axioms stage_slices
end AspisRefine.HonestStoredOpening
```

## AspisHonestStoredRoots.lean

- `root2_front`: `docs/research/future-version/lean/refine/AspisHonestStoredRoots.lean:22`
- `semantic_root`: `docs/research/future-version/lean/refine/AspisHonestStoredRoots.lean:47`
- `roots`: `docs/research/future-version/lean/refine/AspisHonestStoredRoots.lean:62`

```lean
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
```
