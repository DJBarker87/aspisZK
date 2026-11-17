# Round 30 exact declarations and hypotheses

All results below are mathematical/model helpers, not emitted-source refinement,
ModelAccepts or pinned-proof provenance. Oracle consistency and actual transcript
claims have exactly the scopes shown below. Every explicit
local premise is included verbatim; the imported audit exposes all generalized
binders. No new structure, class, external contract or axiom is introduced.

## AspisHonestCausalOracle

Source SHA256 `17a11efb4de20794aff30105d6529040f574f15e5cd25d72d5554084e65d05ba`; clean attempt `P1-PARSE-r30-oracle-2`.

`lean/refine/AspisHonestCausalOracle.lean:17`

```lean
theorem answers {I A O : Type} (oracle : I → A) (program : Program I A O) :
    ∀ q ∈ (eval oracle program).1, q.2 = oracle q.1
```

`lean/refine/AspisHonestCausalOracle.lean:31`

```lean
theorem ordinary_trace (i : Nat) (hi : i < 40) (h0 : i ≠ 0)
    (h26 : i ≠ 26) (h31 : i ≠ 31) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (payload : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload payload) :
    (eval H (LiteralByteSampler.samp i P m).toProgram).1 =
      [((UnifiedSampler.absorb SelectedTranscriptParams.params i (LiteralTranscript.erasePrefix P) payload).toBytes,
         absorbed (SelectedTranscriptParams.label i)),
       (address i,0),
       (advance (bytes (absorbed (SelectedTranscriptParams.label i))),0)]
```

`lean/refine/AspisHonestCausalOracle.lean:73`

```lean
theorem reached_address (i : Nat) (hi : i < 40) (h0 : i ≠ 0)
    (h26 : i ≠ 26) (h31 : i ≠ 31) :
    (eval H (LiteralByteSampler.samp i (transcript D E stored pub p root c1 c2 v tail i)
      (message D E stored pub p root c1 c2 v tail i)).toProgram).1[1]? = some (address i,0)
```

`lean/refine/AspisHonestCausalOracle.lean:91`

```lean
theorem later_address (i j : Nat) (hi : i < 40) (hj : j < 40)
    (iq : i ≠ 31) (jq : j ≠ 31) (hij : i < j) : address i ≠ address j
```

`lean/refine/AspisHonestCausalOracle.lean:95`

```lean
theorem chronology :
    (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
      (proof p root c1 c2 v tail) 40 0 ⟨pub,[]⟩)).1 =
      ((List.range 40).map fun i =>
        (eval H (LiteralByteSampler.samp i (transcript D E stored pub p root c1 c2 v tail i)
          (message D E stored pub p root c1 c2 v tail i)).toProgram).1).flatten
```

`lean/refine/AspisHonestCausalOracle.lean:106`

```lean
theorem consistent :
    ∀ q ∈ (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
      (proof p root c1 c2 v tail) 40 0 ⟨pub,[]⟩)).1, q.2 = H q.1
```

Complete definitions and proof context:

```lean
import AspisHonestCausalTranscript

/-! Actual ordinary squeeze addresses in the chronological run, and shared
oracle consistency for the entire Program trace (including repeated queries).
Address separation is proved, never assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCausalOracle
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open FS FS2 FS2.Duplex AspisR1
open HonestCausalSchedule HonestCausalTranscript HonestOracle HonestOracleRows
attribute [local instance] Classical.propDecidable

/-- Every answer in a deterministic oracle execution is the answer of that
one oracle, independently of possible address repetitions. -/
theorem answers {I A O : Type} (oracle : I → A) (program : Program I A O) :
    ∀ q ∈ (eval oracle program).1, q.2 = oracle q.1 := by
  induction program with
  | done o => simp [eval]
  | ask i k ih =>
    intro q hq
    simp only [eval, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · exact ih (oracle i) q hq

def address (i : Nat) : Bytes :=
  squeeze (bytes (absorbed (SelectedTranscriptParams.label i)))

theorem ordinary_trace (i : Nat) (hi : i < 40) (h0 : i ≠ 0)
    (h26 : i ≠ 26) (h31 : i ≠ 31) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (payload : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload payload) :
    (eval H (LiteralByteSampler.samp i P m).toProgram).1 =
      [((UnifiedSampler.absorb SelectedTranscriptParams.params i (LiteralTranscript.erasePrefix P) payload).toBytes,
         absorbed (SelectedTranscriptParams.label i)),
       (address i,0),
       (advance (bytes (absorbed (SelectedTranscriptParams.label i))),0)] := by
  rw [LiteralByteSampler.eval_eq]
  change (mapView Addr.toBytes (eval (bounded HonestQueryWords.block)
    (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m)).toProgram)).1 = _
  rw [hm,UnifiedSampler.row_ordinary _ _ i h0 h26 h31,DuplexSamplers.plain_eval]
  have ha : bounded HonestQueryWords.block (UnifiedSampler.absorb SelectedTranscriptParams.params
      i (LiteralTranscript.erasePrefix P) payload) = absorbed (SelectedTranscriptParams.label i) := by
    simp only [bounded, UnifiedSampler.absorb, absorbA, Addr.toBytes_ofBytes]
    exact absorb_answer ..
  rw [ha]
  have hs : bounded HonestQueryWords.block (squeezeA SelectedTranscriptParams.params
      (absorbed (SelectedTranscriptParams.label i))) = 0 := by
    rw [ordinary_absorbed i hi h31]
    simp only [bounded, squeezeA, Addr.toBytes_ofBytes]
    exact ordinary_pair _ _ (by rw [label_value i hi]; omega) 1
  have hx : bounded HonestQueryWords.block (advanceA SelectedTranscriptParams.params
      (absorbed (SelectedTranscriptParams.label i))) = 0 := by
    rw [ordinary_absorbed i hi h31]
    simp only [bounded, advanceA, Addr.toBytes_ofBytes]
    exact ordinary_pair _ _ (by rw [label_value i hi]; omega) 2
  simp only [squeezeA] at hs
  simp only [advanceA] at hx
  simp only [mapView,List.map_cons,List.map_nil,hs,hx,squeezeA,advanceA,
    Addr.toBytes_ofBytes,address]

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message)

/-- The actual second oracle read in a reached ordinary row is its labelled
squeeze address and chosen zero raw block. This includes chi and eta. -/
theorem reached_address (i : Nat) (hi : i < 40) (h0 : i ≠ 0)
    (h26 : i ≠ 26) (h31 : i ≠ 31) :
    (eval H (LiteralByteSampler.samp i (transcript D E stored pub p root c1 c2 v tail i)
      (message D E stored pub p root c1 c2 v tail i)).toProgram).1[1]? = some (address i,0) := by
  obtain ⟨m,hm⟩ : ∃ m, LiteralTranscript.erase
      (message D E stored pub p root c1 c2 v tail i) = .payload m := by
    by_cases h33 : i = 33
    · subst i
      rw [message,AspisR33.message_33]
      obtain ⟨m,hm⟩ := derived_payload stored (transcript D E stored pub p root c1 c2 v tail 33)
      exact ⟨m,congrArg LiteralTranscript.erase hm⟩
    · rw [message,AspisR33.message_off33 D E stored _ i _ h33]
      exact proof_payload p root c1 c2 v tail i h0
  rw [ordinary_trace i hi h0 h26 h31 _ _ m hm]
  rfl

/-- Distinct row indices ordered in time have distinct actual squeeze sites.
The row Program in `chronology` binds the earlier row before the later one. -/
theorem later_address (i j : Nat) (hi : i < 40) (hj : j < 40)
    (iq : i ≠ 31) (jq : j ≠ 31) (hij : i < j) : address i ≠ address j :=
  ordinary_squeeze_distinct i j hi hj iq jq (by omega)

theorem chronology :
    (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
      (proof p root c1 c2 v tail) 40 0 ⟨pub,[]⟩)).1 =
      ((List.range 40).map fun i =>
        (eval H (LiteralByteSampler.samp i (transcript D E stored pub p root c1 c2 v tail i)
          (message D E stored pub p root c1 c2 v tail i)).toProgram).1).flatten := by
  have h := congrArg Prod.fst (AspisR33.rows_eval (AspisR33.protocolR33 D E) stored H pub
      (proof p root c1 c2 v tail) 40 0)
  simp only [Nat.zero_add, ← List.range_eq_range'] at h
  exact h

theorem consistent :
    ∀ q ∈ (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
      (proof p root c1 c2 v tail) 40 0 ⟨pub,[]⟩)).1, q.2 = H q.1 := by
  exact answers H _

#print axioms answers
#print axioms ordinary_trace
#print axioms reached_address
#print axioms later_address
#print axioms chronology
#print axioms consistent
end AspisRefine.HonestCausalOracle

```

## AspisHonestCausalSchedule

Source SHA256 `70ea5daf3aa0f04e3e7a63c890bf32688d101ca4d452391bf93a2f90be5fad4b`; clean attempt `P1-PARSE-r30-schedule-2`.

`lean/refine/AspisHonestCausalSchedule.lean:25`

```lean
theorem proof_zero (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message) :
    proof p root c1 c2 v tail 0 = .initial root c1
```

`lean/refine/AspisHonestCausalSchedule.lean:32`

```lean
theorem proof_payload (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message)
    (i : Nat) (hi : i ≠ 0) :
    ∃ m, LiteralTranscript.erase (proof p root c1 c2 v tail i) = .payload m
```

`lean/refine/AspisHonestCausalSchedule.lean:44`

```lean
theorem derived_payload (stored : Bytes) (P : LiteralTranscript.Prefix) :
    ∃ m, AspisR33.derived33 stored P = .payload m
```

`lean/refine/AspisHonestCausalSchedule.lean:56`

```lean
theorem query_literal (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval H (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2 = queryChallenge
```

`lean/refine/AspisHonestCausalSchedule.lean:71`

```lean
theorem query_value (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    queryChallenge.1 = .queries (.ok (HonestQueryScan.queryPrefix 22))
```

`lean/refine/AspisHonestCausalSchedule.lean:84`

```lean
theorem payload_challenge (pub : LiteralTranscript.Public) (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (P : LiteralTranscript.Prefix) (hs : P.statement = pub)
    (m : LiteralTranscript.Message) (payload : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload payload) :
    (eval H (LiteralByteSampler.samp i P m).toProgram).2 = challenge pub i
```

Complete definitions and proof context:

```lean
import AspisHonestChosenValues
import AspisHonestSemanticReader
import AspisR33Protocol

/-! A constructor-valid forty-row message schedule. Row 33 remains the actual
prefix-derived R33 message, including its failure branch. All values are
obtained from the same total oracle; stored parsing is a separate obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCausalSchedule
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 FS2.Duplex AspisR1
open HonestOracle HonestOracleRows HonestOracleSchedule HonestChosenValues
attribute [local instance] Classical.propDecidable

abbrev H : Bytes → State := oracle HonestQueryWords.block

def proof (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message) :
    LiteralByteProtocol.Proof := fun i =>
  if h : i < 25 then HonestSemanticReader.rowMessage p root c1 c2 ⟨i,h⟩
  else if i = 30 then .second (tail i) v else .payload (tail i)

theorem proof_zero (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message) :
    proof p root c1 c2 v tail 0 = .initial root c1 := by
  simp only [proof, dite_eq_left (by omega : 0 < 25), HonestSemanticReader.rowMessage,
    HonestSemanticReader.message, ite_true]

theorem proof_payload (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message)
    (i : Nat) (hi : i ≠ 0) :
    ∃ m, LiteralTranscript.erase (proof p root c1 c2 v tail i) = .payload m := by
  unfold proof
  split
  · simp only [HonestSemanticReader.rowMessage, HonestSemanticReader.message,
      show ¬ i = 0 from hi, ite_false]
    split <;> exact ⟨_,rfl⟩
  · split <;> exact ⟨_,rfl⟩

theorem derived_payload (stored : Bytes) (P : LiteralTranscript.Prefix) :
    ∃ m, AspisR33.derived33 stored P = .payload m := by
  unfold AspisR33.derived33
  split <;> exact ⟨_,rfl⟩

/-- The explicit query continuation is retained, rather than being replaced
with an invented zero state. The scan is not evaluated here. -/
def queryChallenge : LiteralTranscript.Challenge :=
  UnifiedSampler.liftQuery (QueryFirstRead.result SelectedTranscriptParams.params
    (bounded HonestQueryWords.block)
    (QuerySampler.state SelectedTranscriptParams.params (bounded HonestQueryWords.block) (code 240)))

theorem query_literal (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval H (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2 = queryChallenge := by
  rw [sampler_value]
  change (eval (bounded HonestQueryWords.block) (UnifiedSampler.samp SelectedTranscriptParams.params
    (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D]) 31
    (LiteralTranscript.erasePrefix P) (.payload m)).toProgram).2 = queryChallenge
  rw [UnifiedSampler.row_query, QuerySamplerBridge.output]
  have ha : bounded HonestQueryWords.block (UnifiedSampler.absorb SelectedTranscriptParams.params
      31 (LiteralTranscript.erasePrefix P) m) = code 240 := by
    simp only [bounded, UnifiedSampler.absorb, absorbA, Addr.toBytes_ofBytes]
    rw [absorb_answer]
    rfl
  rw [ha]
  rfl

theorem query_value (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    queryChallenge.1 = .queries (.ok (HonestQueryScan.queryPrefix 22)) := by
  rw [← query_literal P m]
  exact HonestAuthenticationJoin.byte_query_result P m

/-- All continuation states and values, including the actual nonzero gamma
mapper, the extra reseed query and the query scanner's continuation. -/
def challenge (pub : LiteralTranscript.Public) (i : Nat) : LiteralTranscript.Challenge :=
  if i = 26 then (.ordinary 0,H (OpeningReseedFrame.frame pub.tag 0))
  else if i = 31 then queryChallenge
  else if i = 27 then (.ordinary (R0C.ModuloField.gamma 0),0)
  else (.ordinary 0,0)

theorem payload_challenge (pub : LiteralTranscript.Public) (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (P : LiteralTranscript.Prefix) (hs : P.statement = pub)
    (m : LiteralTranscript.Message) (payload : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload payload) :
    (eval H (LiteralByteSampler.samp i P m).toProgram).2 = challenge pub i := by
  by_cases h26 : i = 26
  · subst i
    rw [sampler_value, hm]
    have h := reseed_bounded HonestQueryWords.block (LiteralTranscript.erasePrefix P) payload
    rw [sigma_zero 26 (by omega)] at h
    simpa only [challenge, ite_true, LiteralTranscript.erasePrefix, hs] using h
  · by_cases h31 : i = 31
    · subst i
      rw [sampler_value, hm]
      have h := query_literal P payload
      rw [sampler_value] at h
      simpa only [challenge, ite_eq_right (by omega : (31:Nat) ≠ 26), ite_true, LiteralTranscript.erase] using h
    · rw [ordinary_literal _ i hi h0 h26 h31 P m payload hm]
      by_cases h27 : i = 27
      · subst i
        rw [gamma_read.1]
        rfl
      · rw [sigma_zero i h27]
        simp only [challenge, ite_eq_right h26, ite_eq_right h31, ite_eq_right h27]

#print axioms proof_zero
#print axioms proof_payload
#print axioms derived_payload
#print axioms query_literal
#print axioms query_value
#print axioms payload_challenge
end AspisRefine.HonestCausalSchedule

```

## AspisHonestCausalSemantic

Source SHA256 `0a3be7e95fb57901b20d1c5345904a553bc7a6551c673aee12a68358f348169e`; clean attempt `P1-PARSE-r30-semantic-1`.

`lean/refine/AspisHonestCausalSemantic.lean:20`

```lean
theorem prefix_rows :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds.take 25 =
      HonestSemanticReader.messages p root c1 c2 (fun _ => 0) (fun _ => 0)
```

`lean/refine/AspisHonestCausalSemantic.lean:32`

```lean
theorem read (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact) :
    LiteralSemanticPrefix.read eK 0
      ((transcript D E stored pub p root c1 c2 v tail 40).rounds.take 25) =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p (fun _ => 0))
```

`lean/refine/AspisHonestCausalSemantic.lean:41`

```lean
theorem selected_challenges_zero :
    HonestSelectedSerialized.challenges 0 0 (fun _ => 0) (fun _ => ⟨0,by rfl⟩) =
      (fun _ : Fin 25 => 0)
```

Complete definitions and proof context:

```lean
import AspisHonestCausalTranscript
import AspisHonestSemanticIdentities

/-! Read the semantic prefix of the actual chosen-oracle transcript. The
selected algebra and serialized payload construction use precisely its zero
challenges, rather than assumed reader output. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCausalSemantic
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message)

theorem prefix_rows :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds.take 25 =
      HonestSemanticReader.messages p root c1 c2 (fun _ => 0) (fun _ => 0) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 25
  · rw [List.getElem?_take, if_pos hi,
      semantic_entry D E stored pub p root c1 c2 v tail ⟨i,hi⟩]
    simp only [HonestSemanticReader.messages, List.getElem?_ofFn, dite_eq_left hi]
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [HonestSemanticReader.messages, List.length_ofFn]; omega)]

theorem read (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact) :
    LiteralSemanticPrefix.read eK 0
      ((transcript D E stored pub p root c1 c2 v tail 40).rounds.take 25) =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p (fun _ => 0)) := by
  rw [prefix_rows]
  exact HonestSemanticReader.honest_semantic_messages_read ..

/-- Every challenge input to the selected algebra/codec construction equals
its actual reached sampler value, including chi and eta. -/
theorem selected_challenges_zero :
    HonestSelectedSerialized.challenges 0 0 (fun _ => 0) (fun _ => ⟨0,by rfl⟩) =
      (fun _ : Fin 25 => 0) := by
  funext i
  simp [HonestSelectedSerialized.challenges]

#print axioms prefix_rows
#print axioms read
#print axioms selected_challenges_zero
end AspisRefine.HonestCausalSemantic

```

## AspisHonestCausalTranscript

Source SHA256 `b061f24c9880f59a8abf34706ff55ad8c1a5518304717368ee6df32d4954c8ad`; clean attempt `P1-PARSE-r30-transcript-3`.

`lean/refine/AspisHonestCausalTranscript.lean:15`

```lean
theorem transcript_entry (pr : AspisR33.ProtocolR33) (b : Bytes) (oracle : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (hi : i < n) :
    let P
```

`lean/refine/AspisHonestCausalTranscript.lean:48`

```lean
theorem sampler_challenge (i : Nat) (hi : i < 40) :
    (eval H (LiteralByteSampler.samp i
      (transcript D E stored pub p root c1 c2 v tail i)
      (message D E stored pub p root c1 c2 v tail i)).toProgram).2 = challenge pub i
```

`lean/refine/AspisHonestCausalTranscript.lean:71`

```lean
theorem entry (n i : Nat) (hin : i < n) (hi : i < 40) :
    (transcript D E stored pub p root c1 c2 v tail n).rounds[i]? =
      some (message D E stored pub p root c1 c2 v tail i, challenge pub i)
```

`lean/refine/AspisHonestCausalTranscript.lean:86`

```lean
theorem program_result :
    (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
      (proof p root c1 c2 v tail) 40 0 ⟨pub,[]⟩)).2 =
      transcript D E stored pub p root c1 c2 v tail 40
```

`lean/refine/AspisHonestCausalTranscript.lean:94`

```lean
theorem forty_rows :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds =
      List.ofFn (fun i : Fin 40 =>
        (message D E stored pub p root c1 c2 v tail i.val, challenge pub i.val))
```

`lean/refine/AspisHonestCausalTranscript.lean:109`

```lean
theorem semantic_entry (i : Fin 25) :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds[i.val]? =
      some (HonestSemanticReader.rowMessage p root c1 c2 i,
        ((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact),0))
```

`lean/refine/AspisHonestCausalTranscript.lean:121`

```lean
theorem query_entry :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds[31]? =
      some (.payload (tail 31),queryChallenge) ∧
    queryChallenge.1 = .queries (.ok (HonestQueryScan.queryPrefix 22))
```

Complete definitions and proof context:

```lean
import AspisHonestCausalSchedule

/-! Exact chosen challenges on the actual R33 transcript, not an independently
assigned list. The row-33 reader is executed on its preceding prefix. This
module makes no parsing or terminal acceptance claim. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCausalTranscript
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open HonestCausalSchedule
attribute [local instance] Classical.propDecidable

/-- Prefix extension preserves every completed entry, by symbolic induction. -/
theorem transcript_entry (pr : AspisR33.ProtocolR33) (b : Bytes) (oracle : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (hi : i < n) :
    let P := AspisR33.transcriptR33 pr b oracle pub pf i
    (AspisR33.transcriptR33 pr b oracle pub pf n).rounds[i]? =
      some (pr.msg b pf i P,(eval oracle (pr.samp i P (pr.msg b pf i P)).toProgram).2) := by
  dsimp only
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · change ((_ ++ [_])[i]?) = _
      rw [List.getElem?_append_left (by rw [AspisR33.transcript_length]; exact h)]
      exact ih h
    · have he : i = n := by omega
      subst i
      change ((_ ++ [_])[n]?) = _
      rw [List.getElem?_append_right (by rw [AspisR33.transcript_length])]
      simp only [AspisR33.transcript_length,Nat.sub_self,List.getElem?_cons_zero]

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message)

abbrev transcript (n : Nat) : LiteralTranscript.Prefix :=
  AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub
    (proof p root c1 c2 v tail) n

abbrev message (i : Nat) : LiteralTranscript.Message :=
  (AspisR33.protocolR33 D E).msg stored (proof p root c1 c2 v tail) i
    (transcript D E stored pub p root c1 c2 v tail i)

theorem sampler_challenge (i : Nat) (hi : i < 40) :
    (eval H (LiteralByteSampler.samp i
      (transcript D E stored pub p root c1 c2 v tail i)
      (message D E stored pub p root c1 c2 v tail i)).toProgram).2 = challenge pub i := by
  by_cases h0 : i = 0
  · subst i
    rw [message, AspisR33.message_off33 D E stored _ 0 _ (by omega), proof_zero,
      HonestOracleSchedule.initial_literal]
    rfl
  · obtain ⟨m,hm⟩ : ∃ m, LiteralTranscript.erase
        (message D E stored pub p root c1 c2 v tail i) = .payload m := by
      by_cases h33 : i = 33
      · subst i
        rw [message, AspisR33.message_33]
        obtain ⟨m,hm⟩ := derived_payload stored
          (transcript D E stored pub p root c1 c2 v tail 33)
        exact ⟨m,congrArg LiteralTranscript.erase hm⟩
      · rw [message, AspisR33.message_off33 D E stored _ i _ h33]
        exact proof_payload p root c1 c2 v tail i h0
    exact payload_challenge pub i hi h0 _ (AspisR33.transcript_statement ..) _ m hm

/-- Every reached entry, including chi at 1, eta at 14 and the causal
row-33 message, with its actual continuation state. -/
theorem entry (n i : Nat) (hin : i < n) (hi : i < 40) :
    (transcript D E stored pub p root c1 c2 v tail n).rounds[i]? =
      some (message D E stored pub p root c1 c2 v tail i, challenge pub i) := by
  have h := transcript_entry (AspisR33.protocolR33 D E) stored H pub
    (proof p root c1 c2 v tail) n i hin
  dsimp only at h
  rw [show (eval H ((AspisR33.protocolR33 D E).samp i
    (transcript D E stored pub p root c1 c2 v tail i)
    (message D E stored pub p root c1 c2 v tail i)).toProgram).2 = challenge pub i from
    sampler_challenge D E stored pub p root c1 c2 v tail i hi] at h
  exact h

/-- The operational runner binds the samplers in chronological order and
returns this same mathematical forty-row transcript. No future oracle
answer is used to construct an earlier message. -/
theorem program_result :
    (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
      (proof p root c1 c2 v tail) 40 0 ⟨pub,[]⟩)).2 =
      transcript D E stored pub p root c1 c2 v tail 40 := by
  exact congrArg Prod.snd (AspisR33.rows_eval (AspisR33.protocolR33 D E) stored H pub
    (proof p root c1 c2 v tail) 40 0)

/-- Finite chronological transcript description; no 40-step kernel replay. -/
theorem forty_rows :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds =
      List.ofFn (fun i : Fin 40 =>
        (message D E stored pub p root c1 c2 v tail i.val, challenge pub i.val)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 40
  · rw [entry D E stored pub p root c1 c2 v tail 40 i hi hi,
      List.getElem?_ofFn]
    simp only [hi, dite_eq_left]
  · rw [List.getElem?_eq_none (by rw [AspisR33.transcript_length]; omega),
      List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]

/-- All first-25 selected semantic values, including chi/theta/mu/eta,
are zero on the reached prefixes, with their actual zero continuations. -/
theorem semantic_entry (i : Fin 25) :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds[i.val]? =
      some (HonestSemanticReader.rowMessage p root c1 c2 i,
        ((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact),0)) := by
  have hi := i.isLt
  rw [entry D E stored pub p root c1 c2 v tail 40 i.val (by omega) (by omega)]
  rw [message, AspisR33.message_off33 D E stored _ i.val _ (by omega)]
  simp only [proof, dite_eq_left hi, Fin.eta]
  simp only [challenge, ite_eq_right (by omega : i.val ≠ 26),
    ite_eq_right (by omega : i.val ≠ 31), ite_eq_right (by omega : i.val ≠ 27)]

/-- The actual sampled query vector at the completed transcript. -/
theorem query_entry :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds[31]? =
      some (.payload (tail 31),queryChallenge) ∧
    queryChallenge.1 = .queries (.ok (HonestQueryScan.queryPrefix 22)) := by
  constructor
  · rw [entry D E stored pub p root c1 c2 v tail 40 31 (by omega) (by omega)]
    rw [message, AspisR33.message_off33 D E stored _ 31 _ (by omega)]
    simp only [proof, dite_eq_right (by omega : ¬ (31 < 25)),
      ite_eq_right (by omega : (31:Nat) ≠ 30)]
    rfl
  · exact query_value ⟨pub,[]⟩ (tail 31)

#print axioms transcript_entry
#print axioms sampler_challenge
#print axioms entry
#print axioms program_result
#print axioms forty_rows
#print axioms semantic_entry
#print axioms query_entry
end AspisRefine.HonestCausalTranscript

```

## AspisHonestCertificate

Source SHA256 `11ea176f61dad5f575240fc0dad3e77ed3871548dd7bf93a52c6fbc846932c3b`; clean attempt `P1-PARSE-r30-certificate-2`.

`lean/refine/AspisHonestCertificate.lean:22`

```lean
theorem certificate_length (pairs : Fin 6 → Pair) : (certificate pairs).length = 384
```

`lean/refine/AspisHonestCertificate.lean:31`

```lean
theorem fixed_bytes (pairs : Fin 6 → Pair) : List.ofFn (fixed pairs) = certificate pairs
```

`lean/refine/AspisHonestCertificate.lean:37`

```lean
theorem read (pairs : Fin 6 → Pair) (front : Bytes) (hf : front.length = 55431) (i : Fin 6) :
    slice (front ++ certificate pairs) (AspisOneTx.certificateStart+64*i.val) 64 = payload pairs i
```

`lean/refine/AspisHonestCertificate.lean:52`

```lean
theorem tail_decode (pairs : Fin 6 → Pair) (rest : Nat → SelectedTranscriptParams.Message) (i : Fin 6) :
    AspisOneTx.decodePairS (.payload (tail pairs rest (34+i.val))) = some (pairs i)
```

`lean/refine/AspisHonestCertificate.lean:58`

```lean
theorem framed_payload (a b : AspisWideTower.WideExact) :
    (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload a b)
      (AspisR33.claimsPayload_length a b)).val = framed (AspisR33.claimsPayload a b)
```

`lean/refine/AspisHonestCertificate.lean:66`

```lean
theorem aligned (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (front : Bytes) (hf : front.length = 55431) (pub : LiteralTranscript.Public)
    (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word) (v : LiteralTranscript.VWord)
    (pairs : Fin 6 → Pair) (rest : Nat → SelectedTranscriptParams.Message) (semantic : List Bytes) :
    let stored
```

`lean/refine/AspisHonestCertificate.lean:90`

```lean
theorem derived_decode (stored : Bytes) (P : LiteralTranscript.Prefix) :
    AspisOneTx.decodePairS (AspisR33.derived33 stored P) =
      some ((AspisR33.read33 stored P).getD (0,0))
```

Complete definitions and proof context:

```lean
import AspisHonestCausalOracle
import AspisHonestStoredProof

/-! Canonical serialization/readback and causal alignment of the six final
certificate rows. The row-33 reader's fallback is retained explicitly; no
successful read or final arithmetic equation is assumed here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCertificate
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

abbrev Pair := AspisWideTower.WideExact × AspisWideTower.WideExact

def payload (pairs : Fin 6 → Pair) (i : Fin 6) : Bytes :=
  AspisR33.claimsPayload (pairs i).1 (pairs i).2

def certificate (pairs : Fin 6 → Pair) : Bytes := (List.ofFn (payload pairs)).flatten

theorem certificate_length (pairs : Fin 6 → Pair) : (certificate pairs).length = 384 := by
  simp only [certificate, List.length_flatten, List.map_ofFn, Function.comp_def,
    payload, AspisR33.claimsPayload_length]
  simp

/-- A fixed-width view accepted by the full stored-proof constructor. -/
def fixed (pairs : Fin 6 → Pair) : Fin 384 → Fin 256 := fun i =>
  (certificate pairs)[i.val]'(by rw [certificate_length]; exact i.isLt)

theorem fixed_bytes (pairs : Fin 6 → Pair) : List.ofFn (fixed pairs) = certificate pairs := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, certificate_length]
  · intro i hi hj
    simp only [List.getElem_ofFn, fixed]

theorem read (pairs : Fin 6 → Pair) (front : Bytes) (hf : front.length = 55431) (i : Fin 6) :
    slice (front ++ certificate pairs) (AspisOneTx.certificateStart+64*i.val) 64 = payload pairs i := by
  rw [AspisOneTx.certificateStart_eq, ← hf]
  simp only [slice, ← List.drop_drop, List.drop_left]
  simpa only [List.append_nil, slice, certificate, Nat.mul_comm] using
    HonestStoredSlices.ofFn_chunk (payload pairs) 64
      (fun j => AspisR33.claimsPayload_length ..) i []

def tail (pairs : Fin 6 → Pair) (rest : Nat → SelectedTranscriptParams.Message)
    (i : Nat) : SelectedTranscriptParams.Message :=
  if h : 34 ≤ i ∧ i < 40 then
    AspisRows40.Protocol.finalMessage (payload pairs ⟨i-34,by omega⟩)
      (AspisR33.claimsPayload_length ..)
  else rest i

theorem tail_decode (pairs : Fin 6 → Pair) (rest : Nat → SelectedTranscriptParams.Message) (i : Fin 6) :
    AspisOneTx.decodePairS (.payload (tail pairs rest (34+i.val))) = some (pairs i) := by
  have hi := i.isLt
  simp only [tail, dite_eq_left (by omega : 34 ≤ 34+i.val ∧ 34+i.val < 40), Nat.add_sub_cancel_left]
  exact AspisR33.decodePairS_claimsMessage ..

theorem framed_payload (a b : AspisWideTower.WideExact) :
    (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload a b)
      (AspisR33.claimsPayload_length a b)).val = framed (AspisR33.claimsPayload a b) := by
  rw [framed, AspisR33.claimsPayload_length]
  rfl

/-- Actual certificate frames at rows 34--39 of the same forty-row run.
Only the physical prefix length is a premise of this layout helper. -/
theorem aligned (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (front : Bytes) (hf : front.length = 55431) (pub : LiteralTranscript.Public)
    (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word) (v : LiteralTranscript.VWord)
    (pairs : Fin 6 → Pair) (rest : Nat → SelectedTranscriptParams.Message) (semantic : List Bytes) :
    let stored := front ++ certificate pairs
    AspisOneTx.AlignedCert ⟨stored,semantic⟩ (LiteralTranscript.erasePrefix
      (transcript D E stored pub p root c1 c2 v (tail pairs rest) 40)) := by
  dsimp only
  intro b hb
  let i : Fin 6 := ⟨b,hb⟩
  have he := entry D E (front ++ certificate pairs) pub p root c1 c2 v (tail pairs rest)
    40 (34+b) (by omega) (by omega)
  rw [message,AspisR33.message_off33 D E _ _ (34+b) _ (by omega)] at he
  simp only [proof, dite_eq_right (by omega : ¬ (34+b < 25)),
    ite_eq_right (by omega : 34+b ≠ 30)] at he
  refine ⟨tail pairs rest (34+b),challenge pub (34+b),?_,?_⟩
  · simp only [LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some,LiteralTranscript.erase]
  · rw [read pairs front hf i]
    simp only [tail,dite_eq_left (by omega : 34 ≤ 34+b ∧ 34+b < 40),Nat.add_sub_cancel_left]
    exact framed_payload ..

/-- Row 33 is always a canonical pair. Reader failure gives the actual zero
fallback; it is not disguised as successful readback. -/
theorem derived_decode (stored : Bytes) (P : LiteralTranscript.Prefix) :
    AspisOneTx.decodePairS (AspisR33.derived33 stored P) =
      some ((AspisR33.read33 stored P).getD (0,0)) := by
  unfold AspisR33.derived33
  cases h : AspisR33.read33 stored P with
  | none => exact AspisR33.decodePairS_claimsMessage 0 0
  | some pair => exact AspisR33.decodePairS_claimsMessage pair.1 pair.2

#print axioms certificate_length
#print axioms fixed_bytes
#print axioms read
#print axioms tail_decode
#print axioms framed_payload
#print axioms aligned
#print axioms derived_decode
end AspisRefine.HonestCertificate

```

## AspisHonestEncodingCanonical

Source SHA256 `a7e7a86798d7d808f8aa426513beee7af707aedf7ddf352f14c8b1a75cbb047e`; clean attempt `P1-PARSE-r30-canonical-2`.

`lean/refine/AspisHonestEncodingCanonical.lean:12`

```lean
theorem append (a b : Bytes) (ha : canonical a) (hb : canonical b) : canonical (a ++ b)
```

`lean/refine/AspisHonestEncodingCanonical.lean:30`

```lean
theorem flatMap {α : Type} (encode : α → Bytes) (hc : ∀ x, canonical (encode x))
    (xs : List α) : canonical (xs.flatMap encode)
```

`lean/refine/AspisHonestEncodingCanonical.lean:36`

```lean
theorem m31 (x : ExactLeafFieldCodec.M31Exact) : canonical (ExactLeafFieldCodec.encodeM31 x)
```

`lean/refine/AspisHonestEncodingCanonical.lean:49`

```lean
theorem qm31 (x : ExactLeafFieldCodec.QM31Exact) : canonical (ExactLeafFieldCodec.encodeQM31 x)
```

`lean/refine/AspisHonestEncodingCanonical.lean:53`

```lean
theorem wide (x : AspisWideTower.WideExact) : canonical (encodeWide x)
```

`lean/refine/AspisHonestEncodingCanonical.lean:58`

```lean
theorem c1 (x : C1) : canonical (encodeC1 x)
```

`lean/refine/AspisHonestEncodingCanonical.lean:63`

```lean
theorem c2 (x : C2) : canonical (encodeC2 x)
```

`lean/refine/AspisHonestEncodingCanonical.lean:68`

```lean
theorem folded (x : Folded) : canonical (encodeFolded x)
```

`lean/refine/AspisHonestEncodingCanonical.lean:70`

```lean
theorem packed (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded)
    (s : Nat → Nat → AspisV8R19.SourceDuplexStep.State) (pos : Fin 22) :
    openingCanonical (HonestPackedOpenings.block c1 c2 v s pos)
```

Complete definitions and proof context:

```lean
import AspisHonestCompactValues
import AspisHonestPackedOpenings

/-! Canonicality of typed encodings, by symbolic concatenation and fixed-width
codec identities. No concrete field array or packed opening is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestEncodingCanonical
open AspisV8R19.DuplexFrames AspisR1 AspisR1.OraclePortCompactDraft
open RetainedFieldByteCodec ExactLeafFieldCodec MixedLeafEncoding FoldedLeafCodec

theorem append (a b : Bytes) (ha : canonical a) (hb : canonical b) : canonical (a ++ b) := by
  have ha0 := ha.1
  have hb0 := hb.1
  refine ⟨by rw [List.length_append, Nat.add_mod, ha0, hb0],?_⟩
  intro j hj
  have hjb : j < (a.length+b.length)/4 := by simpa only [List.length_append, List.mem_range] using hj
  have da : 4*(a.length/4) = a.length := by omega
  have db : 4*(b.length/4) = b.length := by omega
  by_cases h : j < a.length/4
  · rw [HonestStoredSlices.before_suffix a b (4*j) 4 (by omega)]
    exact ha.2 j (List.mem_range.mpr h)
  · have he : 4*j = a.length + 4*(j-a.length/4) := by omega
    have ht : slice (a++b) (4*j) 4 = slice b (4*(j-a.length/4)) 4 := by
      rw [he, slice, ← List.drop_drop, List.drop_left]
      rfl
    rw [ht]
    exact hb.2 _ (List.mem_range.mpr (by omega))

theorem flatMap {α : Type} (encode : α → Bytes) (hc : ∀ x, canonical (encode x))
    (xs : List α) : canonical (xs.flatMap encode) := by
  induction xs with
  | nil => simp [canonical]
  | cons x xs ih => exact append _ _ (hc x) ih

theorem m31 (x : ExactLeafFieldCodec.M31Exact) : canonical (ExactLeafFieldCodec.encodeM31 x) := by
  have hl := ExactLeafFieldCodec.encodeM31_length x
  refine ⟨by rw [hl],?_⟩
  intro j hj
  have hz : j = 0 := by have h := List.mem_range.mp hj; rw [hl] at h; omega
  subst j
  simp only [Nat.mul_zero, slice, List.drop_zero, ← hl, List.take_length]
  unfold ExactLeafFieldCodec.encodeM31 ListFieldCodec.encodeM31Bytes
  rw [Parser.codec_little_word]
  change (decodeWordLE (encodeWordLE (m31AsRawWord _))).val < _
  rw [decodeWordLE_encodeWordLE]
  exact (RetainedExactLimbCodec.m31ResidueEquiv.symm x).isLt

theorem qm31 (x : ExactLeafFieldCodec.QM31Exact) : canonical (ExactLeafFieldCodec.encodeQM31 x) := by
  apply (Parser.codec_qm31_canonical _ (ExactLeafFieldCodec.encodeQM31_length x)).mp
  exact ⟨_,ListFieldCodec.decodeQM31Bytes_encode _⟩

theorem wide (x : AspisWideTower.WideExact) : canonical (encodeWide x) := by
  unfold encodeWide StrictWideByteCodec.encodeWideLE
  rw [List.ofFn_fin_append]
  exact append _ _ (qm31 _) (qm31 _)

theorem c1 (x : C1) : canonical (encodeC1 x) := by
  apply flatMap
  intro slot
  exact append _ _ (flatMap _ m31 _) (qm31 _)

theorem c2 (x : C2) : canonical (encodeC2 x) := by
  apply flatMap
  intro slot
  exact flatMap _ qm31 _

theorem folded (x : Folded) : canonical (encodeFolded x) := flatMap _ wide _

theorem packed (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded)
    (s : Nat → Nat → AspisV8R19.SourceDuplexStep.State) (pos : Fin 22) :
    openingCanonical (HonestPackedOpenings.block c1 c2 v s pos) := by
  have h := HonestPackedOpenings.block_parts c1 c2 v s pos
  have hb : (HonestPackedOpenings.block c1 c2 v s pos).take 608 =
      encodeC1 (c1 (4*pos.val)) ++ encodeC2 (c2 (4*pos.val)) := by
    simp [HonestPackedOpenings.block, List.append_assoc, List.take_append,
      encodeC1_length, encodeC2_length]
  exact ⟨hb ▸ append _ _ (HonestEncodingCanonical.c1 _) (HonestEncodingCanonical.c2 _),
    h.2.2.2.2.1 ▸ folded _⟩

#print axioms append
#print axioms flatMap
#print axioms m31
#print axioms qm31
#print axioms wide
#print axioms c1
#print axioms c2
#print axioms folded
#print axioms packed
end AspisRefine.HonestEncodingCanonical

```

## AspisHonestStoredAlignment

Source SHA256 `8a5857f22dfe0d0c919a307e506ba9396d4c91be65ee8081e02343333598546b`; clean attempt `P1-PARSE-r30-alignment-8`.

`lean/refine/AspisHonestStoredAlignment.lean:21`

```lean
theorem semantic_erasure (p : SemanticPrefixCodec.Full) (r0 : State)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word)
    (i : Fin 25) (h0 : i.val ≠ 0) :
    LiteralTranscript.erase (HonestSemanticReader.rowMessage p r0 word1 word2 i) =
      .payload (HonestSemanticReader.rowBytes i (p i))
```

`lean/refine/AspisHonestStoredAlignment.lean:31`

```lean
theorem aligned_core (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (oracle : Bytes → State) (stored : Bytes) (parsed : Parsed) (p : SemanticPrefixCodec.Full) (r0 : State)
    (d : HonestSpend.Data) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)
    (pairs : Fin 6 → HonestCertificate.Pair) (n : Nat) (hn : n = 33)
    (bounds : ∀ i, 0 < i → i < 33 → (rowBytes parsed i).length ≤ SelectedTranscriptParams.D)
    (root : bytes r0 = root0 parsed) (tag : parsed.wire[8]? = some 2)
    (rows : ∀ i : Fin 25, rowBytes parsed i.val = SemanticRecordCodec.encode (p i)) :
    Aligned parsed (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored oracle (HonestPublic.protocolPublic d)
        (proof p r0 word1 word2 wordV (HonestCertificate.tail pairs (rowTail parsed))) n))
```

`lean/refine/AspisHonestStoredAlignment.lean:83`

```lean
theorem erased_take (pr : AspisR33.ProtocolR33) (stored : Bytes) (oracle : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n k : Nat) :
    (⟨(LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf (n+k))).statement,
      (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf (n+k))).rounds.take n⟩ :
      RawCutTranscriptRun.ErasedPrefix) =
      LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf n)
```

`lean/refine/AspisHonestStoredAlignment.lean:103`

```lean
theorem physical :
    slice (w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) 16 32 = bytes r0 ∧
    (w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs)[8]? = some 2
```

`lean/refine/AspisHonestStoredAlignment.lean:110`

```lean
theorem semantic_row (i : Fin 25) :
    rowBytes (result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) i.val =
      SemanticRecordCodec.encode (p i)
```

`lean/refine/AspisHonestStoredAlignment.lean:121`

```lean
theorem aligned (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord) :
    let stored
```

`lean/refine/AspisHonestStoredAlignment.lean:139`

```lean
theorem reached (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord) :
    let stored
```

Complete definitions and proof context:

```lean
import AspisHonestStoredRun
import AspisJoinParserBounds
import AspisHonestPublic

/-! First-33 stored byte alignment of the constructed run. Bounds and public
validity are proved from the constructed wire and spend, not target premises.
The restored opening words and semantic endpoint remain separate joins. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredAlignment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft SemanticCoefficientCodec
open MixedLeafEncoding FoldedLeafCodec HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

def rowTail (result : Parsed) (i : Nat) : SelectedTranscriptParams.Message :=
  Messages.bounded (rowBytes result i)

/-- The initial semantic messages erase to their actual serialized row bytes. -/
theorem semantic_erasure (p : SemanticPrefixCodec.Full) (r0 : State)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word)
    (i : Fin 25) (h0 : i.val ≠ 0) :
    LiteralTranscript.erase (HonestSemanticReader.rowMessage p r0 word1 word2 i) =
      .payload (HonestSemanticReader.rowBytes i (p i)) := by
  simp only [HonestSemanticReader.rowMessage,HonestSemanticReader.message,ite_eq_right h0]
  split <;> rfl

/-- Generic alignment helper. Its layout/size premises are discharged below
from the full constructed parser result; none asserts alignment or a check. -/
theorem aligned_core (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (oracle : Bytes → State) (stored : Bytes) (parsed : Parsed) (p : SemanticPrefixCodec.Full) (r0 : State)
    (d : HonestSpend.Data) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)
    (pairs : Fin 6 → HonestCertificate.Pair) (n : Nat) (hn : n = 33)
    (bounds : ∀ i, 0 < i → i < 33 → (rowBytes parsed i).length ≤ SelectedTranscriptParams.D)
    (root : bytes r0 = root0 parsed) (tag : parsed.wire[8]? = some 2)
    (rows : ∀ i : Fin 25, rowBytes parsed i.val = SemanticRecordCodec.encode (p i)) :
    Aligned parsed (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored oracle (HonestPublic.protocolPublic d)
        (proof p r0 word1 word2 wordV (HonestCertificate.tail pairs (rowTail parsed))) n)) := by
  let pub := HonestPublic.protocolPublic d
  let rest := rowTail parsed
  let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs rest)
  generalize hP : AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored oracle pub pf n = P
  have hs := AspisR33.transcript_statement (AspisR33.protocolR33 D E) stored oracle pub pf n
  rw [hP] at hs
  have hl := AspisR33.transcript_length (AspisR33.protocolR33 D E) stored oracle pub pf n
  rw [hP] at hl
  have entries (i : Nat) (hi : i < 33) : ∃ c, P.rounds[i]? = some (pf i,c) := by
    have he := transcript_entry (AspisR33.protocolR33 D E) stored oracle pub pf n i (by omega)
    dsimp only at he
    rw [hP,AspisR33.message_off33 D E stored pf i _ (by omega)] at he
    exact ⟨_,he⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · change P.statement.tag = parsed.wire[8]?.getD 0
    rw [hs,tag]
    exact HonestPublic.protocolPublic_tag d
  · change ∃ decoded, SemanticPublicWire.parsePublic P.statement.pubBytes = some decoded
    rw [hs]
    exact ⟨_,HonestPublic.parse_bytes d⟩
  · simpa only [LiteralTranscript.erasePrefix,List.length_map] using hl.trans hn
  · obtain ⟨c,he⟩ := entries 0 (by omega)
    rw [show pf 0 = .initial r0 word1 from proof_zero ..] at he
    refine ⟨r0,c,?_,root⟩
    simp only [LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some,LiteralTranscript.erase]
  · intro i lo hi
    obtain ⟨c,he⟩ := entries i hi
    by_cases h25 : i < 25
    · have hm := semantic_erasure p r0 word1 word2 ⟨i,h25⟩ (by exact Nat.ne_of_gt lo)
      have hb := rows ⟨i,h25⟩
      refine ⟨HonestSemanticReader.rowBytes ⟨i,h25⟩ (p ⟨i,h25⟩),c,?_,hb.symm⟩
      simp only [LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some,pf,proof,dite_eq_left h25,hm]
    · have hb : (rowBytes parsed i).length ≤ SelectedTranscriptParams.D := bounds i lo hi
      have hm : (rest i).val = rowBytes parsed i := Messages.bounded_exact _ hb
      refine ⟨rest i,c,?_,hm⟩
      simp only [LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some,pf,proof,dite_eq_right h25]
      simp only [HonestCertificate.tail,dite_eq_right (by omega : ¬ (34 ≤ i ∧ i < 40))]
      split <;> rfl


/-- Erased prefix transport with symbolic row counts. -/
theorem erased_take (pr : AspisR33.ProtocolR33) (stored : Bytes) (oracle : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n k : Nat) :
    (⟨(LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf (n+k))).statement,
      (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf (n+k))).rounds.take n⟩ :
      RawCutTranscriptRun.ErasedPrefix) =
      LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf n) := by
  simp only [LiteralTranscript.erasePrefix,AspisR33.transcript_statement,← List.map_take]
  rw [AspisR33.transcript_take]

variable (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev w := HonestStoredRun.stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
abbrev result := HonestStoredRun.parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs

include r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs in
 theorem physical :
    slice (w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) 16 32 = bytes r0 ∧
    (w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs)[8]? = some 2 := by
  simp [w,HonestStoredRun.stored,HonestStoredRun.preCertificate,HonestStoredProof.front,
    HonestStoredProof.header, AspisOneTx.summedMagic, slice,List.append_assoc,List.drop_append,
    List.take_append,bytes_length,-List.ofFn_succ]

theorem semantic_row (i : Fin 25) :
    rowBytes (result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) i.val =
      SemanticRecordCodec.encode (p i) := by
  have hl : (SemanticPrefixCodec.encodeFull p).length = 25 := by
    simp [SemanticPrefixCodec.encodeFull, SemanticPrefixCodec.entriesOf]
  simp only [rowBytes,ite_eq_left (by have := i.isLt; omega : i.val < 27),result,
    HonestStoredRun.parsed]
  rw [List.getElem?_append_left (by rw [hl]; exact i.isLt)]
  simp only [SemanticPrefixCodec.encodeFull,SemanticPrefixCodec.entriesOf,List.map_ofFn,
    Function.comp_def,SemanticPrefixCodec.encodeEntry,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem aligned (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord) :
    let stored := w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let parsed := result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs (rowTail parsed))
    Aligned parsed (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H (HonestPublic.protocolPublic d) pf 33)) := by
  apply aligned_core D E H _ _ p r0 d word1 word2 wordV pairs 33 rfl
  · have h := Messages.parsed_row_bounds _ _
      (HonestStoredRun.stored_parse r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs)
    exact h
  · exact (physical r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs).1.symm
  · exact (physical r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs).2
  · exact semantic_row r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs

/-- Full parser and both byte-alignment stages succeed on the same causal
forty-row run. The source-input reader and terminal equations remain open. -/
theorem reached (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord) :
    let stored := w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let parsed := result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs (rowTail parsed))
    AspisOneTx.parseReachedS stored (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H (HonestPublic.protocolPublic d) pf 40)) =
      some parsed := by
  dsimp only
  let stored := w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
  let parsed := result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
  let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs (rowTail parsed))
  let pub := HonestPublic.protocolPublic d
  have hp : AspisOneTx.parseSummed stored = some parsed := HonestStoredRun.stored_parse ..
  have ha : Aligned parsed (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40))) := by
    rw [show AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40)) =
      LiteralTranscript.erasePrefix
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 33) from
          erased_take (AspisR33.protocolR33 D E) stored H pub pf 33 7]
    exact aligned r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs D E d word1 word2 wordV
  have hc : AspisOneTx.AlignedCert parsed (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40)) :=
    HonestCertificate.aligned D E _ (HonestStoredRun.preCertificate_length ..)
      pub p r0 word1 word2 wordV pairs (rowTail parsed) _
  change AspisOneTx.parseReachedS stored (LiteralTranscript.erasePrefix
    (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40)) = some parsed
  rw [AspisOneTx.parseReachedS,hp]
  exact ite_eq_left (And.intro ha hc)

#print axioms reached
#print axioms erased_take
#print axioms aligned_core
#print axioms semantic_erasure
#print axioms physical
#print axioms semantic_row
#print axioms aligned
end AspisRefine.HonestStoredAlignment

```

## AspisHonestStoredProof

Source SHA256 `bdc178d8ee591577a6b7f46b7a4ad6fa7e45f487d4040369aa524f7e07529044`; clean attempt `P1-PARSE-r30-stored-4`.

`lean/refine/AspisHonestStoredProof.lean:19`

```lean
theorem header_length : header.length = 16
```

`lean/refine/AspisHonestStoredProof.lean:24`

```lean
theorem wides_length {n : Nat} (x : Fin n → AspisWideTower.WideExact) :
    (wides x).length = 32*n
```

`lean/refine/AspisHonestStoredProof.lean:28`

```lean
theorem wides_canonical {n : Nat} (x : Fin n → AspisWideTower.WideExact) :
    canonical (wides x)
```

`lean/refine/AspisHonestStoredProof.lean:36`

```lean
theorem front_length (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact) :
    (front r0 r2 p a b y1 inactive polys).length = 10055
```

`lean/refine/AspisHonestStoredProof.lean:44`

```lean
theorem front_read (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (extra : Bytes) :
    let f
```

`lean/refine/AspisHonestStoredProof.lean:63`

```lean
theorem length (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (cert : Fin 384 → Fin 256) :
    (wire (front r0 r2 p a b y1 inactive polys) c1 c2 v s n0 n1 n2 cert).length = 55815
```

`lean/refine/AspisHonestStoredProof.lean:75`

```lean
theorem parsed (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (cert : Fin 384 → Fin 256) :
    let w
```

Complete definitions and proof context:

```lean
import AspisHonestEncodingCanonical
import AspisHonestCompactReadback
import AspisHonestAuthenticationJoin

/-! Full 55815-byte stored proof assembly and forward parseSummed readback.
All field regions have typed canonical encodings. Node slots and certificate
are fixed-width data; authentication and certificate equations are separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredProof
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisR1.OraclePortCompactDraft
open SemanticCoefficientCodec HonestCompactValues HonestCompactAssembly
open MixedLeafEncoding FoldedLeafCodec
attribute [local instance] Classical.propDecidable

def header : Bytes := AspisOneTx.summedMagic ++ [2] ++ List.replicate 7 0

theorem header_length : header.length = 16 := rfl

def wides {n : Nat} (x : Fin n → AspisWideTower.WideExact) : Bytes :=
  FixedWidthDecoder.encode encodeWide x

theorem wides_length {n : Nat} (x : Fin n → AspisWideTower.WideExact) :
    (wides x).length = 32*n := by
  simp [wides, FixedWidthDecoder.encode, List.length_flatMap, encodeWide_length, Function.comp_def, Nat.mul_comm]

theorem wides_canonical {n : Nat} (x : Fin n → AspisWideTower.WideExact) :
    canonical (wides x) := HonestEncodingCanonical.flatMap _ HonestEncodingCanonical.wide _

def front (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact) : Bytes :=
  header ++ bytes r0 ++ storedSemantic p a b ++ compactValues y1 ++ wides inactive ++ bytes r2 ++ wides polys

theorem front_length (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact) :
    (front r0 r2 p a b y1 inactive polys).length = 10055 := by
  simp only [front, List.length_append, header_length, bytes_length,
    HonestCompactReadback.storedSemantic_length, compactValues_length, wides_length]

/-- Slice all parser-checked pre-opening regions without inspecting values. -/
theorem front_read (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (extra : Bytes) :
    let f := front r0 r2 p a b y1 inactive polys ++ extra
    slice f 48 6983 = storedSemantic p a b ∧
    slice f 7031 464 = compactValues y1 ∧
    slice f 7495 256 = wides inactive ∧
    slice f 7783 2272 = wides polys := by
  simp [front, slice, List.append_assoc, List.drop_append, List.take_append,
    header_length, bytes_length, HonestCompactReadback.storedSemantic_length,
    compactValues_length, wides_length, -List.ofFn_succ]

def wire (f : Bytes) (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256)
    (n2 : Fin (32*254) → Fin 256) (cert : Fin 384 → Fin 256) : Bytes :=
  HonestMergedWire.wire f (HonestPackedOpenings.region c1 c2 v s)
    (List.ofFn n0) (List.ofFn n1) (List.ofFn n2) (List.ofFn cert)

theorem length (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (cert : Fin 384 → Fin 256) :
    (wire (front r0 r2 p a b y1 inactive polys) c1 c2 v s n0 n1 n2 cert).length = 55815 := by
  have h := HonestAuthenticationJoin.wire_length _ _ _ _ _ (List.ofFn cert) (front_length r0 r2 p a b y1 inactive polys)
    (HonestPackedOpenings.region_length c1 c2 v s) (show (List.ofFn n0).length = _ from List.length_ofFn)
    (show (List.ofFn n1).length = _ from List.length_ofFn) (show (List.ofFn n2).length = _ from List.length_ofFn)
  simpa only [wire, List.length_ofFn, Nat.reduceAdd] using h

theorem parsed (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (cert : Fin 384 → Fin 256) :
    let w := wire (front r0 r2 p a b y1 inactive polys) c1 c2 v s n0 n1 n2 cert
    AspisOneTx.parseSummed w = some ⟨w, SemanticPrefixCodec.encodeFull p ++
      [HonestCompactRows.header 25 ++ FixedWidthDecoder.encode encodeLow a,
       HonestCompactRows.header 26 ++ FixedWidthDecoder.encode encodeLow b]⟩ := by
  dsimp only
  let f := front r0 r2 p a b y1 inactive polys
  let w := wire f c1 c2 v s n0 n1 n2 cert
  have hl : w.length = 55815 := length ..
  have hh : AspisOneTx.acceptsSummed w = true := by
    apply (AspisOneTx.acceptsSummed_iff w).mpr
    refine ⟨hl,?_,?_,?_⟩ <;>
      simp [w, wire, HonestMergedWire.wire, f, front, header, AspisOneTx.summedMagic,
        List.append_assoc, List.take_append, List.drop_append, -List.ofFn_succ]
  have slices := front_read r0 r2 p a b y1 inactive polys
    (HonestPackedOpenings.region c1 c2 v s ++
      (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2 ++ List.ofFn cert))
  have slices' : slice w 48 6983 = storedSemantic p a b ∧
      slice w 7031 464 = compactValues y1 ∧ slice w 7495 256 = wides inactive ∧
      slice w 7783 2272 = wides polys := by
    simpa only [w, wire, HonestMergedWire.wire, f, List.append_assoc] using slices
  have scanw : scan w := by
    refine ⟨slices'.2.1 ▸ compactValues_canonical y1,
      slices'.2.2.1 ▸ wides_canonical inactive, slices'.2.2.2 ▸ wides_canonical polys,?_⟩
    intro j hj
    have hj' : j < 22 := List.mem_range.mp hj
    have ho := HonestPackedOpenings.opening_read c1 c2 v s f
      (List.ofFn n0 ++ (List.ofFn n1 ++ (List.ofFn n2 ++ List.ofFn cert)))
      (front_length ..) [] ⟨j,hj'⟩
    have ho' : slice w (10055+j*832) 832 = HonestPackedOpenings.block c1 c2 v s ⟨j,hj'⟩ := by
      simpa only [w, wire, HonestMergedWire.wire, OraclePortSelectedDraft.opening, List.append_assoc] using ho
    rw [ho']
    exact HonestEncodingCanonical.packed c1 c2 v s _
  rw [AspisOneTx.parseSummed, hh]
  simp only [Bool.true_eq_false, ite_false]
  rw [ite_eq_right (not_not_intro scanw), slices'.1, storedSemantic_parse]
  rfl

#print axioms header_length
#print axioms wides_length
#print axioms wides_canonical
#print axioms front_length
#print axioms front_read
#print axioms length
#print axioms parsed
end AspisRefine.HonestStoredProof

```

## AspisHonestStoredRun

Source SHA256 `f96583f5a1c4ca27add79478d7ac31c362deac2bcf44834907b6ff20f66e7b29`; clean attempt `P1-PARSE-r30-run-3`.

`lean/refine/AspisHonestStoredRun.lean:28`

```lean
theorem preCertificate_length : (preCertificate r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2).length = 55431
```

`lean/refine/AspisHonestStoredRun.lean:41`

```lean
theorem stored_parse (pairs : Fin 6 → HonestCertificate.Pair) :
    AspisOneTx.parseSummed (stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) =
      some (parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs)
```

`lean/refine/AspisHonestStoredRun.lean:52`

```lean
theorem constructed (pairs : Fin 6 → HonestCertificate.Pair)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)
    (rest : Nat → SelectedTranscriptParams.Message)
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact) :
    let w
```

Complete definitions and proof context:

```lean
import AspisHonestCertificate
import AspisHonestCausalSemantic

/-! One stored wire, its forward Parsed result, and its actual causal forty-row
run under the chosen total oracle. This is a parser/transcript join; preCertificate
alignment, authentication on this assembled Parsed and terminal equations
remain distinct obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredRun
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft SemanticCoefficientCodec
open MixedLeafEncoding FoldedLeafCodec HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

variable (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)

def preCertificate : Bytes :=
  HonestStoredProof.front r0 r2 p a b y1 inactive polys ++
    HonestPackedOpenings.region c1 c2 v s ++
    (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2)

theorem preCertificate_length : (preCertificate r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2).length = 55431 := by
  simp only [preCertificate, List.length_append, HonestStoredProof.front_length,
    HonestPackedOpenings.region_length, List.length_ofFn]

def stored (pairs : Fin 6 → HonestCertificate.Pair) : Bytes :=
  preCertificate r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 ++ HonestCertificate.certificate pairs

def parsed (pairs : Fin 6 → HonestCertificate.Pair) : Parsed :=
  ⟨stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs,
    SemanticPrefixCodec.encodeFull p ++
      [HonestCompactRows.header 25 ++ FixedWidthDecoder.encode encodeLow a,
       HonestCompactRows.header 26 ++ FixedWidthDecoder.encode encodeLow b]⟩

theorem stored_parse (pairs : Fin 6 → HonestCertificate.Pair) :
    AspisOneTx.parseSummed (stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) =
      some (parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) := by
  have h := HonestStoredProof.parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2
    (HonestCertificate.fixed pairs)
  simpa only [HonestStoredProof.wire, HonestMergedWire.wire, HonestCertificate.fixed_bytes,
    stored, preCertificate, parsed, List.append_assoc] using h

/-- Independent typed data is enough to construct the whole operational run,
read its semantic preCertificate, align the serialized final certificate, and prove
shared-oracle consistency. No acceptance or successful row-33 read is claimed. -/
theorem constructed (pairs : Fin 6 → HonestCertificate.Pair)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)
    (rest : Nat → SelectedTranscriptParams.Message)
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact) :
    let w := stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let result := parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs rest)
    let P := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) w H pub pf 40
    AspisOneTx.parseSummed w = some result ∧
    P.rounds.length = 40 ∧
    LiteralSemanticPrefix.read eK 0 (P.rounds.take 25) =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK word2) p (fun _ => 0)) ∧
    AspisOneTx.AlignedCert result (LiteralTranscript.erasePrefix P) ∧
    (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) w pf 40 0 ⟨pub,[]⟩)).2 = P ∧
    (∀ q ∈ (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) w pf 40 0 ⟨pub,[]⟩)).1,
      q.2 = H q.1) := by
  dsimp only
  refine ⟨stored_parse ..,AspisR33.transcript_length ..,?_,?_,?_,?_⟩
  · exact HonestCausalSemantic.read ..
  · exact HonestCertificate.aligned D E _ (preCertificate_length ..) pub p r0 word1 word2 wordV pairs rest _
  · exact program_result ..
  · exact HonestCausalOracle.answers H _

#print axioms preCertificate_length
#print axioms stored_parse
#print axioms constructed
end AspisRefine.HonestStoredRun

```

## AspisHonestRound30Audit

Source SHA256 `58a73136c9918b8fde99a1e84b88171b6a24da32fe825012cb518febaac72ef0`; clean attempt `P1-PARSE-r30-audit-3`.

Complete definitions and proof context:

```lean
import AspisHonestCausalOracle
import AspisHonestCausalSchedule
import AspisHonestCausalSemantic
import AspisHonestCausalTranscript
import AspisHonestCertificate
import AspisHonestEncodingCanonical
import AspisHonestStoredAlignment
import AspisHonestStoredProof
import AspisHonestStoredRun

set_option pp.universes true
set_option pp.explicit false
set_option pp.fullNames true
set_option format.width 120

#check @AspisRefine.HonestCausalOracle.answers
#print axioms AspisRefine.HonestCausalOracle.answers
#check @AspisRefine.HonestCausalOracle.ordinary_trace
#print axioms AspisRefine.HonestCausalOracle.ordinary_trace
#check @AspisRefine.HonestCausalOracle.reached_address
#print axioms AspisRefine.HonestCausalOracle.reached_address
#check @AspisRefine.HonestCausalOracle.later_address
#print axioms AspisRefine.HonestCausalOracle.later_address
#check @AspisRefine.HonestCausalOracle.chronology
#print axioms AspisRefine.HonestCausalOracle.chronology
#check @AspisRefine.HonestCausalOracle.consistent
#print axioms AspisRefine.HonestCausalOracle.consistent
#check @AspisRefine.HonestCausalSchedule.proof_zero
#print axioms AspisRefine.HonestCausalSchedule.proof_zero
#check @AspisRefine.HonestCausalSchedule.proof_payload
#print axioms AspisRefine.HonestCausalSchedule.proof_payload
#check @AspisRefine.HonestCausalSchedule.derived_payload
#print axioms AspisRefine.HonestCausalSchedule.derived_payload
#check @AspisRefine.HonestCausalSchedule.query_literal
#print axioms AspisRefine.HonestCausalSchedule.query_literal
#check @AspisRefine.HonestCausalSchedule.query_value
#print axioms AspisRefine.HonestCausalSchedule.query_value
#check @AspisRefine.HonestCausalSchedule.payload_challenge
#print axioms AspisRefine.HonestCausalSchedule.payload_challenge
#check @AspisRefine.HonestCausalSemantic.prefix_rows
#print axioms AspisRefine.HonestCausalSemantic.prefix_rows
#check @AspisRefine.HonestCausalSemantic.read
#print axioms AspisRefine.HonestCausalSemantic.read
#check @AspisRefine.HonestCausalSemantic.selected_challenges_zero
#print axioms AspisRefine.HonestCausalSemantic.selected_challenges_zero
#check @AspisRefine.HonestCausalTranscript.transcript_entry
#print axioms AspisRefine.HonestCausalTranscript.transcript_entry
#check @AspisRefine.HonestCausalTranscript.sampler_challenge
#print axioms AspisRefine.HonestCausalTranscript.sampler_challenge
#check @AspisRefine.HonestCausalTranscript.entry
#print axioms AspisRefine.HonestCausalTranscript.entry
#check @AspisRefine.HonestCausalTranscript.program_result
#print axioms AspisRefine.HonestCausalTranscript.program_result
#check @AspisRefine.HonestCausalTranscript.forty_rows
#print axioms AspisRefine.HonestCausalTranscript.forty_rows
#check @AspisRefine.HonestCausalTranscript.semantic_entry
#print axioms AspisRefine.HonestCausalTranscript.semantic_entry
#check @AspisRefine.HonestCausalTranscript.query_entry
#print axioms AspisRefine.HonestCausalTranscript.query_entry
#check @AspisRefine.HonestCertificate.certificate_length
#print axioms AspisRefine.HonestCertificate.certificate_length
#check @AspisRefine.HonestCertificate.fixed_bytes
#print axioms AspisRefine.HonestCertificate.fixed_bytes
#check @AspisRefine.HonestCertificate.read
#print axioms AspisRefine.HonestCertificate.read
#check @AspisRefine.HonestCertificate.tail_decode
#print axioms AspisRefine.HonestCertificate.tail_decode
#check @AspisRefine.HonestCertificate.framed_payload
#print axioms AspisRefine.HonestCertificate.framed_payload
#check @AspisRefine.HonestCertificate.aligned
#print axioms AspisRefine.HonestCertificate.aligned
#check @AspisRefine.HonestCertificate.derived_decode
#print axioms AspisRefine.HonestCertificate.derived_decode
#check @AspisRefine.HonestEncodingCanonical.append
#print axioms AspisRefine.HonestEncodingCanonical.append
#check @AspisRefine.HonestEncodingCanonical.flatMap
#print axioms AspisRefine.HonestEncodingCanonical.flatMap
#check @AspisRefine.HonestEncodingCanonical.m31
#print axioms AspisRefine.HonestEncodingCanonical.m31
#check @AspisRefine.HonestEncodingCanonical.qm31
#print axioms AspisRefine.HonestEncodingCanonical.qm31
#check @AspisRefine.HonestEncodingCanonical.wide
#print axioms AspisRefine.HonestEncodingCanonical.wide
#check @AspisRefine.HonestEncodingCanonical.c1
#print axioms AspisRefine.HonestEncodingCanonical.c1
#check @AspisRefine.HonestEncodingCanonical.c2
#print axioms AspisRefine.HonestEncodingCanonical.c2
#check @AspisRefine.HonestEncodingCanonical.folded
#print axioms AspisRefine.HonestEncodingCanonical.folded
#check @AspisRefine.HonestEncodingCanonical.packed
#print axioms AspisRefine.HonestEncodingCanonical.packed
#check @AspisRefine.HonestStoredAlignment.semantic_erasure
#print axioms AspisRefine.HonestStoredAlignment.semantic_erasure
#check @AspisRefine.HonestStoredAlignment.aligned_core
#print axioms AspisRefine.HonestStoredAlignment.aligned_core
#check @AspisRefine.HonestStoredAlignment.erased_take
#print axioms AspisRefine.HonestStoredAlignment.erased_take
#check @AspisRefine.HonestStoredAlignment.semantic_row
#print axioms AspisRefine.HonestStoredAlignment.semantic_row
#check @AspisRefine.HonestStoredAlignment.aligned
#print axioms AspisRefine.HonestStoredAlignment.aligned
#check @AspisRefine.HonestStoredAlignment.reached
#print axioms AspisRefine.HonestStoredAlignment.reached
#check @AspisRefine.HonestStoredProof.header_length
#print axioms AspisRefine.HonestStoredProof.header_length
#check @AspisRefine.HonestStoredProof.wides_length
#print axioms AspisRefine.HonestStoredProof.wides_length
#check @AspisRefine.HonestStoredProof.wides_canonical
#print axioms AspisRefine.HonestStoredProof.wides_canonical
#check @AspisRefine.HonestStoredProof.front_length
#print axioms AspisRefine.HonestStoredProof.front_length
#check @AspisRefine.HonestStoredProof.front_read
#print axioms AspisRefine.HonestStoredProof.front_read
#check @AspisRefine.HonestStoredProof.length
#print axioms AspisRefine.HonestStoredProof.length
#check @AspisRefine.HonestStoredProof.parsed
#print axioms AspisRefine.HonestStoredProof.parsed
#check @AspisRefine.HonestStoredRun.preCertificate_length
#print axioms AspisRefine.HonestStoredRun.preCertificate_length
#check @AspisRefine.HonestStoredRun.stored_parse
#print axioms AspisRefine.HonestStoredRun.stored_parse
#check @AspisRefine.HonestStoredRun.constructed
#print axioms AspisRefine.HonestStoredRun.constructed
#check @AspisRefine.HonestStoredAlignment.physical
#print axioms AspisRefine.HonestStoredAlignment.physical

```

## Elaborated statements and final imported axioms audit

```text
@AspisRefine.HonestCausalOracle.answers : ∀ {I A O : Type} (oracle : I → A)
  (program : AspisV8R19.MemoizedProgramLaw.Program I A O) (q : Prod.{0, 0} I A),
  Membership.mem.{0, 0} (AspisV8R19.MemoizedProgramLaw.eval oracle program).1 q → Eq.{1} q.2 (oracle q.1)
'AspisRefine.HonestCausalOracle.answers' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestCausalOracle.ordinary_trace : ∀ (i : ℕ),
  LT.lt.{0} i 40 →
    Ne.{1} i 0 →
      Ne.{1} i 26 →
        Ne.{1} i 31 →
          ∀ (P : AspisR1.LiteralTranscript.Prefix) (m : AspisR1.LiteralTranscript.Message)
            (payload : AspisR1.SelectedTranscriptParams.Message),
            Eq.{1} (AspisR1.LiteralTranscript.erase m) (AspisR1.TranscriptView.Message.payload payload) →
              Eq.{1}
                (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
                    (AspisR1.LiteralByteSampler.samp i P m).toProgram).1
                (List.cons.{0}
                  (Prod.mk.{0, 0}
                    (AspisR1.UnifiedSampler.absorb AspisR1.SelectedTranscriptParams.params i
                        (AspisR1.LiteralTranscript.erasePrefix P) payload).toBytes
                    (AspisRefine.HonestOracle.absorbed (AspisR1.SelectedTranscriptParams.label i)))
                  (List.cons.{0} (Prod.mk.{0, 0} (AspisRefine.HonestCausalOracle.address i) 0)
                    (List.cons.{0}
                      (Prod.mk.{0, 0}
                        (AspisV8R19.DuplexFrames.advance
                          (AspisV8R19.SourceDuplexStep.bytes
                            (AspisRefine.HonestOracle.absorbed (AspisR1.SelectedTranscriptParams.label i))))
                        0)
                      List.nil.{0})))
'AspisRefine.HonestCausalOracle.ordinary_trace' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalOracle.reached_address : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message) (i : ℕ),
  LT.lt.{0} i 40 →
    Ne.{1} i 0 →
      Ne.{1} i 26 →
        Ne.{1} i 31 →
          Eq.{1}
            (GetElem?.getElem?.{0, 0, 0}
              (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
                  (AspisR1.LiteralByteSampler.samp i
                      (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail i)
                      (AspisRefine.HonestCausalTranscript.message D E stored pub p root c1 c2 v tail i)).toProgram).1
              1)
            (Option.some.{0} (Prod.mk.{0, 0} (AspisRefine.HonestCausalOracle.address i) 0))
'AspisRefine.HonestCausalOracle.reached_address' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalOracle.later_address : ∀ (i j : ℕ),
  LT.lt.{0} i 40 →
    LT.lt.{0} j 40 →
      Ne.{1} i 31 →
        Ne.{1} j 31 →
          LT.lt.{0} i j → Ne.{1} (AspisRefine.HonestCausalOracle.address i) (AspisRefine.HonestCausalOracle.address j)
'AspisRefine.HonestCausalOracle.later_address' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestCausalOracle.chronology : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
        (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored (AspisRefine.HonestCausalSchedule.proof p root c1 c2 v tail)
          40 0 { statement := pub, rounds := List.nil.{0} })).1
    (List.flatten.{0}
      (List.map.{0, 0}
        (fun i =>
          (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
              (AspisR1.LiteralByteSampler.samp i
                  (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail i)
                  (AspisRefine.HonestCausalTranscript.message D E stored pub p root c1 c2 v tail i)).toProgram).1)
        (List.range 40)))
'AspisRefine.HonestCausalOracle.chronology' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalOracle.consistent : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message)
  (q : Prod.{0, 0} AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State),
  Membership.mem.{0, 0}
      (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
          (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
            (AspisRefine.HonestCausalSchedule.proof p root c1 c2 v tail) 40 0
            { statement := pub, rounds := List.nil.{0} })).1
      q →
    Eq.{1} q.2 (AspisRefine.HonestCausalSchedule.H q.1)
'AspisRefine.HonestCausalOracle.consistent' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalSchedule.proof_zero : ∀ (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message),
  Eq.{1} (AspisRefine.HonestCausalSchedule.proof p root c1 c2 v tail 0)
    (AspisR1.LiteralTranscript.Message.initial root c1)
'AspisRefine.HonestCausalSchedule.proof_zero' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalSchedule.proof_payload : ∀ (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message) (i : ℕ),
  Ne.{1} i 0 →
    ∃ m,
      Eq.{1} (AspisR1.LiteralTranscript.erase (AspisRefine.HonestCausalSchedule.proof p root c1 c2 v tail i))
        (AspisR1.TranscriptView.Message.payload m)
'AspisRefine.HonestCausalSchedule.proof_payload' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalSchedule.derived_payload : ∀ (stored : AspisV8R19.DuplexFrames.Bytes)
  (P : AspisR1.LiteralTranscript.Prefix),
  ∃ m, Eq.{1} (AspisR33.derived33 stored P) (AspisR1.LiteralTranscript.Message.payload m)
'AspisRefine.HonestCausalSchedule.derived_payload' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalSchedule.query_literal : ∀ (P : AspisR1.LiteralTranscript.Prefix)
  (m : AspisR1.SelectedTranscriptParams.Message),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
        (AspisR1.LiteralByteSampler.samp 31 P (AspisR1.LiteralTranscript.Message.payload m)).toProgram).2
    AspisRefine.HonestCausalSchedule.queryChallenge
'AspisRefine.HonestCausalSchedule.query_literal' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalSchedule.query_value : ∀ (P : AspisR1.LiteralTranscript.Prefix)
  (m : AspisR1.SelectedTranscriptParams.Message),
  Eq.{1} AspisRefine.HonestCausalSchedule.queryChallenge.1
    (AspisR1.TranscriptView.Value.queries (Except.ok.{0, 0} (AspisRefine.HonestQueryScan.queryPrefix 22)))
'AspisRefine.HonestCausalSchedule.query_value' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalSchedule.payload_challenge : ∀ (pub : AspisR1.LiteralTranscript.Public) (i : ℕ),
  LT.lt.{0} i 40 →
    Ne.{1} i 0 →
      ∀ (P : AspisR1.LiteralTranscript.Prefix),
        Eq.{1} P.statement pub →
          ∀ (m : AspisR1.LiteralTranscript.Message) (payload : AspisR1.SelectedTranscriptParams.Message),
            Eq.{1} (AspisR1.LiteralTranscript.erase m) (AspisR1.TranscriptView.Message.payload payload) →
              Eq.{1}
                (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
                    (AspisR1.LiteralByteSampler.samp i P m).toProgram).2
                (AspisRefine.HonestCausalSchedule.challenge pub i)
'AspisRefine.HonestCausalSchedule.payload_challenge' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalSemantic.prefix_rows : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message),
  Eq.{1} (List.take.{0} 25 (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail 40).rounds)
    (AspisRefine.HonestSemanticReader.messages p root c1 c2 (fun x => 0) fun x => 0)
'AspisRefine.HonestCausalSemantic.prefix_rows' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalSemantic.read : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message)
  (eK : RingHom.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact),
  Eq.{1}
    (AspisR1.LiteralSemanticPrefix.read eK 0
      (List.take.{0} 25 (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail 40).rounds))
    (Option.some.{0}
      (AspisR1.SemanticPayloadView.pairs (fun x => AspisR1.LiteralSemanticPrefix.c2Pair eK c2) p fun x => 0))
'AspisRefine.HonestCausalSemantic.read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalSemantic.selected_challenges_zero : Eq.{1}
  (AspisRefine.HonestSelectedSerialized.challenges 0 0 (fun x => 0) fun x => Subtype.mk.{1} 0 ⋯) fun x => 0
'AspisRefine.HonestCausalSemantic.selected_challenges_zero' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestCausalTranscript.transcript_entry : ∀ (pr : AspisR33.ProtocolR33) (b : AspisV8R19.DuplexFrames.Bytes)
  (oracle : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof) (n i : ℕ),
  LT.lt.{0} i n →
    have P := AspisR33.transcriptR33 pr b oracle pub pf i;
    Eq.{1} (GetElem?.getElem?.{0, 0, 0} (AspisR33.transcriptR33 pr b oracle pub pf n).rounds i)
      (Option.some.{0}
        (Prod.mk.{0, 0} (pr.msg b pf i P)
          (AspisV8R19.MemoizedProgramLaw.eval oracle (pr.samp i P (pr.msg b pf i P)).toProgram).2))
'AspisRefine.HonestCausalTranscript.transcript_entry' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalTranscript.sampler_challenge : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message) (i : ℕ),
  LT.lt.{0} i 40 →
    Eq.{1}
      (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
          (AspisR1.LiteralByteSampler.samp i
              (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail i)
              (AspisRefine.HonestCausalTranscript.message D E stored pub p root c1 c2 v tail i)).toProgram).2
      (AspisRefine.HonestCausalSchedule.challenge pub i)
'AspisRefine.HonestCausalTranscript.sampler_challenge' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestCausalTranscript.entry : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message) (n i : ℕ),
  LT.lt.{0} i n →
    LT.lt.{0} i 40 →
      Eq.{1}
        (GetElem?.getElem?.{0, 0, 0}
          (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail n).rounds i)
        (Option.some.{0}
          (Prod.mk.{0, 0} (AspisRefine.HonestCausalTranscript.message D E stored pub p root c1 c2 v tail i)
            (AspisRefine.HonestCausalSchedule.challenge pub i)))
'AspisRefine.HonestCausalTranscript.entry' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalTranscript.program_result : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
        (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored (AspisRefine.HonestCausalSchedule.proof p root c1 c2 v tail)
          40 0 { statement := pub, rounds := List.nil.{0} })).2
    (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail 40)
'AspisRefine.HonestCausalTranscript.program_result' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalTranscript.forty_rows : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message),
  Eq.{1} (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail 40).rounds
    (List.ofFn.{0} fun i =>
      Prod.mk.{0, 0} (AspisRefine.HonestCausalTranscript.message D E stored pub p root c1 c2 v tail ↑i)
        (AspisRefine.HonestCausalSchedule.challenge pub ↑i))
'AspisRefine.HonestCausalTranscript.forty_rows' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalTranscript.semantic_entry : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message) (i : Fin 25),
  Eq.{1}
    (GetElem?.getElem?.{0, 0, 0}
      (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail 40).rounds ↑i)
    (Option.some.{0}
      (Prod.mk.{0, 0} (AspisRefine.HonestSemanticReader.rowMessage p root c1 c2 i)
        (Prod.mk.{0, 0} (AspisR1.TranscriptView.Value.ordinary 0) 0)))
'AspisRefine.HonestCausalTranscript.semantic_entry' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCausalTranscript.query_entry : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (stored : AspisV8R19.DuplexFrames.Bytes)
  (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
  (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
  (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
  (tail : ℕ → AspisR1.SelectedTranscriptParams.Message),
  Eq.{1}
      (GetElem?.getElem?.{0, 0, 0}
        (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v tail 40).rounds 31)
      (Option.some.{0}
        (Prod.mk.{0, 0} (AspisR1.LiteralTranscript.Message.payload (tail 31))
          AspisRefine.HonestCausalSchedule.queryChallenge)) ∧
    Eq.{1} AspisRefine.HonestCausalSchedule.queryChallenge.1
      (AspisR1.TranscriptView.Value.queries (Except.ok.{0, 0} (AspisRefine.HonestQueryScan.queryPrefix 22)))
'AspisRefine.HonestCausalTranscript.query_entry' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCertificate.certificate_length : ∀ (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair),
  Eq.{1} (List.length.{0} (AspisRefine.HonestCertificate.certificate pairs)) 384
'AspisRefine.HonestCertificate.certificate_length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCertificate.fixed_bytes : ∀ (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair),
  Eq.{1} (List.ofFn.{0} (AspisRefine.HonestCertificate.fixed pairs)) (AspisRefine.HonestCertificate.certificate pairs)
'AspisRefine.HonestCertificate.fixed_bytes' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCertificate.read : ∀ (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair)
  (front : AspisV8R19.DuplexFrames.Bytes),
  Eq.{1} (List.length.{0} front) 55431 →
    ∀ (i : Fin 6),
      Eq.{1}
        (AspisR1.OraclePortCompactDraft.slice
          (HAppend.hAppend.{0, 0, 0} front (AspisRefine.HonestCertificate.certificate pairs))
          (HAdd.hAdd.{0, 0, 0} AspisOneTx.certificateStart (HMul.hMul.{0, 0, 0} 64 ↑i)) 64)
        (AspisRefine.HonestCertificate.payload pairs i)
'AspisRefine.HonestCertificate.read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCertificate.tail_decode : ∀ (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair)
  (rest : ℕ → AspisR1.SelectedTranscriptParams.Message) (i : Fin 6),
  Eq.{1}
    (AspisOneTx.decodePairS
      (AspisR1.LiteralTranscript.Message.payload
        (AspisRefine.HonestCertificate.tail pairs rest (HAdd.hAdd.{0, 0, 0} 34 ↑i))))
    (Option.some.{0} (pairs i))
'AspisRefine.HonestCertificate.tail_decode' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCertificate.framed_payload : ∀ (a b : AspisWideTower.WideExact),
  Eq.{1} (↑(AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload a b) ⋯))
    (AspisR1.OraclePortCompactDraft.framed (AspisR33.claimsPayload a b))
'AspisRefine.HonestCertificate.framed_payload' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCertificate.aligned : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor) (front : AspisV8R19.DuplexFrames.Bytes),
  Eq.{1} (List.length.{0} front) 55431 →
    ∀ (pub : AspisR1.LiteralTranscript.Public) (p : AspisR1.SemanticPrefixCodec.Full)
      (root : AspisV8R19.SourceDuplexStep.State) (c1 : AspisR1.LiteralTranscript.C1Word)
      (c2 : AspisR1.LiteralTranscript.C2Word) (v : AspisR1.LiteralTranscript.VWord)
      (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair) (rest : ℕ → AspisR1.SelectedTranscriptParams.Message)
      (semantic : List.{0} AspisV8R19.DuplexFrames.Bytes),
      have stored := HAppend.hAppend.{0, 0, 0} front (AspisRefine.HonestCertificate.certificate pairs);
      AspisOneTx.AlignedCert { wire := stored, semantic := semantic }
        (AspisR1.LiteralTranscript.erasePrefix
          (AspisRefine.HonestCausalTranscript.transcript D E stored pub p root c1 c2 v
            (AspisRefine.HonestCertificate.tail pairs rest) 40))
'AspisRefine.HonestCertificate.aligned' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestCertificate.derived_decode : ∀ (stored : AspisV8R19.DuplexFrames.Bytes)
  (P : AspisR1.LiteralTranscript.Prefix),
  Eq.{1} (AspisOneTx.decodePairS (AspisR33.derived33 stored P))
    (Option.some.{0} (Option.getD.{0} (AspisR33.read33 stored P) (Prod.mk.{0, 0} 0 0)))
'AspisRefine.HonestCertificate.derived_decode' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestEncodingCanonical.append : ∀ (a b : AspisV8R19.DuplexFrames.Bytes),
  AspisR1.OraclePortCompactDraft.canonical a →
    AspisR1.OraclePortCompactDraft.canonical b →
      AspisR1.OraclePortCompactDraft.canonical (HAppend.hAppend.{0, 0, 0} a b)
'AspisRefine.HonestEncodingCanonical.append' depends on axioms: [propext, Quot.sound.{u}]
@AspisRefine.HonestEncodingCanonical.flatMap : ∀ {α : Type} (encode : α → AspisV8R19.DuplexFrames.Bytes),
  (∀ (x : α), AspisR1.OraclePortCompactDraft.canonical (encode x)) →
    ∀ (xs : List.{0} α), AspisR1.OraclePortCompactDraft.canonical (List.flatMap.{0, 0} encode xs)
'AspisRefine.HonestEncodingCanonical.flatMap' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestEncodingCanonical.m31 : ∀ (x : AspisR1.ExactLeafFieldCodec.M31Exact),
  AspisR1.OraclePortCompactDraft.canonical (AspisR1.ExactLeafFieldCodec.encodeM31 x)
'AspisRefine.HonestEncodingCanonical.m31' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestEncodingCanonical.qm31 : ∀ (x : AspisR1.ExactLeafFieldCodec.QM31Exact),
  AspisR1.OraclePortCompactDraft.canonical (AspisR1.ExactLeafFieldCodec.encodeQM31 x)
'AspisRefine.HonestEncodingCanonical.qm31' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestEncodingCanonical.wide : ∀ (x : AspisWideTower.WideExact),
  AspisR1.OraclePortCompactDraft.canonical (AspisR1.FoldedLeafCodec.encodeWide x)
'AspisRefine.HonestEncodingCanonical.wide' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestEncodingCanonical.c1 : ∀ (x : AspisR1.MixedLeafEncoding.C1),
  AspisR1.OraclePortCompactDraft.canonical (AspisR1.MixedLeafEncoding.encodeC1 x)
'AspisRefine.HonestEncodingCanonical.c1' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestEncodingCanonical.c2 : ∀ (x : AspisR1.MixedLeafEncoding.C2),
  AspisR1.OraclePortCompactDraft.canonical (AspisR1.MixedLeafEncoding.encodeC2 x)
'AspisRefine.HonestEncodingCanonical.c2' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestEncodingCanonical.folded : ∀ (x : AspisR1.FoldedLeafCodec.Folded),
  AspisR1.OraclePortCompactDraft.canonical (AspisR1.FoldedLeafCodec.encodeFolded x)
'AspisRefine.HonestEncodingCanonical.folded' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestEncodingCanonical.packed : ∀ (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (pos : Fin 22),
  AspisR1.OraclePortCompactDraft.openingCanonical (AspisRefine.HonestPackedOpenings.block c1 c2 v s pos)
'AspisRefine.HonestEncodingCanonical.packed' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredAlignment.semantic_erasure : ∀ (p : AspisR1.SemanticPrefixCodec.Full)
  (r0 : AspisV8R19.SourceDuplexStep.State) (word1 : AspisR1.LiteralTranscript.C1Word)
  (word2 : AspisR1.LiteralTranscript.C2Word) (i : Fin 25),
  Ne.{1} (↑i) 0 →
    Eq.{1} (AspisR1.LiteralTranscript.erase (AspisRefine.HonestSemanticReader.rowMessage p r0 word1 word2 i))
      (AspisR1.TranscriptView.Message.payload (AspisRefine.HonestSemanticReader.rowBytes i (p i)))
'AspisRefine.HonestStoredAlignment.semantic_erasure' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredAlignment.aligned_core : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (E : AspisR1.LiteralByteProtocol.Extractor)
  (oracle : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (stored : AspisV8R19.DuplexFrames.Bytes)
  (parsed : AspisR1.OraclePortCompactDraft.Parsed) (p : AspisR1.SemanticPrefixCodec.Full)
  (r0 : AspisV8R19.SourceDuplexStep.State) (d : AspisRefine.HonestSpend.Data) (word1 : AspisR1.LiteralTranscript.C1Word)
  (word2 : AspisR1.LiteralTranscript.C2Word) (wordV : AspisR1.LiteralTranscript.VWord)
  (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair) (n : ℕ),
  Eq.{1} n 33 →
    (∀ (i : ℕ),
        LT.lt.{0} 0 i →
          LT.lt.{0} i 33 →
            LE.le.{0} (List.length.{0} (AspisR1.OraclePortCompactDraft.rowBytes parsed i))
              AspisR1.SelectedTranscriptParams.D) →
      Eq.{1} (AspisV8R19.SourceDuplexStep.bytes r0) (AspisR1.OraclePortCompactDraft.root0 parsed) →
        Eq.{1} (GetElem?.getElem?.{0, 0, 0} parsed.wire 8) (Option.some.{0} 2) →
          (∀ (i : Fin 25),
              Eq.{1} (AspisR1.OraclePortCompactDraft.rowBytes parsed ↑i) (AspisR1.SemanticRecordCodec.encode (p i))) →
            AspisR1.OraclePortCompactDraft.Aligned parsed
              (AspisR1.LiteralTranscript.erasePrefix
                (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored oracle
                  (AspisRefine.HonestPublic.protocolPublic d)
                  (AspisRefine.HonestCausalSchedule.proof p r0 word1 word2 wordV
                    (AspisRefine.HonestCertificate.tail pairs (AspisRefine.HonestStoredAlignment.rowTail parsed)))
                  n))
'AspisRefine.HonestStoredAlignment.aligned_core' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredAlignment.erased_take : ∀ (pr : AspisR33.ProtocolR33) (stored : AspisV8R19.DuplexFrames.Bytes)
  (oracle : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof) (n k : ℕ),
  Eq.{1}
    {
      statement :=
        (AspisR1.LiteralTranscript.erasePrefix
            (AspisR33.transcriptR33 pr stored oracle pub pf (HAdd.hAdd.{0, 0, 0} n k))).statement,
      rounds :=
        List.take.{0} n
          (AspisR1.LiteralTranscript.erasePrefix
              (AspisR33.transcriptR33 pr stored oracle pub pf (HAdd.hAdd.{0, 0, 0} n k))).rounds }
    (AspisR1.LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf n))
'AspisRefine.HonestStoredAlignment.erased_take' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredAlignment.semantic_row : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (n0 n1 : Fin (HMul.hMul.{0, 0, 0} 32 296) → Fin 256)
  (n2 : Fin (HMul.hMul.{0, 0, 0} 32 254) → Fin 256) (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair) (i : Fin 25),
  Eq.{1}
    (AspisR1.OraclePortCompactDraft.rowBytes
      (AspisRefine.HonestStoredAlignment.result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) ↑i)
    (AspisR1.SemanticRecordCodec.encode (p i))
'AspisRefine.HonestStoredAlignment.semantic_row' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredAlignment.aligned : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (n0 n1 : Fin (HMul.hMul.{0, 0, 0} 32 296) → Fin 256)
  (n2 : Fin (HMul.hMul.{0, 0, 0} 32 254) → Fin 256) (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair)
  (D : AspisR1.LiteralByteProtocol.Decoder) (E : AspisR1.LiteralByteProtocol.Extractor)
  (d : AspisRefine.HonestSpend.Data) (word1 : AspisR1.LiteralTranscript.C1Word)
  (word2 : AspisR1.LiteralTranscript.C2Word) (wordV : AspisR1.LiteralTranscript.VWord),
  have stored := AspisRefine.HonestStoredAlignment.w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs;
  have parsed := AspisRefine.HonestStoredAlignment.result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs;
  have pf :=
    AspisRefine.HonestCausalSchedule.proof p r0 word1 word2 wordV
      (AspisRefine.HonestCertificate.tail pairs (AspisRefine.HonestStoredAlignment.rowTail parsed));
  AspisR1.OraclePortCompactDraft.Aligned parsed
    (AspisR1.LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored AspisRefine.HonestCausalSchedule.H
        (AspisRefine.HonestPublic.protocolPublic d) pf 33))
'AspisRefine.HonestStoredAlignment.aligned' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredAlignment.reached : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (n0 n1 : Fin (HMul.hMul.{0, 0, 0} 32 296) → Fin 256)
  (n2 : Fin (HMul.hMul.{0, 0, 0} 32 254) → Fin 256) (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair)
  (D : AspisR1.LiteralByteProtocol.Decoder) (E : AspisR1.LiteralByteProtocol.Extractor)
  (d : AspisRefine.HonestSpend.Data) (word1 : AspisR1.LiteralTranscript.C1Word)
  (word2 : AspisR1.LiteralTranscript.C2Word) (wordV : AspisR1.LiteralTranscript.VWord),
  have stored := AspisRefine.HonestStoredAlignment.w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs;
  have parsed := AspisRefine.HonestStoredAlignment.result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs;
  have pf :=
    AspisRefine.HonestCausalSchedule.proof p r0 word1 word2 wordV
      (AspisRefine.HonestCertificate.tail pairs (AspisRefine.HonestStoredAlignment.rowTail parsed));
  Eq.{1}
    (AspisOneTx.parseReachedS stored
      (AspisR1.LiteralTranscript.erasePrefix
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored AspisRefine.HonestCausalSchedule.H
          (AspisRefine.HonestPublic.protocolPublic d) pf 40)))
    (Option.some.{0} parsed)
'AspisRefine.HonestStoredAlignment.reached' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredProof.header_length : Eq.{1} (List.length.{0} AspisRefine.HonestStoredProof.header) 16
'AspisRefine.HonestStoredProof.header_length' depends on axioms: [propext]
@AspisRefine.HonestStoredProof.wides_length : ∀ {n : ℕ} (x : Fin n → AspisWideTower.WideExact),
  Eq.{1} (List.length.{0} (AspisRefine.HonestStoredProof.wides x)) (HMul.hMul.{0, 0, 0} 32 n)
'AspisRefine.HonestStoredProof.wides_length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestStoredProof.wides_canonical : ∀ {n : ℕ} (x : Fin n → AspisWideTower.WideExact),
  AspisR1.OraclePortCompactDraft.canonical (AspisRefine.HonestStoredProof.wides x)
'AspisRefine.HonestStoredProof.wides_canonical' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredProof.front_length : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact),
  Eq.{1} (List.length.{0} (AspisRefine.HonestStoredProof.front r0 r2 p a b y1 inactive polys)) 10055
'AspisRefine.HonestStoredProof.front_length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredProof.front_read : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (extra : AspisV8R19.DuplexFrames.Bytes),
  have f := HAppend.hAppend.{0, 0, 0} (AspisRefine.HonestStoredProof.front r0 r2 p a b y1 inactive polys) extra;
  Eq.{1} (AspisR1.OraclePortCompactDraft.slice f 48 6983) (AspisRefine.HonestCompactAssembly.storedSemantic p a b) ∧
    Eq.{1} (AspisR1.OraclePortCompactDraft.slice f 7031 464) (AspisRefine.HonestCompactValues.compactValues y1) ∧
      Eq.{1} (AspisR1.OraclePortCompactDraft.slice f 7495 256) (AspisRefine.HonestStoredProof.wides inactive) ∧
        Eq.{1} (AspisR1.OraclePortCompactDraft.slice f 7783 2272) (AspisRefine.HonestStoredProof.wides polys)
'AspisRefine.HonestStoredProof.front_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredProof.length : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (n0 n1 : Fin (HMul.hMul.{0, 0, 0} 32 296) → Fin 256)
  (n2 : Fin (HMul.hMul.{0, 0, 0} 32 254) → Fin 256) (cert : Fin 384 → Fin 256),
  Eq.{1}
    (List.length.{0}
      (AspisRefine.HonestStoredProof.wire (AspisRefine.HonestStoredProof.front r0 r2 p a b y1 inactive polys) c1 c2 v s
        n0 n1 n2 cert))
    55815
'AspisRefine.HonestStoredProof.length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredProof.parsed : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (n0 n1 : Fin (HMul.hMul.{0, 0, 0} 32 296) → Fin 256)
  (n2 : Fin (HMul.hMul.{0, 0, 0} 32 254) → Fin 256) (cert : Fin 384 → Fin 256),
  have w :=
    AspisRefine.HonestStoredProof.wire (AspisRefine.HonestStoredProof.front r0 r2 p a b y1 inactive polys) c1 c2 v s n0
      n1 n2 cert;
  Eq.{1} (AspisOneTx.parseSummed w)
    (Option.some.{0}
      { wire := w,
        semantic :=
          HAppend.hAppend.{0, 0, 0} (AspisR1.SemanticPrefixCodec.encodeFull p)
            (List.cons.{0}
              (HAppend.hAppend.{0, 0, 0} (AspisRefine.HonestCompactRows.header 25)
                (AspisR1.FixedWidthDecoder.encode AspisR1.SemanticCoefficientCodec.encodeLow a))
              (List.cons.{0}
                (HAppend.hAppend.{0, 0, 0} (AspisRefine.HonestCompactRows.header 26)
                  (AspisR1.FixedWidthDecoder.encode AspisR1.SemanticCoefficientCodec.encodeLow b))
                List.nil.{0})) })
'AspisRefine.HonestStoredProof.parsed' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredRun.preCertificate_length : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (n0 n1 : Fin (HMul.hMul.{0, 0, 0} 32 296) → Fin 256)
  (n2 : Fin (HMul.hMul.{0, 0, 0} 32 254) → Fin 256),
  Eq.{1} (List.length.{0} (AspisRefine.HonestStoredRun.preCertificate r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2))
    55431
'AspisRefine.HonestStoredRun.preCertificate_length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredRun.stored_parse : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (n0 n1 : Fin (HMul.hMul.{0, 0, 0} 32 296) → Fin 256)
  (n2 : Fin (HMul.hMul.{0, 0, 0} 32 254) → Fin 256) (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair),
  Eq.{1}
    (AspisOneTx.parseSummed (AspisRefine.HonestStoredRun.stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs))
    (Option.some.{0} (AspisRefine.HonestStoredRun.parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs))
'AspisRefine.HonestStoredRun.stored_parse' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredRun.constructed : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (n0 n1 : Fin (HMul.hMul.{0, 0, 0} 32 296) → Fin 256)
  (n2 : Fin (HMul.hMul.{0, 0, 0} 32 254) → Fin 256) (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair)
  (D : AspisR1.LiteralByteProtocol.Decoder) (E : AspisR1.LiteralByteProtocol.Extractor)
  (pub : AspisR1.LiteralTranscript.Public) (word1 : AspisR1.LiteralTranscript.C1Word)
  (word2 : AspisR1.LiteralTranscript.C2Word) (wordV : AspisR1.LiteralTranscript.VWord)
  (rest : ℕ → AspisR1.SelectedTranscriptParams.Message)
  (eK : RingHom.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact),
  have w := AspisRefine.HonestStoredRun.stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs;
  have result := AspisRefine.HonestStoredRun.parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs;
  have pf :=
    AspisRefine.HonestCausalSchedule.proof p r0 word1 word2 wordV (AspisRefine.HonestCertificate.tail pairs rest);
  have P := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) w AspisRefine.HonestCausalSchedule.H pub pf 40;
  Eq.{1} (AspisOneTx.parseSummed w) (Option.some.{0} result) ∧
    Eq.{1} (List.length.{0} P.rounds) 40 ∧
      Eq.{1} (AspisR1.LiteralSemanticPrefix.read eK 0 (List.take.{0} 25 P.rounds))
          (Option.some.{0}
            (AspisR1.SemanticPayloadView.pairs (fun x => AspisR1.LiteralSemanticPrefix.c2Pair eK word2) p fun x => 0)) ∧
        AspisOneTx.AlignedCert result (AspisR1.LiteralTranscript.erasePrefix P) ∧
          Eq.{1}
              (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
                  (AspisR33.rowsR33 (AspisR33.protocolR33 D E) w pf 40 0
                    { statement := pub, rounds := List.nil.{0} })).2
              P ∧
            ∀ (q : Prod.{0, 0} AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State),
              Membership.mem.{0, 0}
                  (AspisV8R19.MemoizedProgramLaw.eval AspisRefine.HonestCausalSchedule.H
                      (AspisR33.rowsR33 (AspisR33.protocolR33 D E) w pf 40 0
                        { statement := pub, rounds := List.nil.{0} })).1
                  q →
                Eq.{1} q.2 (AspisRefine.HonestCausalSchedule.H q.1)
'AspisRefine.HonestStoredRun.constructed' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestStoredAlignment.physical : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State)
  (p : AspisR1.SemanticPrefixCodec.Full) (a : Fin 116 → AspisR1.SemanticCoefficientCodec.LowWide)
  (b y1 : Fin 29 → AspisR1.SemanticCoefficientCodec.LowWide) (inactive : Fin 8 → AspisWideTower.WideExact)
  (polys : Fin 71 → AspisWideTower.WideExact) (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (n0 n1 : Fin (HMul.hMul.{0, 0, 0} 32 296) → Fin 256)
  (n2 : Fin (HMul.hMul.{0, 0, 0} 32 254) → Fin 256) (pairs : Fin 6 → AspisRefine.HonestCertificate.Pair),
  Eq.{1}
      (AspisR1.OraclePortCompactDraft.slice
        (AspisRefine.HonestStoredAlignment.w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) 16 32)
      (AspisV8R19.SourceDuplexStep.bytes r0) ∧
    Eq.{1}
      (GetElem?.getElem?.{0, 0, 0}
        (AspisRefine.HonestStoredAlignment.w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) 8)
      (Option.some.{0} 2)
'AspisRefine.HonestStoredAlignment.physical' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]

```
