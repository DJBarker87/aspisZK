# Round 29 exact declarations and hypotheses

All results below are mathematical/model helpers, not emitted-source refinement,
ModelAccepts, a consistent oracle or pinned-proof provenance. Every explicit
local premise is included verbatim; the imported audit exposes all generalized
binders. No new structure, class, external contract or axiom is introduced.

## AspisHonestAuthenticationJoin

Source SHA256 `5c79e5c90caf19492ea70627b7dacfa7666d9a352e56dff8f56648ada0493f54`; clean attempt `P1-PARSE-r29-join2`.

`lean/refine/AspisHonestAuthenticationJoin.lean:14`

```lean
theorem wire_length (f region n0 n1 n2 certificate : Bytes)
    (hf : f.length = 10055) (hr : region.length = 22*832)
    (h0 : n0.length=32*296) (h1 : n1.length=32*296) (h2 : n2.length=32*254) :
    (HonestMergedWire.wire f region n0 n1 n2 certificate).length = 55431+certificate.length
```

`lean/refine/AspisHonestAuthenticationJoin.lean:21`

```lean
theorem byte_query_result (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval (oracle block) (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2.1 =
      .queries (.ok (queryPrefix 22))
```

`lean/refine/AspisHonestAuthenticationJoin.lean:28`

```lean
theorem byte_query_decode (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (match (eval (oracle block) (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2.1 with
      | .queries (.ok xs) => LiteralQueryRead.decode xs
      | _ => none) = some HonestMergedOrder.queries
```

Complete definitions and proof context:

```lean
import AspisHonestChosenAuthentication
import AspisHonestQueryDecode
import AspisHonestOracleSchedule

/-! The actual byte sampler selects the vector used by the authentication
constructor. Length of the stored authentication layout is symbolic. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestAuthenticationJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisR1
open HonestQueryWords HonestOracle HonestOracleRows HonestQueryScan

theorem wire_length (f region n0 n1 n2 certificate : Bytes)
    (hf : f.length = 10055) (hr : region.length = 22*832)
    (h0 : n0.length=32*296) (h1 : n1.length=32*296) (h2 : n2.length=32*254) :
    (HonestMergedWire.wire f region n0 n1 n2 certificate).length = 55431+certificate.length := by
  simp only [HonestMergedWire.wire, List.length_append, hf, hr, h0, h1, h2]
  omega

theorem byte_query_result (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval (oracle block) (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2.1 =
      .queries (.ok (queryPrefix 22)) := by
  rw [HonestOracleSchedule.sampler_value]
  have result := HonestQueryDecode.actual_result (LiteralTranscript.erasePrefix P) m
  exact result

theorem byte_query_decode (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (match (eval (oracle block) (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2.1 with
      | .queries (.ok xs) => LiteralQueryRead.decode xs
      | _ => none) = some HonestMergedOrder.queries := by
  rw [byte_query_result]
  exact HonestQueryDecode.decode_chosen

#print axioms wire_length
#print axioms byte_query_result
#print axioms byte_query_decode
end AspisRefine.HonestAuthenticationJoin

```

## AspisHonestChosenAuthentication

Source SHA256 `4c812a57a8ac42ddea529732863e7103788357f0aaff93e9297feaa4b06569e9`; clean attempt `P1-PARSE-r29-chosen1`.

`lean/refine/AspisHonestChosenAuthentication.lean:28`

```lean
theorem wordIndex_read (i : Fin 262144) (j : Fin 4) :
    (wordIndex i.val j).val = 4*i.val+j.val
```

`lean/refine/AspisHonestChosenAuthentication.lean:32`

```lean
theorem foldedIndex_read (i : Fin 65536) (j : Fin 4) :
    (foldedIndex i.val j).val = 4*i.val+j.val
```

`lean/refine/AspisHonestChosenAuthentication.lean:38`

```lean
theorem chosen_authentication (H : Bytes → State) (d : HonestSpend.Data)
    (gamma alpha0 : WideExact) (s : Nat → Nat → State)
    (header : Fin 16 → Fin 256) (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256)
    (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256) (after : List Bytes)
    (certificate : Bytes) :
    let roots
```

Complete definitions and proof context:

```lean
import AspisHonestMergedWire
import AspisHonestOpeningConstruction

/-! Specialize authentication to the already constructed C1/C2 words and V.
Full stored-parser, causal transcript and oracle joins remain separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestChosenAuthentication
open AspisR1 AspisWideTower
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.MemoizedProgramLaw
open HonestPackedOpenings HonestMergedWire

def wordIndex (i : Nat) (j : Fin 4) : Fin 1048576 :=
  ⟨4*(i%262144)+j.val, by have := Nat.mod_lt i (by omega : 0<262144); omega⟩

def foldedIndex (i : Nat) (j : Fin 4) : Fin 262144 :=
  ⟨4*(i%65536)+j.val, by have := Nat.mod_lt i (by omega : 0<65536); omega⟩

def c1 (d : HonestSpend.Data) (i : Nat) : MixedLeafEncoding.C1 :=
  fun j => HonestCommittedWords.c1 d rowEquiv (wordIndex i j)

def c2 (d : HonestSpend.Data) (i : Nat) : MixedLeafEncoding.C2 :=
  fun j => HonestCommittedWords.c2 d rowEquiv (wordIndex i j)

def folded (d : HonestSpend.Data) (gamma alpha0 : WideExact) (i : Nat) : FoldedLeafCodec.Folded :=
  fun j => HonestOpeningFolds.V (HonestOpeningConstruction.coeffs d) gamma alpha0 (foldedIndex i j)

theorem wordIndex_read (i : Fin 262144) (j : Fin 4) :
    (wordIndex i.val j).val = 4*i.val+j.val := by
  simp only [wordIndex, Nat.mod_eq_of_lt i.isLt]

theorem foldedIndex_read (i : Fin 65536) (j : Fin 4) :
    (foldedIndex i.val j).val = 4*i.val+j.val := by
  simp only [foldedIndex, Nat.mod_eq_of_lt i.isLt]

/-- Authentication of the actual constructed words, all three unchanged
verifyMerged calls and their short-circuit composition, with no premises. -/
theorem chosen_authentication (H : Bytes → State) (d : HonestSpend.Data)
    (gamma alpha0 : WideExact) (s : Nat → Nat → State)
    (header : Fin 16 → Fin 256) (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256)
    (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256) (after : List Bytes)
    (certificate : Bytes) :
    let roots := fun kind => HonestSparseTree.layer H
      (fun i => H (preimage (c1 d) (c2 d) (folded d gamma alpha0) s kind i)) 18 0
    ∃ n0 n1 n2 : Bytes,
      n0.length = 32*296 ∧ n1.length = 32*296 ∧ n2.length = 32*254 ∧
      let p : OraclePortCompactDraft.Parsed :=
        ⟨wire (front (roots 0) (roots 2) header gap polys)
          (region (c1 d) (c2 d) (folded d gamma alpha0) s) n0 n1 n2 certificate,
          semantic (roots 1) before frame after⟩
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll p HonestMergedOrder.queries)).2 = true :=
  authenticated H (c1 d) (c2 d) (folded d gamma alpha0) s header gap polys before frame after certificate

#print axioms wordIndex_read
#print axioms foldedIndex_read
#print axioms chosen_authentication
end AspisRefine.HonestChosenAuthentication

```

## AspisHonestChosenValues

Source SHA256 `e8bdf37ef3957db3803e30a2a0a94694124c0a99295ef15eb0b2abb6d7b92fce`; clean attempt `P1-PARSE-r29-values1`.

`lean/refine/AspisHonestChosenValues.lean:16`

```lean
theorem ordinary_zero : R0C.ModuloField.ordinary (0 : State) = 0
```

`lean/refine/AspisHonestChosenValues.lean:23`

```lean
theorem sigma_zero (i : Nat) (hi : i ≠ 27) : SelectedTranscriptParams.params.σ i 0 = 0
```

`lean/refine/AspisHonestChosenValues.lean:33`

```lean
theorem gamma_read : SelectedTranscriptParams.params.σ 27 0 = R0C.ModuloField.gamma 0 ∧
    R0C.ModuloField.gamma 0 ≠ 0
```

`lean/refine/AspisHonestChosenValues.lean:39`

```lean
theorem literal_zero (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (h26 : i ≠ 26) (h27 : i ≠ 27) (h31 : i ≠ 31)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (payload : SelectedTranscriptParams.Message) (hm : LiteralTranscript.erase m = .payload payload) :
    (eval (oracle HonestQueryWords.block) (LiteralByteSampler.samp i P m).toProgram).2 =
      (.ordinary 0,0)
```

`lean/refine/AspisHonestChosenValues.lean:47`

```lean
theorem reseed_literal (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval (oracle HonestQueryWords.block) (LiteralByteSampler.samp 26 P (.payload m)).toProgram).2 =
      (.ordinary 0, oracle HonestQueryWords.block (OpeningReseedFrame.frame P.statement.tag 0))
```

`lean/refine/AspisHonestChosenValues.lean:57`

```lean
theorem ordinary_query_distinct (i : Nat) (hi : i < 40) (hq : i ≠ 31) (j : Fin 8) :
    squeeze (bytes (absorbed (SelectedTranscriptParams.label i))) ≠
      squeeze (bytes (code ⟨240+j.val,by omega⟩))
```

Complete definitions and proof context:

```lean
import AspisHonestOracleSchedule
import AspisHonestAuthenticationJoin

/-! The running chosen-value table has one explicit total-oracle realization.
All ordinary raw squeeze blocks are zero; gamma is the actual nonzero mapper's
image of zero, not an assumed zero challenge. Query blocks are the chosen eight.
This does not construct the complete stored messages/causal protocol instance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestChosenValues
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 FS2.Duplex AspisR1
open HonestOracle HonestOracleRows HonestZeroChallenge HonestOracleSchedule


theorem ordinary_zero : R0C.ModuloField.ordinary (0 : State) = 0 := by
  have hz : R0C.ModuloCounting.reduce (by positivity : 0 < AspisCircleGroupOrder.P^8)
      (0 : Fin (256^32)) = 0 := by
    apply Fin.ext
    exact Nat.zero_mod _
  rw [R0C.ModuloField.ordinary,blockRank_zero,hz,R0C.ModuloField.fieldRank_zero]

theorem sigma_zero (i : Nat) (hi : i ≠ 27) : SelectedTranscriptParams.params.σ i 0 = 0 := by
  rw [SelectedTranscriptParams.params_sigma]
  unfold SelectedChallengeMap.sigma
  rw [if_neg hi]
  split
  · exact ordinary_zero
  · split
    · rfl
    · exact semChal_zero

theorem gamma_read : SelectedTranscriptParams.params.σ 27 0 = R0C.ModuloField.gamma 0 ∧
    R0C.ModuloField.gamma 0 ≠ 0 := by
  exact ⟨rfl,R0C.ModuloField.gamma_ne_zero 0⟩

/-- Rows 1--25, 28--30, 32 and 33--39, at their literal byte addresses.
The shape premises only select ordinary rows and a payload constructor. -/
theorem literal_zero (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (h26 : i ≠ 26) (h27 : i ≠ 27) (h31 : i ≠ 31)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (payload : SelectedTranscriptParams.Message) (hm : LiteralTranscript.erase m = .payload payload) :
    (eval (oracle HonestQueryWords.block) (LiteralByteSampler.samp i P m).toProgram).2 =
      (.ordinary 0,0) := by
  rw [ordinary_literal _ i hi h0 h26 h31 P m payload hm,sigma_zero i h27]

theorem reseed_literal (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval (oracle HonestQueryWords.block) (LiteralByteSampler.samp 26 P (.payload m)).toProgram).2 =
      (.ordinary 0, oracle HonestQueryWords.block (OpeningReseedFrame.frame P.statement.tag 0)) := by
  rw [sampler_value]
  have h := reseed_bounded HonestQueryWords.block (LiteralTranscript.erasePrefix P) m
  rw [sigma_zero 26 (by omega)] at h
  exact h

/-- The ordinary chosen-value addresses are also distinct from every sampler
block address. Both kinds are the actual flattened shared-oracle addresses. -/
theorem ordinary_query_distinct (i : Nat) (hi : i < 40) (hq : i ≠ 31) (j : Fin 8) :
    squeeze (bytes (absorbed (SelectedTranscriptParams.label i))) ≠
      squeeze (bytes (code ⟨240+j.val,by omega⟩)) := by
  rw [ordinary_absorbed i hi hq]
  intro h
  have he := code_injective (AspisV8R19.UniformStateFirstHit.bytes_injective (squeeze_injective h))
  have hv := congrArg Fin.val he
  rw [label_value i hi] at hv
  change 160+i = 240+j.val at hv
  have := j.isLt
  omega

#print axioms ordinary_zero
#print axioms sigma_zero
#print axioms gamma_read
#print axioms literal_zero
#print axioms reseed_literal
#print axioms ordinary_query_distinct
end AspisRefine.HonestChosenValues

```

## AspisHonestFinalCausal

Source SHA256 `2926e846e7c18666fc7146709b2cabf6fc1552c24aba3895bb716088dd80bd8c`; clean attempt `P1-PARSE-r29-causal3`.

`lean/refine/AspisHonestFinalCausal.lean:11`

```lean
theorem pair_causal (iota : K →+* E) (rs ss : List K) (f u : Nat → E) (i : Nat)
    (len : rs.length = ss.length) (past : rs.take i = ss.take i) :
    ((rounds iota rs f u)[i]?).map Prod.snd = ((rounds iota ss f u)[i]?).map Prod.snd
```

Complete definitions and proof context:

```lean
import AspisHonestFinalSumcheck

/-! The final sumcheck's current coefficient pair depends only on preceding
challenges and the public round count, never the current/future challenges. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFinalCausal
open AspisRefine.HonestFinalSumcheck AspisFuture.StageD
variable {K E : Type} [Field K] [Field E]

theorem pair_causal (iota : K →+* E) (rs ss : List K) (f u : Nat → E) (i : Nat)
    (len : rs.length = ss.length) (past : rs.take i = ss.take i) :
    ((rounds iota rs f u)[i]?).map Prod.snd = ((rounds iota ss f u)[i]?).map Prod.snd := by
  induction i generalizing rs ss f u with
  | zero =>
    cases rs with
    | nil =>
      have hs : ss = [] := by simpa using len.symm
      subst ss
      rfl
    | cons r rs =>
      cases ss with
      | nil => simp at len
      | cons s ss =>
        have h : rs.length = ss.length := by simpa using len
        simp only [rounds, List.getElem?_cons_zero, Option.map_some, h]
  | succ i ih =>
    cases rs with
    | nil =>
      have hs : ss = [] := by simpa using len.symm
      subst ss
      rfl
    | cons r rs =>
      cases ss with
      | nil => simp at len
      | cons s ss =>
        have h : rs.length = ss.length := by simpa using len
        simp only [List.take_succ_cons, List.cons.injEq] at past
        rcases past with ⟨rfl,past⟩
        simp only [rounds, List.getElem?_cons_succ]
        exact ih rs ss (fold (iota r) f) (fold (iota r) u) h past

#print axioms pair_causal
end AspisRefine.HonestFinalCausal

```

## AspisHonestMergedOrder

Source SHA256 `82254707dbc77adb4210fb8ad61503cb3429e74b2ebe2b5c18e38fae0341767b`; clean attempt `P1-PARSE-r29-order2`.

`lean/refine/AspisHonestMergedOrder.lean:13`

```lean
theorem index_read (kind pos : Nat) (hp : pos < 22) :
    index queries kind pos = if kind = 2 then pos else 4*pos
```

`lean/refine/AspisHonestMergedOrder.lean:18`

```lean
theorem indices_strict (kind : Nat) :
    ((List.range 22).map (index queries kind)).Pairwise (· < ·)
```

`lean/refine/AspisHonestMergedOrder.lean:26`

```lean
theorem frozen_order (kind : Nat) : AspisOneTx.sortedAll queries kind = List.range 22
```

`lean/refine/AspisHonestMergedOrder.lean:36`

```lean
theorem indices_shape (kind : Nat) :
    let is
```

Complete definitions and proof context:

```lean
import AspisHonestSparseLeaves

/-! A successful sampler may choose these distinct full and folded indices.
The unchanged frozen sorting program preserves their order, symbolically. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMergedOrder
open AspisR1 AspisR1.OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

def queries : Fin 22 → Fin 262144 := fun i => ⟨4*i.val, by omega⟩

theorem index_read (kind pos : Nat) (hp : pos < 22) :
    index queries kind pos = if kind = 2 then pos else 4*pos := by
  simp only [index, queries, Nat.mod_eq_of_lt hp]
  split_ifs <;> omega

theorem indices_strict (kind : Nat) :
    ((List.range 22).map (index queries kind)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range (n := 22))
  intro a b ha hb hab
  rw [index_read kind a (List.mem_range.mp ha), index_read kind b (List.mem_range.mp hb)]
  split_ifs <;> omega

theorem frozen_order (kind : Nat) : AspisOneTx.sortedAll queries kind = List.range 22 := by
  unfold AspisOneTx.sortedAll
  apply List.mergeSort_of_pairwise
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range (n := 22))
  intro a b ha hb hab
  have lt : index queries kind a < index queries kind b := by
    rw [index_read kind a (List.mem_range.mp ha), index_read kind b (List.mem_range.mp hb)]
    split_ifs <;> omega
  exact decide_eq_true (Or.inl lt)

theorem indices_shape (kind : Nat) :
    let is := (AspisOneTx.sortedAll queries kind).map (index queries kind)
    is ≠ [] ∧ is.length ≤ 22 ∧ is.Pairwise (· < ·) ∧
      (∀ i ∈ is, i < 262144) ∧ (kind = 2 → ∀ i ∈ is, i < 65536) := by
  rw [frozen_order]
  refine ⟨?_, ?_, indices_strict kind, ?_, ?_⟩
  · intro he
    have hl := congrArg List.length he
    simp only [List.length_map, List.length_range, List.length_nil] at hl
    omega
  · simp only [List.length_map, List.length_range]; omega
  · intro i hi
    obtain ⟨pos, hp, rfl⟩ := List.mem_map.mp hi
    rw [index_read kind pos (List.mem_range.mp hp)]
    have := List.mem_range.mp hp
    split_ifs <;> omega
  · intro hk i hi
    obtain ⟨pos, hp, rfl⟩ := List.mem_map.mp hi
    rw [index_read kind pos (List.mem_range.mp hp), if_pos hk]
    have := List.mem_range.mp hp
    omega

#print axioms index_read
#print axioms indices_strict
#print axioms frozen_order
#print axioms indices_shape
end AspisRefine.HonestMergedOrder

```

## AspisHonestMergedSlot

Source SHA256 `4921146ac88a007a1ca37591b644ae4390d4990a83ede15884431256bb634dec`; clean attempt `P1-PARSE-r29-slot2`.

`lean/refine/AspisHonestMergedSlot.lean:16`

```lean
theorem construct (H : Bytes → State) (preimage : Nat → Bytes) (kind : Fin 3) :
    ∃ slot : Bytes, slot.length = 32*AspisOneTx.mergedCapacity kind.val ∧
      ∀ p : Parsed,
      (∀ pos : Fin 22, leaf p kind.val pos.val =
        preimage (index HonestMergedOrder.queries kind.val pos.val)) →
      committedRoot p kind.val = layer H (fun i => H (preimage i)) 18 0 →
      slice p.wire (AspisOneTx.mergedStart kind.val)
        (32*AspisOneTx.mergedCapacity kind.val) = slot →
      (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries kind.val)).2 = true
```

Complete definitions and proof context:

```lean
import AspisHonestSparseInPlace
import AspisHonestMergedOrder

/-! Forward join into the unchanged merged verifier. The three explicit byte
linkage premises are caller obligations, not acceptance or collision premises. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMergedSlot
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortFrozenOrder
open HonestSparseTree
attribute [local instance] Classical.propDecidable

theorem construct (H : Bytes → State) (preimage : Nat → Bytes) (kind : Fin 3) :
    ∃ slot : Bytes, slot.length = 32*AspisOneTx.mergedCapacity kind.val ∧
      ∀ p : Parsed,
      (∀ pos : Fin 22, leaf p kind.val pos.val =
        preimage (index HonestMergedOrder.queries kind.val pos.val)) →
      committedRoot p kind.val = layer H (fun i => H (preimage i)) 18 0 →
      slice p.wire (AspisOneTx.mergedStart kind.val)
        (32*AspisOneTx.mergedCapacity kind.val) = slot →
      (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries kind.val)).2 = true := by
  let is := (AspisOneTx.sortedAll HonestMergedOrder.queries kind.val).map
    (index HonestMergedOrder.queries kind.val)
  have shape := HonestMergedOrder.indices_shape kind.val
  have capacity : nodeCount 18 is ≤ AspisOneTx.mergedCapacity kind.val := by
    fin_cases kind
    · exact HonestSparseBudget.capacity296 is shape.2.2.1 shape.2.2.2.1 shape.2.1
    · exact HonestSparseBudget.capacity296 is shape.2.2.1 shape.2.2.2.1 shape.2.1
    · exact HonestSparseBudget.capacity254 is shape.1 shape.2.2.1 (shape.2.2.2.2 rfl) shape.2.1
  obtain ⟨slot,len,pad,run⟩ := HonestSparseInPlace.honest_padded H
    (fun i => H (preimage i)) is (AspisOneTx.mergedCapacity kind.val)
    shape.1 shape.2.2.1 shape.2.2.2.1 shape.2.1 capacity
  refine ⟨slot,len,?_⟩
  intro p leaves root wire
  have hash := HonestSparseLeaves.hashLeaves_forward H p HonestMergedOrder.queries kind.val
    (AspisOneTx.sortedAll HonestMergedOrder.queries kind.val) [] shape.2.2.1 (by simp)
  have live_eq : (AspisOneTx.sortedAll HonestMergedOrder.queries kind.val).map
      (fun pos => (index HonestMergedOrder.queries kind.val pos, H (leaf p kind.val pos))) =
      live (fun i => H (preimage i)) is := by
    simp only [live, is, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro pos hp
    have bound : pos < 22 := by
      rw [HonestMergedOrder.frozen_order] at hp
      exact List.mem_range.mp hp
    rw [leaves ⟨pos,bound⟩]
  simp only [List.reverse_nil, List.nil_append, live_eq] at hash
  have formed : AspisOneTx.wellFormedB 22 ((live (fun i => H (preimage i)) is).map Prod.fst) := by
    rw [live_indices]
    exact ⟨shape.1,shape.2.1,shape.2.2.1,shape.2.2.2.1⟩
  rw [live_indices] at formed
  simp only [AspisOneTx.verifyMerged, AspisOneTx.slotB, eval_bind, hash]
  simp only [AspisOneTx.tailB, if_pos formed, live_indices, wire,
    if_pos (And.intro capacity (And.intro len pad)), root]
  exact run

#print axioms construct
end AspisRefine.HonestMergedSlot

```

## AspisHonestMergedWire

Source SHA256 `952f726875336edd06769165aae0c5a5cb52586c261f01fda7ac0a7f07a658af`; clean attempt `P1-PARSE-r29-wire4`.

`lean/refine/AspisHonestMergedWire.lean:20`

```lean
theorem front_length (r0 r2 : State) (header : Fin 16 → Fin 256)
    (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256) :
    (front r0 r2 header gap polys).length = 10055
```

`lean/refine/AspisHonestMergedWire.lean:29`

```lean
theorem root_read (r0 r1 r2 : State) (header : Fin 16 → Fin 256)
    (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256)
    (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256) (after : List Bytes)
    (extra : Bytes) (kind : Fin 3) :
    committedRoot ⟨front r0 r2 header gap polys ++ extra,
      semantic r1 before frame after⟩ kind.val = ![r0,r1,r2] kind
```

`lean/refine/AspisHonestMergedWire.lean:42`

```lean
theorem slots_read (f region n0 n1 n2 extra : Bytes)
    (hf : f.length = 10055) (hr : region.length = 22*832)
    (h0 : n0.length = 32*296) (h1 : n1.length = 32*296) (h2 : n2.length = 32*254)
    (kind : Fin 3) :
    slice (wire f region n0 n1 n2 extra) (AspisOneTx.mergedStart kind.val)
      (32*AspisOneTx.mergedCapacity kind.val) = ![n0,n1,n2] kind
```

`lean/refine/AspisHonestMergedWire.lean:55`

```lean
theorem authenticated (H : Bytes → State)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (header : Fin 16 → Fin 256) (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256)
    (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256) (after : List Bytes)
    (certificate : Bytes) :
    let roots
```

Complete definitions and proof context:

```lean
import AspisHonestPackedOpenings
import AspisHonestMergedSlot

/-! All three constructed slots and actual packed openings in one stored wire.
The prefix holes remain data for the later semantic/certificate serialization.
This proves authentication of this Parsed value, not successful parsing. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMergedWire
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortBatchDraft
open HonestPackedOpenings
attribute [local instance] Classical.propDecidable

def front (r0 r2 : State) (header : Fin 16 → Fin 256)
    (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256) : Bytes :=
  List.ofFn header ++ bytes r0 ++ List.ofFn gap ++ bytes r2 ++ List.ofFn polys

theorem front_length (r0 r2 : State) (header : Fin 16 → Fin 256)
    (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256) :
    (front r0 r2 header gap polys).length = 10055 := by
  simp only [front, List.length_append, List.length_ofFn, bytes_length]

def semantic (r1 : State) (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256)
    (after : List Bytes) : List Bytes :=
  [before 0, before 1, List.ofFn frame ++ bytes r1] ++ after

theorem root_read (r0 r1 r2 : State) (header : Fin 16 → Fin 256)
    (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256)
    (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256) (after : List Bytes)
    (extra : Bytes) (kind : Fin 3) :
    committedRoot ⟨front r0 r2 header gap polys ++ extra,
      semantic r1 before frame after⟩ kind.val = ![r0,r1,r2] kind := by
  fin_cases kind <;>
    simp [committedRoot, root0, root2, front, semantic, slice, List.append_assoc,
      List.drop_append, List.take_append, bytes_length, SemanticRecordCodec.decodeState_bytes, -List.ofFn_succ]

def wire (f region n0 n1 n2 extra : Bytes) : Bytes :=
  f ++ region ++ (n0 ++ n1 ++ n2 ++ extra)

theorem slots_read (f region n0 n1 n2 extra : Bytes)
    (hf : f.length = 10055) (hr : region.length = 22*832)
    (h0 : n0.length = 32*296) (h1 : n1.length = 32*296) (h2 : n2.length = 32*254)
    (kind : Fin 3) :
    slice (wire f region n0 n1 n2 extra) (AspisOneTx.mergedStart kind.val)
      (32*AspisOneTx.mergedCapacity kind.val) = ![n0,n1,n2] kind := by
  have starts := AspisOneTx.mergedStart_values
  fin_cases kind <;>
    simp [wire, slice, starts, AspisOneTx.mergedCapacity, List.append_assoc,
      List.drop_append, List.take_append, hf, hr, h0, h1, h2]

/-- No acceptance, root equation, leaf equation, execution or collision premise.
The roots are computed from the full payload families before opening selection. -/
theorem authenticated (H : Bytes → State)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (header : Fin 16 → Fin 256) (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256)
    (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256) (after : List Bytes)
    (certificate : Bytes) :
    let roots := fun kind => HonestSparseTree.layer H
      (fun i => H (preimage c1 c2 v s kind i)) 18 0
    ∃ n0 n1 n2 : Bytes,
      n0.length = 32*296 ∧ n1.length = 32*296 ∧ n2.length = 32*254 ∧
      let p : Parsed := ⟨wire (front (roots 0) (roots 2) header gap polys)
        (region c1 c2 v s) n0 n1 n2 certificate,
        semantic (roots 1) before frame after⟩
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll p HonestMergedOrder.queries)).2 = true := by
  dsimp only
  let roots := fun kind => HonestSparseTree.layer H
    (fun i => H (preimage c1 c2 v s kind i)) 18 0
  obtain ⟨n0,l0,a0⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 0) 0
  obtain ⟨n1,l1,a1⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 1) 1
  obtain ⟨n2,l2,a2⟩ := HonestMergedSlot.construct H (preimage c1 c2 v s 2) 2
  refine ⟨n0,n1,n2,l0,l1,l2,?_⟩
  let p : Parsed := ⟨wire (front (roots 0) (roots 2) header gap polys)
    (region c1 c2 v s) n0 n1 n2 certificate, semantic (roots 1) before frame after⟩
  have leaves (kind : Fin 3) (pos : Fin 22) :
      OraclePortSelectedDraft.leaf p kind.val pos.val =
        preimage c1 c2 v s kind.val (OraclePortSelectedDraft.index HonestMergedOrder.queries kind.val pos.val) :=
    leaf_read c1 c2 v s _ _ (front_length ..) _ pos kind
  have root (kind : Fin 3) : committedRoot p kind.val = roots kind.val := by
    have h := root_read (roots 0) (roots 1) (roots 2) header gap polys before frame after
      (region c1 c2 v s ++ (n0 ++ n1 ++ n2 ++ certificate)) kind
    fin_cases kind <;> simpa [p, wire, List.append_assoc] using h
  have slots (kind : Fin 3) : slice p.wire (AspisOneTx.mergedStart kind.val)
      (32*AspisOneTx.mergedCapacity kind.val) = ![n0,n1,n2] kind :=
    slots_read _ _ _ _ _ _ (front_length ..) (region_length ..) l0 l1 l2 kind
  have all (kind : Fin 3) : (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries kind.val)).2 = true := by
    fin_cases kind
    · exact a0 p (leaves 0) (root 0) (slots 0)
    · exact a1 p (leaves 1) (root 1) (slots 1)
    · exact a2 p (leaves 2) (root 2) (slots 2)
  refine ⟨all,?_⟩
  change (eval H (AspisOneTx.verifyMergedAll p HonestMergedOrder.queries)).2 = true
  have h0 : (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries 0)).2 = true := all 0
  have h1 : (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries 1)).2 = true := all 1
  have h2 : (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries 2)).2 = true := all 2
  simp only [AspisOneTx.verifyMergedAll, AspisOneTx.mergedPrograms, List.map_cons,
    List.map_nil, OraclePortShortCircuit.short, eval_bind, h0, h1, h2, eval, ite_true]

#print axioms front_length
#print axioms root_read
#print axioms slots_read
#print axioms authenticated
end AspisRefine.HonestMergedWire

```

## AspisHonestOracle

Source SHA256 `5eb1f979f6ad8e6d73d0d1c608a1d48133c82e24ec12004fb2420c9ecc4b0c36`; clean attempt `P1-PARSE-r29-oracle2`.

`lean/refine/AspisHonestOracle.lean:28`

```lean
theorem code_injective : Function.Injective code
```

`lean/refine/AspisHonestOracle.lean:33`

```lean
theorem pair_first (b tag : Fin 256) : (bytes (code b) ++ [tag]).getD 0 0 = b
```

`lean/refine/AspisHonestOracle.lean:38`

```lean
theorem pair_tag (st : State) (tag default : Fin 256) :
    (bytes st ++ [tag]).getD 32 default = tag
```

`lean/refine/AspisHonestOracle.lean:43`

```lean
theorem absorb_answer (blocks : Fin 8 → State) (st : State) (label : Fin 256) (payload : Bytes) :
    oracle blocks (absorb (bytes st) label payload) = absorbed label
```

`lean/refine/AspisHonestOracle.lean:53`

```lean
theorem ordinary_pair (blocks : Fin 8 → State) (b : Fin 256) (hb : b.val < 240) (tag : Fin 256) :
    oracle blocks (bytes (code b) ++ [tag]) = 0
```

`lean/refine/AspisHonestOracle.lean:59`

```lean
theorem query_squeeze (blocks : Fin 8 → State) (j : Fin 8) :
    oracle blocks (squeeze (bytes (code ⟨240+j.val, by omega⟩))) = blocks j
```

`lean/refine/AspisHonestOracle.lean:71`

```lean
theorem query_advance (blocks : Fin 8 → State) (j : Fin 8) :
    oracle blocks (advance (bytes (code ⟨240+j.val, by omega⟩))) = code ⟨241+j.val, by omega⟩
```

`lean/refine/AspisHonestOracle.lean:86`

```lean
theorem repeated_answer (blocks : Fin 8 → State) (a b : Bytes) (h : a = b) :
    oracle blocks a = oracle blocks b
```

Complete definitions and proof context:

```lean
import AspisAcceptedQueryRow31
import FS2.DuplexDecode

/-! One total byte oracle, fixed before any committed words are chosen.
Absorb answers encode the label. The query row uses a separate eight-state
chain. All other pair answers are zero. Merkle answers are computed by this
same function; none are prescribed independently of their addresses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOracle
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open FS FS2 FS2.Duplex AspisR1
attribute [local instance] Classical.propDecidable

def code (b : Fin 256) : State := fun j => if j.val = 0 then b else 0

def absorbed (label : Fin 256) : State := code (if label = 191 then 240 else label)

def oracle (blocks : Fin 8 → State) (a : Bytes) : State :=
  if a.length = 33 then
    if h : 240 ≤ (a.getD 0 0).val ∧ (a.getD 0 0).val < 248 then
      if a.getD 32 0 = 1 then blocks ⟨(a.getD 0 0).val-240, by omega⟩
      else if a.getD 32 0 = 2 then code ⟨(a.getD 0 0).val+1, by omega⟩ else 0
    else 0
  else if a.getD 32 1 = 0 then absorbed (a.getD 33 0) else 0

theorem code_injective : Function.Injective code := by
  intro a b h
  have := congrFun h 0
  simpa only [code, Fin.val_zero, ite_true] using this

theorem pair_first (b tag : Fin 256) : (bytes (code b) ++ [tag]).getD 0 0 = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [bytes_length]; omega)]
  simp only [bytes, List.getElem?_ofFn, dif_pos (by omega : 0 < 32)]
  rfl

theorem pair_tag (st : State) (tag default : Fin 256) :
    (bytes st ++ [tag]).getD 32 default = tag := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bytes_length]), bytes_length]
  rfl

theorem absorb_answer (blocks : Fin 8 → State) (st : State) (label : Fin 256) (payload : Bytes) :
    oracle blocks (absorb (bytes st) label payload) = absorbed label := by
  have len : (absorb (bytes st) label payload).length ≠ 33 := by
    simp only [absorb, List.length_append, List.length_cons, List.length_nil, bytes_length]
    omega
  rw [oracle, if_neg len]
  change (if (bytes st ++ [0,label] ++ payload).getD 32 1 = 0 then
    absorbed ((bytes st ++ [0,label] ++ payload).getD 33 0) else 0) = _
  rw [absorb_getD32, if_pos rfl, absorb_getD33]

theorem ordinary_pair (blocks : Fin 8 → State) (b : Fin 256) (hb : b.val < 240) (tag : Fin 256) :
    oracle blocks (bytes (code b) ++ [tag]) = 0 := by
  simp only [oracle, List.length_append, bytes_length, List.length_singleton,
    Nat.reduceAdd, ite_true, pair_first]
  rw [dif_neg (by omega : ¬ (240 ≤ b.val ∧ b.val < 248))]

theorem query_squeeze (blocks : Fin 8 → State) (j : Fin 8) :
    oracle blocks (squeeze (bytes (code ⟨240+j.val, by omega⟩))) = blocks j := by
  have hj := j.isLt
  simp only [squeeze, oracle, List.length_append, bytes_length, List.length_singleton,
    Nat.reduceAdd, ite_true, pair_first]
  rw [dif_pos (by omega : 240 ≤ 240+j.val ∧ 240+j.val < 248)]
  simp only [pair_tag, ite_true]
  apply congrArg blocks
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

theorem query_advance (blocks : Fin 8 → State) (j : Fin 8) :
    oracle blocks (advance (bytes (code ⟨240+j.val, by omega⟩))) = code ⟨241+j.val, by omega⟩ := by
  have hj := j.isLt
  simp only [advance, oracle, List.length_append, bytes_length, List.length_singleton,
    Nat.reduceAdd, ite_true, pair_first]
  rw [dif_pos (by omega : 240 ≤ 240+j.val ∧ 240+j.val < 248)]
  simp only [pair_tag]
  simp only [show (2 : Fin 256) ≠ 1 by decide, ite_false, ite_true]
  apply congrArg code
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

/-- Consistency includes all repeated transcript and Merkle addresses. It
follows from a single explicit total function, without an injectivity premise. -/
theorem repeated_answer (blocks : Fin 8 → State) (a b : Bytes) (h : a = b) :
    oracle blocks a = oracle blocks b := congrArg (oracle blocks) h

#print axioms code_injective
#print axioms pair_first
#print axioms pair_tag
#print axioms absorb_answer
#print axioms ordinary_pair
#print axioms query_squeeze
#print axioms query_advance
#print axioms repeated_answer
end AspisRefine.HonestOracle

```

## AspisHonestOracleRows

Source SHA256 `e2a7b73de7a1c12b72983bf9d9b8355a053ec162e12109e2dbdb2bc29f2fccef`; clean attempt `P1-PARSE-r29-rows4`.

`lean/refine/AspisHonestOracleRows.lean:18`

```lean
theorem label_value (i : Nat) (hi : i < 40) :
    (SelectedTranscriptParams.label i).val = 160+i
```

`lean/refine/AspisHonestOracleRows.lean:23`

```lean
theorem ordinary_absorbed (i : Nat) (hi : i < 40) (hq : i ≠ 31) :
    absorbed (SelectedTranscriptParams.label i) = code (SelectedTranscriptParams.label i)
```

`lean/refine/AspisHonestOracleRows.lean:30`

```lean
theorem ordinary_squeeze_distinct (i j : Nat) (hi : i < 40) (hj : j < 40)
    (iq : i ≠ 31) (jq : j ≠ 31) (hne : i ≠ j) :
    squeeze (bytes (absorbed (SelectedTranscriptParams.label i))) ≠
      squeeze (bytes (absorbed (SelectedTranscriptParams.label j)))
```

`lean/refine/AspisHonestOracleRows.lean:41`

```lean
theorem ordinary_row (blocks : Fin 8 → State) (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D])
      i P (.payload m)).toProgram).2 =
      (.ordinary (SelectedTranscriptParams.params.σ i 0), 0)
```

`lean/refine/AspisHonestOracleRows.lean:66`

```lean
theorem query_path (p : Params M Cv L) (blocks : Fin 8 → State) (j : Nat) (hj : j ≤ 8) :
    QuerySampler.state p (bounded blocks) (code 240) j = code ⟨240+j, by omega⟩
```

`lean/refine/AspisHonestOracleRows.lean:80`

```lean
theorem query_blocks (p : Params M Cv L) (blocks : Fin 8 → State) :
    QueryStateList.blocks p (bounded blocks)
      (QuerySampler.state p (bounded blocks) (code 240)) 8 = List.ofFn blocks
```

`lean/refine/AspisHonestOracleRows.lean:95`

```lean
theorem row31_blocks (blocks : Fin 8 → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    AcceptedQuery.rowBlocks SelectedTranscriptParams.params (bounded blocks) P m = List.ofFn blocks
```

Complete definitions and proof context:

```lean
import AspisHonestOracle
import R1SelectedTranscriptParams

/-! Actual ordinary sampler answers at any reached prefix, and the actual
row-31 eight-state chain of the same total oracle. No run equation is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOracleRows
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open FS FS2 FS2.Duplex AspisR1 HonestOracle
attribute [local instance] Classical.propDecidable

variable {M Cv : Type} {L : Nat}

def bounded (blocks : Fin 8 → State) : Addr L → State := fun a => oracle blocks a.toBytes

theorem label_value (i : Nat) (hi : i < 40) :
    (SelectedTranscriptParams.label i).val = 160+i := by
  unfold SelectedTranscriptParams.label
  exact Nat.mod_eq_of_lt (by omega)

theorem ordinary_absorbed (i : Nat) (hi : i < 40) (hq : i ≠ 31) :
    absorbed (SelectedTranscriptParams.label i) = code (SelectedTranscriptParams.label i) := by
  have hv := label_value i hi
  have hn : SelectedTranscriptParams.label i ≠ 191 := by
    intro h; have := congrArg Fin.val h; change (SelectedTranscriptParams.label i).val = 191 at this; omega
  simp only [absorbed, if_neg hn]

theorem ordinary_squeeze_distinct (i j : Nat) (hi : i < 40) (hj : j < 40)
    (iq : i ≠ 31) (jq : j ≠ 31) (hne : i ≠ j) :
    squeeze (bytes (absorbed (SelectedTranscriptParams.label i))) ≠
      squeeze (bytes (absorbed (SelectedTranscriptParams.label j))) := by
  rw [ordinary_absorbed i hi iq, ordinary_absorbed j hj jq]
  intro h
  have hb := code_injective (AspisV8R19.UniformStateFirstHit.bytes_injective (squeeze_injective h))
  have hv := congrArg Fin.val hb
  rw [label_value i hi, label_value j hj] at hv
  omega

theorem ordinary_row (blocks : Fin 8 → State) (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D])
      i P (.payload m)).toProgram).2 =
      (.ordinary (SelectedTranscriptParams.params.σ i 0), 0) := by
  rw [UnifiedSampler.row_ordinary _ _ i h0 h26 h31, DuplexSamplers.plain_eval]
  have ha : bounded blocks (UnifiedSampler.absorb SelectedTranscriptParams.params i P m) =
      absorbed (SelectedTranscriptParams.label i) := by
    simp only [bounded, UnifiedSampler.absorb, absorbA, Addr.toBytes_ofBytes]
    exact absorb_answer blocks _ _ _
  simp only [ha, ordinary_absorbed i (by omega) h31]
  have hs : bounded blocks (squeezeA SelectedTranscriptParams.params
      (code (SelectedTranscriptParams.label i))) = 0 := by
    simp only [bounded, squeezeA, Addr.toBytes_ofBytes, squeeze]
    exact ordinary_pair blocks _ (by rw [label_value i (by omega)]; omega) 1
  have hx : bounded blocks (advanceA SelectedTranscriptParams.params
      (code (SelectedTranscriptParams.label i))) = 0 := by
    simp only [bounded, advanceA, Addr.toBytes_ofBytes, advance]
    exact ordinary_pair blocks _ (by rw [label_value i (by omega)]; omega) 2
  rw [hs,hx]
  rfl

theorem query_path (p : Params M Cv L) (blocks : Fin 8 → State) (j : Nat) (hj : j ≤ 8) :
    QuerySampler.state p (bounded blocks) (code 240) j = code ⟨240+j, by omega⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [QuerySampler.state, ih (by omega)]
    simp only [bounded, advanceA, Addr.toBytes_ofBytes]
    have he : (⟨241+j,by omega⟩ : Fin 256) = ⟨240+(j+1),by omega⟩ := by
      apply Fin.ext
      change 241+j = 240+(j+1)
      omega
    rw [← he]
    exact query_advance blocks ⟨j,by omega⟩

theorem query_blocks (p : Params M Cv L) (blocks : Fin 8 → State) :
    QueryStateList.blocks p (bounded blocks)
      (QuerySampler.state p (bounded blocks) (code 240)) 8 = List.ofFn blocks := by
  unfold QueryStateList.blocks
  have hr : List.range 8 = List.ofFn (fun i : Fin 8 => i.val) := by
    symm
    exact List.ofFn_getElem (xs := List.range 8)
  rw [hr, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_def]
  rw [query_path p blocks j.val (by omega)]
  simp only [bounded, squeezeA, Addr.toBytes_ofBytes]
  exact query_squeeze blocks j

theorem row31_blocks (blocks : Fin 8 → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    AcceptedQuery.rowBlocks SelectedTranscriptParams.params (bounded blocks) P m = List.ofFn blocks := by
  unfold AcceptedQuery.rowBlocks
  have ha : bounded blocks (UnifiedSampler.absorb SelectedTranscriptParams.params 31 P m) = code 240 := by
    simp only [bounded, UnifiedSampler.absorb, absorbA, Addr.toBytes_ofBytes]
    rw [absorb_answer]
    rfl
  rw [ha]
  exact query_blocks _ blocks

#print axioms label_value
#print axioms ordinary_absorbed
#print axioms ordinary_squeeze_distinct
#print axioms ordinary_row
#print axioms query_path
#print axioms query_blocks
#print axioms row31_blocks
end AspisRefine.HonestOracleRows

```

## AspisHonestOracleSchedule

Source SHA256 `c15d01122d0c24c4324cc2cce5c84d71a1d0a77ff7136e8303541712ac9db3b9`; clean attempt `P1-PARSE-r29-schedule4`.

`lean/refine/AspisHonestOracleSchedule.lean:15`

```lean
theorem sampler_value (blocks : Fin 8 → State) (i : Nat)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    (eval (oracle blocks) (LiteralByteSampler.samp i P m).toProgram).2 =
      (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
        (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
        i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m)).toProgram).2
```

`lean/refine/AspisHonestOracleSchedule.lean:24`

```lean
theorem ordinary_literal (blocks : Fin 8 → State) (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (payload : SelectedTranscriptParams.Message) (hm : LiteralTranscript.erase m = .payload payload) :
    (eval (oracle blocks) (LiteralByteSampler.samp i P m).toProgram).2 =
      (.ordinary (SelectedTranscriptParams.params.σ i 0), 0)
```

`lean/refine/AspisHonestOracleSchedule.lean:37`

```lean
theorem initial_bounded (blocks : Fin 8 → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (root : State) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      0 P (.initial root)).toProgram).2 = (.ordinary 0,0)
```

`lean/refine/AspisHonestOracleSchedule.lean:62`

```lean
theorem reseed_bounded (blocks : Fin 8 → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      26 P (.payload m)).toProgram).2 =
      (.ordinary (SelectedTranscriptParams.params.σ 26 0),
        oracle blocks (OpeningReseedFrame.frame P.statement.tag 0))
```

`lean/refine/AspisHonestOracleSchedule.lean:86`

```lean
theorem initial_literal (blocks : Fin 8 → State) (P : LiteralTranscript.Prefix)
    (root : State) (word : LiteralTranscript.C1Word) :
    (eval (oracle blocks) (LiteralByteSampler.samp 0 P (.initial root word)).toProgram).2 = (.ordinary 0,0)
```

Complete definitions and proof context:

```lean
import AspisHonestZeroChallenge
import R1LiteralByteSampler

/-! Chosen answers at the literal byte sampler, including initialization and
reseed. The ordinary theorem covers the actual final rows 33--39 as well. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOracleSchedule
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open FS FS2 FS2.Duplex AspisR1 HonestOracle HonestOracleRows HonestZeroChallenge
attribute [local instance] Classical.propDecidable


theorem sampler_value (blocks : Fin 8 → State) (i : Nat)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    (eval (oracle blocks) (LiteralByteSampler.samp i P m).toProgram).2 =
      (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
        (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
        i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m)).toProgram).2 := by
  rw [LiteralByteSampler.eval_eq]
  rfl

theorem ordinary_literal (blocks : Fin 8 → State) (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (payload : SelectedTranscriptParams.Message) (hm : LiteralTranscript.erase m = .payload payload) :
    (eval (oracle blocks) (LiteralByteSampler.samp i P m).toProgram).2 =
      (.ordinary (SelectedTranscriptParams.params.σ i 0), 0) := by
  rw [LiteralByteSampler.eval_eq]
  change (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
    i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m)).toProgram).2 = _
  rw [hm]
  exact ordinary_row blocks i hi h0 h26 h31 _ payload

theorem initial_bounded (blocks : Fin 8 → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (root : State) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      0 P (.initial root)).toProgram).2 = (.ordinary 0,0) := by
  rw [UnifiedSampler.row_zero, DuplexSamplers.initial_eval]
  have ha (st : State) : bounded blocks (PublicInitFrame.row0 SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D]) st) = code 160 := by
    simp only [bounded, PublicInitFrame.row0, absorbA, Addr.toBytes_ofBytes]
    rw [absorb_answer]
    rfl
  simp only [ha]
  have hs : bounded blocks (squeezeA SelectedTranscriptParams.params (code 160)) = 0 := by
    simp only [bounded,squeezeA,Addr.toBytes_ofBytes,squeeze]
    exact ordinary_pair blocks 160 (by omega) 1
  have hx : bounded blocks (advanceA SelectedTranscriptParams.params (code 160)) = 0 := by
    simp only [bounded,advanceA,Addr.toBytes_ofBytes,advance]
    exact ordinary_pair blocks 160 (by omega) 2
  rw [hs,hx,SelectedTranscriptParams.params_sigma,
    SelectedChallengeMap.semantic_row 0 (by omega),semChal_zero]
  rfl

/-- Row 26's extra reseed remains an actual query to the same oracle. Its
continuation is retained explicitly; the next absorb answer is prefix-total. -/
theorem reseed_bounded (blocks : Fin 8 → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      26 P (.payload m)).toProgram).2 =
      (.ordinary (SelectedTranscriptParams.params.σ 26 0),
        oracle blocks (OpeningReseedFrame.frame P.statement.tag 0)) := by
  rw [UnifiedSampler.row_reseed,DuplexSamplers.reseeded_eval]
  have ha : bounded blocks (UnifiedSampler.absorb SelectedTranscriptParams.params 26
      P m) = code 186 := by
    simp only [bounded,UnifiedSampler.absorb,absorbA,Addr.toBytes_ofBytes]
    rw [absorb_answer]
    rfl
  simp only [ha]
  have hs : bounded blocks (squeezeA SelectedTranscriptParams.params (code 186)) = 0 := by
    simp only [bounded,squeezeA,Addr.toBytes_ofBytes,squeeze]
    exact ordinary_pair blocks 186 (by omega) 1
  have hx : bounded blocks (advanceA SelectedTranscriptParams.params (code 186)) = 0 := by
    simp only [bounded,advanceA,Addr.toBytes_ofBytes,advance]
    exact ordinary_pair blocks 186 (by omega) 2
  rw [hs,hx]
  simp only [TranscriptView.liftChallenge,bounded,OpeningReseedFrame.addr,Addr.toBytes_ofBytes]

theorem initial_literal (blocks : Fin 8 → State) (P : LiteralTranscript.Prefix)
    (root : State) (word : LiteralTranscript.C1Word) :
    (eval (oracle blocks) (LiteralByteSampler.samp 0 P (.initial root word)).toProgram).2 = (.ordinary 0,0) := by
  rw [sampler_value]
  exact initial_bounded blocks (LiteralTranscript.erasePrefix P) root

#print axioms sampler_value
#print axioms ordinary_literal
#print axioms initial_bounded
#print axioms initial_literal
#print axioms reseed_bounded
end AspisRefine.HonestOracleSchedule

```

## AspisHonestPackedOpenings

Source SHA256 `0b56ab14b6c0000c5a15f5caa4a9af3f86da5ad97e7f1d48d1be0044c1937607`; clean attempt `P1-PARSE-r29-packed2`.

`lean/refine/AspisHonestPackedOpenings.lean:27`

```lean
theorem block_length (pos : Fin 22) : (block c1 c2 v s pos).length = 832
```

`lean/refine/AspisHonestPackedOpenings.lean:31`

```lean
theorem block_parts (pos : Fin 22) :
    let b
```

`lean/refine/AspisHonestPackedOpenings.lean:44`

```lean
theorem region_length : (region c1 c2 v s).length = 22*832
```

`lean/refine/AspisHonestPackedOpenings.lean:48`

```lean
theorem opening_read (front extra : Bytes) (hf : front.length = 10055)
    (semantic : List Bytes) (pos : Fin 22) :
    opening ⟨front ++ region c1 c2 v s ++ extra, semantic⟩ pos.val = block c1 c2 v s pos
```

`lean/refine/AspisHonestPackedOpenings.lean:56`

```lean
theorem leaf_read (front extra : Bytes) (hf : front.length = 10055)
    (semantic : List Bytes) (pos : Fin 22) (kind : Fin 3) :
    leaf ⟨front ++ region c1 c2 v s ++ extra, semantic⟩ kind.val pos.val =
      preimage c1 c2 v s kind.val (index HonestMergedOrder.queries kind.val pos.val)
```

Complete definitions and proof context:

```lean
import AspisHonestStoredSlices
import R1MixedLeafEncoding
import R1FoldedLeafCodec

/-! Actual packed C1/C2/folded codecs in the stored 832-byte opening.
The payload families are full committed data, independent of query positions. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPackedOpenings
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open MixedLeafEncoding FoldedLeafCodec

variable (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
  (v : Nat → Folded) (s : Nat → Nat → State)

def preimage (kind i : Nat) : Bytes :=
  if kind = 0 then BinMerkle32Leaf.leafInput 0x71 (encodeC1 (c1 i)) (bytes (s 0 i))
  else if kind = 1 then BinMerkle32Leaf.leafInput 0xf1 (encodeC2 (c2 i)) (bytes (s 1 i))
  else BinMerkle32Leaf.leafInput 0x72 (encodeFolded (v i)) (bytes (s 2 i))

def block (pos : Fin 22) : Bytes :=
  encodeC1 (c1 (4*pos.val)) ++ encodeC2 (c2 (4*pos.val)) ++
    bytes (s 0 (4*pos.val)) ++ bytes (s 1 (4*pos.val)) ++
    encodeFolded (v pos.val) ++ bytes (s 2 pos.val)

theorem block_length (pos : Fin 22) : (block c1 c2 v s pos).length = 832 := by
  simp only [block, List.length_append, encodeC1_length, encodeC2_length,
    encodeFolded_length, bytes_length]

theorem block_parts (pos : Fin 22) :
    let b := block c1 c2 v s pos
    b.take 480 = encodeC1 (c1 (4*pos.val)) ∧
    slice b 480 128 = encodeC2 (c2 (4*pos.val)) ∧
    slice b 608 32 = bytes (s 0 (4*pos.val)) ∧
    slice b 640 32 = bytes (s 1 (4*pos.val)) ∧
    slice b 672 128 = encodeFolded (v pos.val) ∧
    slice b 800 32 = bytes (s 2 pos.val) := by
  simp [block, slice, List.append_assoc, List.drop_append, List.take_append,
    encodeC1_length, encodeC2_length, encodeFolded_length, bytes_length]

def region : Bytes := (List.ofFn (block c1 c2 v s)).flatten

theorem region_length : (region c1 c2 v s).length = 22*832 := by
  simp only [region, List.length_flatten, List.map_ofFn, Function.comp_def, block_length]
  simp

theorem opening_read (front extra : Bytes) (hf : front.length = 10055)
    (semantic : List Bytes) (pos : Fin 22) :
    opening ⟨front ++ region c1 c2 v s ++ extra, semantic⟩ pos.val = block c1 c2 v s pos := by
  unfold opening
  have off : 10055 + pos.val*832 = front.length + pos.val*832 := by rw [hf]
  simp only [slice, off, List.append_assoc, ← List.drop_drop, List.drop_left]
  exact HonestStoredSlices.ofFn_chunk (block c1 c2 v s) 832 (block_length c1 c2 v s) pos extra

theorem leaf_read (front extra : Bytes) (hf : front.length = 10055)
    (semantic : List Bytes) (pos : Fin 22) (kind : Fin 3) :
    leaf ⟨front ++ region c1 c2 v s ++ extra, semantic⟩ kind.val pos.val =
      preimage c1 c2 v s kind.val (index HonestMergedOrder.queries kind.val pos.val) := by
  have parts := block_parts c1 c2 v s pos
  unfold leaf
  rw [opening_read c1 c2 v s front extra hf semantic pos,
    HonestMergedOrder.index_read kind.val pos.val pos.isLt]
  fin_cases kind <;> simp_all [preimage]

#print axioms block_length
#print axioms block_parts
#print axioms region_length
#print axioms opening_read
#print axioms leaf_read
end AspisRefine.HonestPackedOpenings

```

## AspisHonestQueryDecode

Source SHA256 `0b2d975f235af739a20f7b80cfb3e09eff0c175d265faf5330f0a10f6fc0ff13`; clean attempt `P1-PARSE-r29-decode2`.

`lean/refine/AspisHonestQueryDecode.lean:15`

```lean
theorem collected : collect 8 R0C.V3.Q22.q0 (List.ofFn block) = ⟨queryPrefix 22,22⟩
```

`lean/refine/AspisHonestQueryDecode.lean:22`

```lean
theorem actual_result
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded block) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) 31 P (.payload m)).toProgram).2.1 =
      .queries (.ok (queryPrefix 22))
```

`lean/refine/AspisHonestQueryDecode.lean:37`

```lean
theorem chosen_enumeration :
    List.ofFn (fun j : Fin 22 => (HonestMergedOrder.queries j).val) = queryPrefix 22
```

`lean/refine/AspisHonestQueryDecode.lean:44`

```lean
theorem decode_chosen : LiteralQueryRead.decode (queryPrefix 22) = some HonestMergedOrder.queries
```

Complete definitions and proof context:

```lean
import AspisHonestQuerySuccess
import AspisHonestMergedOrder

/-! The actual successful sampler returns exactly the vector authenticated by
all three constructed merged slots, preserving its original query order. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestQueryDecode
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.Q22WordScan
open FS FS2 FS2.Duplex AspisR1
open HonestQueryWords HonestQueryScan HonestQuerySuccess HonestOracleRows AcceptedQuery
attribute [local instance] Classical.propDecidable

theorem collected : collect 8 R0C.V3.Q22.q0 (List.ofFn block) = ⟨queryPrefix 22,22⟩ := by
  have outer : List.ofFn block = block 0 :: block 1 :: block 2 ::
      List.ofFn (fun j : Fin 5 => block ⟨j.val+3, by omega⟩) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    rfl
  rw [outer, collect_three]

theorem actual_result
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded block) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) 31 P (.payload m)).toProgram).2.1 =
      .queries (.ok (queryPrefix 22)) := by
  rw [UnifiedSampler.row_query, QuerySamplerBridge.output]
  change TranscriptView.Value.queries (QueryFirstRead.result SelectedTranscriptParams.params (bounded block) _).1 = _
  unfold QueryFirstRead.result
  rw [scanOut_finish _ _ _ _ _ (by simp [QueryStateList.advances])]
  change TranscriptView.Value.queries (finish (collect 8 R0C.V3.Q22.q0
    (AcceptedQuery.rowBlocks SelectedTranscriptParams.params (bounded block) P m))) = _
  rw [row31_blocks, collected]
  simp only [finish, queryPrefix_length, ite_true]

theorem chosen_enumeration :
    List.ofFn (fun j : Fin 22 => (HonestMergedOrder.queries j).val) = queryPrefix 22 := by
  have hr : List.range 22 = List.ofFn (fun j : Fin 22 => j.val) := by
    symm
    exact List.ofFn_getElem (xs := List.range 22)
  simp only [queryPrefix, hr, List.map_ofFn, Function.comp_def, HonestMergedOrder.queries]

theorem decode_chosen : LiteralQueryRead.decode (queryPrefix 22) = some HonestMergedOrder.queries := by
  have nd : (queryPrefix 22).Nodup := by
    unfold queryPrefix
    exact List.Nodup.map (by intro a b h; change 4*a=4*b at h; omega) (List.nodup_range)
  have shape : (queryPrefix 22).Nodup ∧ (queryPrefix 22).length = 22 ∧
      ∀ x ∈ queryPrefix 22, x < 262144 := by
    refine ⟨nd,queryPrefix_length 22,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hj
    omega
  cases hd : LiteralQueryRead.decode (queryPrefix 22) with
  | none => simp only [LiteralQueryRead.decode, dif_pos shape, reduceCtorEq] at hd
  | some q =>
    have en := (LiteralQueryRead.decode_success _ q hd).1
    have he : q = HonestMergedOrder.queries := by
      funext j
      apply Fin.ext
      exact congrFun (List.ofFn_injective (en.trans chosen_enumeration.symm)) j
    exact congrArg some he

#print axioms collected
#print axioms actual_result
#print axioms chosen_enumeration
#print axioms decode_chosen
end AspisRefine.HonestQueryDecode

```

## AspisHonestQueryScan

Source SHA256 `9d0ccec189be41ac7c2fc5be693724486971da7c92644bd5d839dc4165841338`; clean attempt `P1-PARSE-r29-scan3`.

`lean/refine/AspisHonestQueryScan.lean:12`

```lean
theorem queryPrefix_length (n : Nat) : (queryPrefix n).length = n
```

`lean/refine/AspisHonestQueryScan.lean:15`

```lean
theorem queryPrefix_keep (n : Nat) : keep (queryPrefix n) (4*n) = queryPrefix (n+1)
```

`lean/refine/AspisHonestQueryScan.lean:24`

```lean
theorem segment_cons (n m : Nat) : segment n (m+1) = 4*n :: segment (n+1) m
```

`lean/refine/AspisHonestQueryScan.lean:27`

```lean
theorem grow (n m : Nat) (bound : n+m ≤ 22) :
    scan ⟨queryPrefix n,n⟩ (segment n m) = (⟨queryPrefix (n+m),n+m⟩,false)
```

`lean/refine/AspisHonestQueryScan.lean:38`

```lean
theorem scan_append (q : ScanState) (xs ys : List Nat) :
    scan q (xs++ys) = if (scan q xs).2 then scan q xs else scan (scan q xs).1 ys
```

`lean/refine/AspisHonestQueryScan.lean:48`

```lean
theorem segment_append (n a b : Nat) : segment n (a+b) = segment n a ++ segment (n+a) b
```

`lean/refine/AspisHonestQueryScan.lean:53`

```lean
theorem third_block : scan ⟨queryPrefix 16,16⟩ (segment 16 8) = (⟨queryPrefix 22,22⟩,true)
```

Complete definitions and proof context:

```lean
import AspisHonestQueryWords

/-! Shape proofs for growing a distinct query queryPrefix. No concrete scanner
recurrence is evaluated. -/
set_option autoImplicit false
namespace AspisRefine.HonestQueryScan
open AspisV8R19.Q22WordScan

def queryPrefix (n : Nat) : List Nat := (List.range n).map (4*·)
def segment (n m : Nat) : List Nat := (List.range' n m).map (4*·)

theorem queryPrefix_length (n : Nat) : (queryPrefix n).length = n := by
  simp only [queryPrefix, List.length_map, List.length_range]

theorem queryPrefix_keep (n : Nat) : keep (queryPrefix n) (4*n) = queryPrefix (n+1) := by
  have hn : 4*n ∉ queryPrefix n := by
    intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    omega
  rw [keep, if_neg hn]
  simp only [queryPrefix, List.range_succ, List.map_append, List.map_singleton]

theorem segment_cons (n m : Nat) : segment n (m+1) = 4*n :: segment (n+1) m := by
  simp only [segment, List.range', List.map_cons, Nat.add_comm n 1]

theorem grow (n m : Nat) (bound : n+m ≤ 22) :
    scan ⟨queryPrefix n,n⟩ (segment n m) = (⟨queryPrefix (n+m),n+m⟩,false) := by
  induction m generalizing n with
  | zero => simp only [segment, List.range', List.map_nil, scan, Nat.add_zero]
  | succ m ih =>
    have stop : ¬ ((queryPrefix n).length = 22 ∨ n = 64) := by rw [queryPrefix_length]; omega
    rw [segment_cons, scan, if_neg stop]
    simp only [queryPrefix_keep]
    have h := ih (n+1) (by omega)
    simpa only [show n+1+m = n+(m+1) by omega] using h

theorem scan_append (q : ScanState) (xs ys : List Nat) :
    scan q (xs++ys) = if (scan q xs).2 then scan q xs else scan (scan q xs).1 ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, scan]
    split
    · simp
    · exact ih _

theorem segment_append (n a b : Nat) : segment n (a+b) = segment n a ++ segment (n+a) b := by
  simp only [segment, ← List.range'_append_1, List.map_append]

/-- The first two blocks finish at a boundary without detecting completion.
The third block detects the 22-query queryPrefix before reading its seventh word. -/
theorem third_block : scan ⟨queryPrefix 16,16⟩ (segment 16 8) = (⟨queryPrefix 22,22⟩,true) := by
  rw [show (8:Nat)=6+2 by omega, segment_append, scan_append, grow 16 6 (by omega)]
  simp only [Bool.false_eq_true, ite_false]
  rw [segment_cons]
  exact scan_complete _ _ _ (queryPrefix_length 22)

#print axioms queryPrefix_length
#print axioms queryPrefix_keep
#print axioms segment_cons
#print axioms grow
#print axioms scan_append
#print axioms segment_append
#print axioms third_block
end AspisRefine.HonestQueryScan

```

## AspisHonestQuerySuccess

Source SHA256 `a9e191d7baf60770c381bf77da9b1dcc96e29287a25433afdb511167ec4fcf42`; clean attempt `P1-PARSE-r29-success2`.

`lean/refine/AspisHonestQuerySuccess.lean:14`

```lean
theorem words_segment (b : Fin 8) : words 18 (block b) = HonestQueryScan.segment (8*b.val) 8
```

`lean/refine/AspisHonestQuerySuccess.lean:18`

```lean
theorem collect_three (rest : List State) :
    collect 8 R0C.V3.Q22.q0 (block 0 :: block 1 :: block 2 :: rest) = ⟨queryPrefix 22,22⟩
```

`lean/refine/AspisHonestQuerySuccess.lean:37`

```lean
theorem chosen_good : GoodBlocks (List.ofFn block)
```

`lean/refine/AspisHonestQuerySuccess.lean:45`

```lean
theorem actual_good
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    GoodBlocks (AcceptedQuery.rowBlocks SelectedTranscriptParams.params (bounded block) P m)
```

`lean/refine/AspisHonestQuerySuccess.lean:53`

```lean
theorem actual_success
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    ∃ is st, (eval (bounded block) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) 31 P (.payload m)).toProgram).2 =
      (.queries (.ok is),st) ∧ is.length=22 ∧ is.Nodup ∧ (∀ x ∈ is, x<262144)
```

Complete definitions and proof context:

```lean
import AspisHonestQueryScan

/-! The chosen blocks really pass the unchanged capped sampler and are the
actual eight blocks of the explicit oracle, for every row-31 prefix/message. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestQuerySuccess
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.SamplerWords
open AspisV8R19.Q22WordScan AspisV8R19.MemoizedProgramLaw
open FS FS2 FS2.Duplex AspisR1 HonestQueryWords HonestQueryScan AcceptedQuery
open HonestOracleRows


theorem words_segment (b : Fin 8) : words 18 (block b) = HonestQueryScan.segment (8*b.val) 8 := by
  rw [words_read]
  simp only [HonestQueryScan.segment, List.range'_eq_map_range]

theorem collect_three (rest : List State) :
    collect 8 R0C.V3.Q22.q0 (block 0 :: block 1 :: block 2 :: rest) = ⟨queryPrefix 22,22⟩ := by
  have h0 : scan R0C.V3.Q22.q0 (words 18 (block 0)) = (⟨queryPrefix 8,8⟩,false) := by
    rw [words_segment]
    exact grow 0 8 (by omega)
  have h1 : scan ⟨queryPrefix 8,8⟩ (words 18 (block 1)) = (⟨queryPrefix 16,16⟩,false) := by
    rw [words_segment]
    exact grow 8 8 (by omega)
  have h2 : scan ⟨queryPrefix 16,16⟩ (words 18 (block 2)) = (⟨queryPrefix 22,22⟩,true) := by
    rw [words_segment]
    exact third_block
  rw [collect]
  simp only [show R0C.V3.Q22.q0.draws < 64 from by decide, ite_true, h0, Bool.false_eq_true, ite_false]
  rw [collect]
  simp only [show (8:Nat)<64 from by omega, ite_true, h1, Bool.false_eq_true, ite_false]
  rw [collect]
  simp only [show (16:Nat)<64 from by omega, ite_true, h2]

/-- Expand only the three outer block constructors, never the word scanner. -/
theorem chosen_good : GoodBlocks (List.ofFn block) := by
  have outer : List.ofFn block = block 0 :: block 1 :: block 2 ::
      List.ofFn (fun j : Fin 5 => block ⟨j.val+3, by omega⟩) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    rfl
  rw [GoodBlocks, outer, collect_three, queryPrefix_length]

/-- This is GoodBlocks on H's actual blocks, not on an independent vector. -/
theorem actual_good
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    GoodBlocks (AcceptedQuery.rowBlocks SelectedTranscriptParams.params (bounded block) P m) := by
  rw [row31_blocks]
  exact chosen_good


theorem actual_success
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    ∃ is st, (eval (bounded block) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) 31 P (.payload m)).toProgram).2 =
      (.queries (.ok is),st) ∧ is.length=22 ∧ is.Nodup ∧ (∀ x ∈ is, x<262144) :=
  (row31_success_iff _ _ _ P m).mpr (actual_good P m)

#print axioms words_segment
#print axioms collect_three
#print axioms chosen_good
#print axioms actual_good
#print axioms actual_success
end AspisRefine.HonestQuerySuccess

```

## AspisHonestQueryWords

Source SHA256 `446d6c2689504376e986e55433a2550093882903da70362a1e555244063ea4ef`; clean attempt `P1-PARSE-r29-words1`.

`lean/refine/AspisHonestQueryWords.lean:12`

```lean
theorem word_read (b j : Fin 8) : word (block b) j = 4*(8*b.val+j.val)
```

`lean/refine/AspisHonestQueryWords.lean:21`

```lean
theorem words_read (b : Fin 8) :
    words 18 (block b) = ((List.range 8).map (fun j => 8*b.val+j)).map (4*·)
```

Complete definitions and proof context:

```lean
import AspisHonestOracleRows

/-! Eight chosen blocks, whose u32 words enumerate 4*i. Only symbolic byte
arithmetic is used; the scanner is treated in a separate shape lemma. -/
set_option autoImplicit false
namespace AspisRefine.HonestQueryWords
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.SamplerWords

def block (b : Fin 8) : State := fun j =>
  if j.val % 4 = 0 then ⟨4*(8*b.val+j.val/4), by have := b.isLt; have := j.isLt; omega⟩ else 0

theorem word_read (b j : Fin 8) : word (block b) j = 4*(8*b.val+j.val) := by
  have h0 : (4*j.val)%4 = 0 := by omega
  have h1 : (4*j.val+1)%4 ≠ 0 := by omega
  have h2 : (4*j.val+2)%4 ≠ 0 := by omega
  have h3 : (4*j.val+3)%4 ≠ 0 := by omega
  have hd : (4*j.val)/4 = j.val := by omega
  simp only [word, block, h0, h1, h2, h3, ite_true, ite_false, hd]
  simp

theorem words_read (b : Fin 8) :
    words 18 (block b) = ((List.range 8).map (fun j => 8*b.val+j)).map (4*·) := by
  unfold words
  have h (j : Fin 8) : masked 18 (word (block b) j) = 4*(8*b.val+j.val) := by
    rw [word_read, masked_eq_mod]
    apply Nat.mod_eq_of_lt
    have := b.isLt
    have := j.isLt
    change 4*(8*b.val+j.val) < 262144
    omega
  simp_rw [h]
  have hr : List.range 8 = List.ofFn (fun j : Fin 8 => j.val) := by
    symm
    exact List.ofFn_getElem (xs := List.range 8)
  rw [hr]
  simp only [List.map_ofFn, Function.comp_def]

#print axioms word_read
#print axioms words_read
end AspisRefine.HonestQueryWords

```

## AspisHonestStoredSlices

Source SHA256 `6e7a874c30301aefab8c506b18508564570d13d094b45700a550d717bb1fb531`; clean attempt `P1-PARSE-r29-slices2`.

`lean/refine/AspisHonestStoredSlices.lean:10`

```lean
theorem middle (a b c : Bytes) : slice (a ++ b ++ c) a.length b.length = b
```

`lean/refine/AspisHonestStoredSlices.lean:13`

```lean
theorem before_suffix (a b : Bytes) (off n : Nat) (bound : off+n ≤ a.length) :
    slice (a ++ b) off n = slice a off n
```

`lean/refine/AspisHonestStoredSlices.lean:20`

```lean
theorem chunk (bs : List Bytes) (width : Nat) (sizes : ∀ b ∈ bs, b.length = width)
    (i : Nat) (hi : i < bs.length) (extra : Bytes) :
    slice (bs.flatten ++ extra) (i*width) width = bs[i]
```

`lean/refine/AspisHonestStoredSlices.lean:40`

```lean
theorem ofFn_chunk {n : Nat} (b : Fin n → Bytes) (width : Nat)
    (sizes : ∀ i, (b i).length = width) (i : Fin n) (extra : Bytes) :
    slice ((List.ofFn b).flatten ++ extra) (i.val*width) width = b i
```

Complete definitions and proof context:

```lean
import AspisHonestMergedOrder

/-! Symbolic byte layout lemmas. No concrete stored proof is reduced. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredSlices
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1.OraclePortCompactDraft

theorem middle (a b c : Bytes) : slice (a ++ b ++ c) a.length b.length = b := by
  rw [slice, List.append_assoc, List.drop_left, List.take_left]

theorem before_suffix (a b : Bytes) (off n : Nat) (bound : off+n ≤ a.length) :
    slice (a ++ b) off n = slice a off n := by
  simp only [slice, List.drop_append, List.take_append]
  have h : n ≤ (a.drop off).length := by simp only [List.length_drop]; omega
  rw [Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]

/-- The n-th fixed-width chunk, with arbitrary suffix. -/
theorem chunk (bs : List Bytes) (width : Nat) (sizes : ∀ b ∈ bs, b.length = width)
    (i : Nat) (hi : i < bs.length) (extra : Bytes) :
    slice (bs.flatten ++ extra) (i*width) width = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    have hb := sizes b (by simp)
    have ht : ∀ b ∈ bs, b.length = width := fun x hx => sizes x (by simp [hx])
    cases i with
    | zero =>
      simp only [Nat.zero_mul, slice, List.drop_zero, List.flatten_cons, List.append_assoc,
        List.getElem_cons_zero]
      rw [← hb, List.take_left]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      have hs : (i+1)*width = b.length + i*width := by rw [Nat.add_mul, Nat.one_mul, hb, Nat.add_comm]
      simp only [List.flatten_cons, List.append_assoc, slice, hs, ← List.drop_drop,
        List.drop_left, List.getElem_cons_succ]
      exact ih ht i hi'

theorem ofFn_chunk {n : Nat} (b : Fin n → Bytes) (width : Nat)
    (sizes : ∀ i, (b i).length = width) (i : Fin n) (extra : Bytes) :
    slice ((List.ofFn b).flatten ++ extra) (i.val*width) width = b i := by
  have h := chunk (List.ofFn b) width (by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact sizes j) i.val (by simpa using i.isLt) extra
  simpa using h

#print axioms middle
#print axioms before_suffix
#print axioms chunk
#print axioms ofFn_chunk
end AspisRefine.HonestStoredSlices

```

## AspisHonestZeroChallenge

Source SHA256 `2f887ef4d25cdf1d10ca50e008832f6a5541aa6193dae7730cde69a6a4765699`; clean attempt `P1-PARSE-r29-zero2`.

`lean/refine/AspisHonestZeroChallenge.lean:13`

```lean
theorem blockRank_zero : R0C.ModuloField.blockRank (0 : State) = 0
```

`lean/refine/AspisHonestZeroChallenge.lean:18`

```lean
theorem qm31Rank_zero : R0P.SemSource.qm31Rank 0 = 0
```

`lean/refine/AspisHonestZeroChallenge.lean:25`

```lean
theorem qm31Sample_zero : R0P.SemSource.qm31Sample (0 : State) = 0
```

`lean/refine/AspisHonestZeroChallenge.lean:32`

```lean
theorem semChal_zero : R0P.SemSource.semChal (0 : State) = 0
```

`lean/refine/AspisHonestZeroChallenge.lean:37`

```lean
theorem semantic_row_zero (blocks : Fin 8 → State) (i : Nat) (lo : 0 < i) (hi : i < 25)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D])
      i P (.payload m)).toProgram).2 = (.ordinary 0, 0)
```

Complete definitions and proof context:

```lean
import AspisHonestOracleRows

/-! Zero sampler outputs via rank identities, not reduction of the positional
rank numeral or tower-cardinality encodings. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestZeroChallenge
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 FS2.Duplex AspisR1
open AspisCircleGroupOrder
open HonestOracle HonestOracleRows

theorem blockRank_zero : R0C.ModuloField.blockRank (0 : State) = 0 := by
  apply Fin.ext
  rw [R0C.ModuloField.blockRank_value]
  simp

theorem qm31Rank_zero : R0P.SemSource.qm31Rank 0 = 0 := by
  have hz : finFunctionFinEquiv (fun _ : Fin 4 => (0 : Fin P)) = 0 := by
    apply Fin.ext
    simp
  rw [R0P.SemSource.qm31Rank, Equiv.trans_apply, ← hz, Equiv.symm_apply_apply]
  rfl

theorem qm31Sample_zero : R0P.SemSource.qm31Sample (0 : State) = 0 := by
  have hz : R0C.ModuloCounting.reduce (by positivity : 0 < P^4)
      (0 : Fin (256^32)) = 0 := by
    apply Fin.ext
    exact Nat.zero_mod _
  rw [R0P.SemSource.qm31Sample, blockRank_zero, hz, qm31Rank_zero]

theorem semChal_zero : R0P.SemSource.semChal (0 : State) = 0 := by
  rw [R0P.SemSource.semChal, qm31Sample_zero, map_zero]

/-- In particular chi, theta, mu and eta are actually zero at these samplers'
addresses for every prefix/message, rather than a requested oracle contract. -/
theorem semantic_row_zero (blocks : Fin 8 → State) (i : Nat) (lo : 0 < i) (hi : i < 25)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D])
      i P (.payload m)).toProgram).2 = (.ordinary 0, 0) := by
  rw [ordinary_row blocks i (by omega) (by omega) (by omega) (by omega),
    SelectedTranscriptParams.params_sigma, SelectedChallengeMap.semantic_row i hi, semChal_zero]

#print axioms blockRank_zero
#print axioms qm31Rank_zero
#print axioms qm31Sample_zero
#print axioms semChal_zero
#print axioms semantic_row_zero
end AspisRefine.HonestZeroChallenge

```

## AspisHonestRound29Audit

Source SHA256 `6cc1f4273135288841181f89f7d8a82e61f94911ff2bb975072f64b9873d3866`; clean attempt `P1-PARSE-r29-audit1`.

Complete definitions and proof context:

```lean
import AspisHonestChosenValues
import AspisHonestFinalCausal
set_option autoImplicit false
#check @AspisRefine.HonestAuthenticationJoin.wire_length
#print axioms AspisRefine.HonestAuthenticationJoin.wire_length
#check @AspisRefine.HonestAuthenticationJoin.byte_query_result
#print axioms AspisRefine.HonestAuthenticationJoin.byte_query_result
#check @AspisRefine.HonestAuthenticationJoin.byte_query_decode
#print axioms AspisRefine.HonestAuthenticationJoin.byte_query_decode
#check @AspisRefine.HonestChosenAuthentication.wordIndex_read
#print axioms AspisRefine.HonestChosenAuthentication.wordIndex_read
#check @AspisRefine.HonestChosenAuthentication.foldedIndex_read
#print axioms AspisRefine.HonestChosenAuthentication.foldedIndex_read
#check @AspisRefine.HonestChosenAuthentication.chosen_authentication
#print axioms AspisRefine.HonestChosenAuthentication.chosen_authentication
#check @AspisRefine.HonestChosenValues.ordinary_zero
#print axioms AspisRefine.HonestChosenValues.ordinary_zero
#check @AspisRefine.HonestChosenValues.sigma_zero
#print axioms AspisRefine.HonestChosenValues.sigma_zero
#check @AspisRefine.HonestChosenValues.gamma_read
#print axioms AspisRefine.HonestChosenValues.gamma_read
#check @AspisRefine.HonestChosenValues.literal_zero
#print axioms AspisRefine.HonestChosenValues.literal_zero
#check @AspisRefine.HonestChosenValues.reseed_literal
#print axioms AspisRefine.HonestChosenValues.reseed_literal
#check @AspisRefine.HonestChosenValues.ordinary_query_distinct
#print axioms AspisRefine.HonestChosenValues.ordinary_query_distinct
#check @AspisRefine.HonestFinalCausal.pair_causal
#print axioms AspisRefine.HonestFinalCausal.pair_causal
#check @AspisRefine.HonestMergedOrder.index_read
#print axioms AspisRefine.HonestMergedOrder.index_read
#check @AspisRefine.HonestMergedOrder.indices_strict
#print axioms AspisRefine.HonestMergedOrder.indices_strict
#check @AspisRefine.HonestMergedOrder.frozen_order
#print axioms AspisRefine.HonestMergedOrder.frozen_order
#check @AspisRefine.HonestMergedOrder.indices_shape
#print axioms AspisRefine.HonestMergedOrder.indices_shape
#check @AspisRefine.HonestMergedSlot.construct
#print axioms AspisRefine.HonestMergedSlot.construct
#check @AspisRefine.HonestMergedWire.front_length
#print axioms AspisRefine.HonestMergedWire.front_length
#check @AspisRefine.HonestMergedWire.root_read
#print axioms AspisRefine.HonestMergedWire.root_read
#check @AspisRefine.HonestMergedWire.slots_read
#print axioms AspisRefine.HonestMergedWire.slots_read
#check @AspisRefine.HonestMergedWire.authenticated
#print axioms AspisRefine.HonestMergedWire.authenticated
#check @AspisRefine.HonestOracle.code_injective
#print axioms AspisRefine.HonestOracle.code_injective
#check @AspisRefine.HonestOracle.pair_first
#print axioms AspisRefine.HonestOracle.pair_first
#check @AspisRefine.HonestOracle.pair_tag
#print axioms AspisRefine.HonestOracle.pair_tag
#check @AspisRefine.HonestOracle.absorb_answer
#print axioms AspisRefine.HonestOracle.absorb_answer
#check @AspisRefine.HonestOracle.ordinary_pair
#print axioms AspisRefine.HonestOracle.ordinary_pair
#check @AspisRefine.HonestOracle.query_squeeze
#print axioms AspisRefine.HonestOracle.query_squeeze
#check @AspisRefine.HonestOracle.query_advance
#print axioms AspisRefine.HonestOracle.query_advance
#check @AspisRefine.HonestOracle.repeated_answer
#print axioms AspisRefine.HonestOracle.repeated_answer
#check @AspisRefine.HonestOracleRows.label_value
#print axioms AspisRefine.HonestOracleRows.label_value
#check @AspisRefine.HonestOracleRows.ordinary_absorbed
#print axioms AspisRefine.HonestOracleRows.ordinary_absorbed
#check @AspisRefine.HonestOracleRows.ordinary_squeeze_distinct
#print axioms AspisRefine.HonestOracleRows.ordinary_squeeze_distinct
#check @AspisRefine.HonestOracleRows.ordinary_row
#print axioms AspisRefine.HonestOracleRows.ordinary_row
#check @AspisRefine.HonestOracleRows.query_path
#print axioms AspisRefine.HonestOracleRows.query_path
#check @AspisRefine.HonestOracleRows.query_blocks
#print axioms AspisRefine.HonestOracleRows.query_blocks
#check @AspisRefine.HonestOracleRows.row31_blocks
#print axioms AspisRefine.HonestOracleRows.row31_blocks
#check @AspisRefine.HonestOracleSchedule.sampler_value
#print axioms AspisRefine.HonestOracleSchedule.sampler_value
#check @AspisRefine.HonestOracleSchedule.ordinary_literal
#print axioms AspisRefine.HonestOracleSchedule.ordinary_literal
#check @AspisRefine.HonestOracleSchedule.initial_bounded
#print axioms AspisRefine.HonestOracleSchedule.initial_bounded
#check @AspisRefine.HonestOracleSchedule.reseed_bounded
#print axioms AspisRefine.HonestOracleSchedule.reseed_bounded
#check @AspisRefine.HonestOracleSchedule.initial_literal
#print axioms AspisRefine.HonestOracleSchedule.initial_literal
#check @AspisRefine.HonestPackedOpenings.block_length
#print axioms AspisRefine.HonestPackedOpenings.block_length
#check @AspisRefine.HonestPackedOpenings.block_parts
#print axioms AspisRefine.HonestPackedOpenings.block_parts
#check @AspisRefine.HonestPackedOpenings.region_length
#print axioms AspisRefine.HonestPackedOpenings.region_length
#check @AspisRefine.HonestPackedOpenings.opening_read
#print axioms AspisRefine.HonestPackedOpenings.opening_read
#check @AspisRefine.HonestPackedOpenings.leaf_read
#print axioms AspisRefine.HonestPackedOpenings.leaf_read
#check @AspisRefine.HonestQueryDecode.collected
#print axioms AspisRefine.HonestQueryDecode.collected
#check @AspisRefine.HonestQueryDecode.actual_result
#print axioms AspisRefine.HonestQueryDecode.actual_result
#check @AspisRefine.HonestQueryDecode.chosen_enumeration
#print axioms AspisRefine.HonestQueryDecode.chosen_enumeration
#check @AspisRefine.HonestQueryDecode.decode_chosen
#print axioms AspisRefine.HonestQueryDecode.decode_chosen
#check @AspisRefine.HonestQueryScan.queryPrefix_length
#print axioms AspisRefine.HonestQueryScan.queryPrefix_length
#check @AspisRefine.HonestQueryScan.queryPrefix_keep
#print axioms AspisRefine.HonestQueryScan.queryPrefix_keep
#check @AspisRefine.HonestQueryScan.segment_cons
#print axioms AspisRefine.HonestQueryScan.segment_cons
#check @AspisRefine.HonestQueryScan.grow
#print axioms AspisRefine.HonestQueryScan.grow
#check @AspisRefine.HonestQueryScan.scan_append
#print axioms AspisRefine.HonestQueryScan.scan_append
#check @AspisRefine.HonestQueryScan.segment_append
#print axioms AspisRefine.HonestQueryScan.segment_append
#check @AspisRefine.HonestQueryScan.third_block
#print axioms AspisRefine.HonestQueryScan.third_block
#check @AspisRefine.HonestQuerySuccess.words_segment
#print axioms AspisRefine.HonestQuerySuccess.words_segment
#check @AspisRefine.HonestQuerySuccess.collect_three
#print axioms AspisRefine.HonestQuerySuccess.collect_three
#check @AspisRefine.HonestQuerySuccess.chosen_good
#print axioms AspisRefine.HonestQuerySuccess.chosen_good
#check @AspisRefine.HonestQuerySuccess.actual_good
#print axioms AspisRefine.HonestQuerySuccess.actual_good
#check @AspisRefine.HonestQuerySuccess.actual_success
#print axioms AspisRefine.HonestQuerySuccess.actual_success
#check @AspisRefine.HonestQueryWords.word_read
#print axioms AspisRefine.HonestQueryWords.word_read
#check @AspisRefine.HonestQueryWords.words_read
#print axioms AspisRefine.HonestQueryWords.words_read
#check @AspisRefine.HonestStoredSlices.middle
#print axioms AspisRefine.HonestStoredSlices.middle
#check @AspisRefine.HonestStoredSlices.before_suffix
#print axioms AspisRefine.HonestStoredSlices.before_suffix
#check @AspisRefine.HonestStoredSlices.chunk
#print axioms AspisRefine.HonestStoredSlices.chunk
#check @AspisRefine.HonestStoredSlices.ofFn_chunk
#print axioms AspisRefine.HonestStoredSlices.ofFn_chunk
#check @AspisRefine.HonestZeroChallenge.blockRank_zero
#print axioms AspisRefine.HonestZeroChallenge.blockRank_zero
#check @AspisRefine.HonestZeroChallenge.qm31Rank_zero
#print axioms AspisRefine.HonestZeroChallenge.qm31Rank_zero
#check @AspisRefine.HonestZeroChallenge.qm31Sample_zero
#print axioms AspisRefine.HonestZeroChallenge.qm31Sample_zero
#check @AspisRefine.HonestZeroChallenge.semChal_zero
#print axioms AspisRefine.HonestZeroChallenge.semChal_zero
#check @AspisRefine.HonestZeroChallenge.semantic_row_zero
#print axioms AspisRefine.HonestZeroChallenge.semantic_row_zero

```

## Elaborated statements and final imported axioms audit

```text
AspisRefine.HonestAuthenticationJoin.wire_length : ∀ (f region n0 n1 n2 certificate : AspisV8R19.DuplexFrames.Bytes),
  List.length f = 10055 →
    List.length region = 22 * 832 →
      List.length n0 = 32 * 296 →
        List.length n1 = 32 * 296 →
          List.length n2 = 32 * 254 →
            List.length (AspisRefine.HonestMergedWire.wire f region n0 n1 n2 certificate) =
              55431 + List.length certificate
'AspisRefine.HonestAuthenticationJoin.wire_length' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestAuthenticationJoin.byte_query_result : ∀ (P : AspisR1.LiteralTranscript.Prefix)
  (m : AspisR1.SelectedTranscriptParams.Message),
  (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracle.oracle AspisRefine.HonestQueryWords.block)
          (AspisR1.LiteralByteSampler.samp 31 P (AspisR1.LiteralTranscript.Message.payload m)).toProgram).2.1 =
    AspisR1.TranscriptView.Value.queries (Except.ok (AspisRefine.HonestQueryScan.queryPrefix 22))
'AspisRefine.HonestAuthenticationJoin.byte_query_result' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestAuthenticationJoin.byte_query_decode : ∀ (P : AspisR1.LiteralTranscript.Prefix)
  (m : AspisR1.SelectedTranscriptParams.Message),
  (match
      (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracle.oracle AspisRefine.HonestQueryWords.block)
            (AspisR1.LiteralByteSampler.samp 31 P (AspisR1.LiteralTranscript.Message.payload m)).toProgram).2.1 with
    | AspisR1.TranscriptView.Value.queries (Except.ok xs) => AspisR1.LiteralQueryRead.decode xs
    | x => none) =
    some AspisRefine.HonestMergedOrder.queries
'AspisRefine.HonestAuthenticationJoin.byte_query_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestChosenAuthentication.wordIndex_read : ∀ (i : Fin 262144) (j : Fin 4),
  ↑(AspisRefine.HonestChosenAuthentication.wordIndex (↑i) j) = 4 * ↑i + ↑j
'AspisRefine.HonestChosenAuthentication.wordIndex_read' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestChosenAuthentication.foldedIndex_read : ∀ (i : Fin 65536) (j : Fin 4),
  ↑(AspisRefine.HonestChosenAuthentication.foldedIndex (↑i) j) = 4 * ↑i + ↑j
'AspisRefine.HonestChosenAuthentication.foldedIndex_read' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestChosenAuthentication.chosen_authentication : ∀
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (d : AspisRefine.HonestSpend.Data)
  (gamma alpha0 : AspisWideTower.WideExact) (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (header : Fin 16 → Fin 256)
  (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256) (before : Fin 2 → AspisV8R19.DuplexFrames.Bytes)
  (frame : Fin 5 → Fin 256) (after : List AspisV8R19.DuplexFrames.Bytes) (certificate : AspisV8R19.DuplexFrames.Bytes),
  have roots := fun kind =>
    AspisRefine.HonestSparseTree.layer H
      (fun i =>
        H
          (AspisRefine.HonestPackedOpenings.preimage (AspisRefine.HonestChosenAuthentication.c1 d)
            (AspisRefine.HonestChosenAuthentication.c2 d) (AspisRefine.HonestChosenAuthentication.folded d gamma alpha0)
            s kind i))
      18 0;
  ∃ n0 n1 n2,
    List.length n0 = 32 * 296 ∧
      List.length n1 = 32 * 296 ∧
        List.length n2 = 32 * 254 ∧
          have p :=
            {
              wire :=
                AspisRefine.HonestMergedWire.wire
                  (AspisRefine.HonestMergedWire.front (roots 0) (roots 2) header gap polys)
                  (AspisRefine.HonestPackedOpenings.region (AspisRefine.HonestChosenAuthentication.c1 d)
                    (AspisRefine.HonestChosenAuthentication.c2 d)
                    (AspisRefine.HonestChosenAuthentication.folded d gamma alpha0) s)
                  n0 n1 n2 certificate,
              semantic := AspisRefine.HonestMergedWire.semantic (roots 1) before frame after };
          (∀ (kind : Fin 3),
              (AspisV8R19.MemoizedProgramLaw.eval H
                    (AspisOneTx.verifyMerged p AspisRefine.HonestMergedOrder.queries ↑kind)).2 =
                true) ∧
            (AspisV8R19.MemoizedProgramLaw.eval H
                  (AspisOneTx.verifyMergedAll p AspisRefine.HonestMergedOrder.queries)).2 =
              true
'AspisRefine.HonestChosenAuthentication.chosen_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
AspisRefine.HonestChosenValues.ordinary_zero : R0C.ModuloField.ordinary 0 = 0
'AspisRefine.HonestChosenValues.ordinary_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestChosenValues.sigma_zero : ∀ (i : ℕ), i ≠ 27 → AspisR1.SelectedTranscriptParams.params.σ i 0 = 0
'AspisRefine.HonestChosenValues.sigma_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestChosenValues.gamma_read : AspisR1.SelectedTranscriptParams.params.σ 27 0 = R0C.ModuloField.gamma 0 ∧
  R0C.ModuloField.gamma 0 ≠ 0
'AspisRefine.HonestChosenValues.gamma_read' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestChosenValues.literal_zero : ∀ i < 40,
  i ≠ 0 →
    i ≠ 26 →
      i ≠ 27 →
        i ≠ 31 →
          ∀ (P : AspisR1.LiteralTranscript.Prefix) (m : AspisR1.LiteralTranscript.Message)
            (payload : AspisR1.SelectedTranscriptParams.Message),
            AspisR1.LiteralTranscript.erase m = AspisR1.TranscriptView.Message.payload payload →
              (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracle.oracle AspisRefine.HonestQueryWords.block)
                    (AspisR1.LiteralByteSampler.samp i P m).toProgram).2 =
                (AspisR1.TranscriptView.Value.ordinary 0, 0)
'AspisRefine.HonestChosenValues.literal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestChosenValues.reseed_literal : ∀ (P : AspisR1.LiteralTranscript.Prefix)
  (m : AspisR1.SelectedTranscriptParams.Message),
  (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracle.oracle AspisRefine.HonestQueryWords.block)
        (AspisR1.LiteralByteSampler.samp 26 P (AspisR1.LiteralTranscript.Message.payload m)).toProgram).2 =
    (AspisR1.TranscriptView.Value.ordinary 0,
      AspisRefine.HonestOracle.oracle AspisRefine.HonestQueryWords.block
        (AspisR1.OpeningReseedFrame.frame P.statement.tag 0))
'AspisRefine.HonestChosenValues.reseed_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestChosenValues.ordinary_query_distinct : ∀ i < 40,
  i ≠ 31 →
    ∀ (j : Fin 8),
      AspisV8R19.DuplexFrames.squeeze
          (AspisV8R19.SourceDuplexStep.bytes
            (AspisRefine.HonestOracle.absorbed (AspisR1.SelectedTranscriptParams.label i))) ≠
        AspisV8R19.DuplexFrames.squeeze
          (AspisV8R19.SourceDuplexStep.bytes (AspisRefine.HonestOracle.code ⟨240 + ↑j, ⋯⟩))
'AspisRefine.HonestChosenValues.ordinary_query_distinct' depends on axioms: [propext, Quot.sound]
@AspisRefine.HonestFinalCausal.pair_causal : ∀ {K E : Type} [inst : Field K] [inst_1 : Field E] (iota : K →+* E)
  (rs ss : List K) (f u : ℕ → E) (i : ℕ),
  rs.length = ss.length →
    List.take i rs = List.take i ss →
      Option.map Prod.snd (AspisRefine.HonestFinalSumcheck.rounds iota rs f u)[i]? =
        Option.map Prod.snd (AspisRefine.HonestFinalSumcheck.rounds iota ss f u)[i]?
'AspisRefine.HonestFinalCausal.pair_causal' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestMergedOrder.index_read : ∀ (kind pos : ℕ),
  pos < 22 →
    AspisR1.OraclePortSelectedDraft.index AspisRefine.HonestMergedOrder.queries kind pos =
      if kind = 2 then pos else 4 * pos
'AspisRefine.HonestMergedOrder.index_read' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestMergedOrder.indices_strict : ∀ (kind : ℕ),
  List.Pairwise (fun x1 x2 => x1 < x2)
    (List.map (AspisR1.OraclePortSelectedDraft.index AspisRefine.HonestMergedOrder.queries kind) (List.range 22))
'AspisRefine.HonestMergedOrder.indices_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestMergedOrder.frozen_order : ∀ (kind : ℕ),
  AspisOneTx.sortedAll AspisRefine.HonestMergedOrder.queries kind = List.range 22
'AspisRefine.HonestMergedOrder.frozen_order' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestMergedOrder.indices_shape : ∀ (kind : ℕ),
  have is :=
    List.map (AspisR1.OraclePortSelectedDraft.index AspisRefine.HonestMergedOrder.queries kind)
      (AspisOneTx.sortedAll AspisRefine.HonestMergedOrder.queries kind);
  is ≠ [] ∧
    is.length ≤ 22 ∧ List.Pairwise (fun x1 x2 => x1 < x2) is ∧ (∀ i ∈ is, i < 262144) ∧ (kind = 2 → ∀ i ∈ is, i < 65536)
'AspisRefine.HonestMergedOrder.indices_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestMergedSlot.construct : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (preimage : ℕ → AspisV8R19.DuplexFrames.Bytes) (kind : Fin 3),
  ∃ slot,
    List.length slot = 32 * AspisOneTx.mergedCapacity ↑kind ∧
      ∀ (p : AspisR1.OraclePortCompactDraft.Parsed),
        (∀ (pos : Fin 22),
            AspisR1.OraclePortSelectedDraft.leaf p ↑kind ↑pos =
              preimage (AspisR1.OraclePortSelectedDraft.index AspisRefine.HonestMergedOrder.queries ↑kind ↑pos)) →
          AspisR1.OraclePortBatchDraft.committedRoot p ↑kind =
              AspisRefine.HonestSparseTree.layer H (fun i => H (preimage i)) 18 0 →
            AspisR1.OraclePortCompactDraft.slice p.wire (AspisOneTx.mergedStart ↑kind)
                  (32 * AspisOneTx.mergedCapacity ↑kind) =
                slot →
              (AspisV8R19.MemoizedProgramLaw.eval H
                    (AspisOneTx.verifyMerged p AspisRefine.HonestMergedOrder.queries ↑kind)).2 =
                true
'AspisRefine.HonestMergedSlot.construct' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestMergedWire.front_length : ∀ (r0 r2 : AspisV8R19.SourceDuplexStep.State) (header : Fin 16 → Fin 256)
  (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256),
  List.length (AspisRefine.HonestMergedWire.front r0 r2 header gap polys) = 10055
'AspisRefine.HonestMergedWire.front_length' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestMergedWire.root_read : ∀ (r0 r1 r2 : AspisV8R19.SourceDuplexStep.State) (header : Fin 16 → Fin 256)
  (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256) (before : Fin 2 → AspisV8R19.DuplexFrames.Bytes)
  (frame : Fin 5 → Fin 256) (after : List AspisV8R19.DuplexFrames.Bytes) (extra : AspisV8R19.DuplexFrames.Bytes)
  (kind : Fin 3),
  AspisR1.OraclePortBatchDraft.committedRoot
      { wire := AspisRefine.HonestMergedWire.front r0 r2 header gap polys ++ extra,
        semantic := AspisRefine.HonestMergedWire.semantic r1 before frame after }
      ↑kind =
    ![r0, r1, r2] kind
'AspisRefine.HonestMergedWire.root_read' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestMergedWire.slots_read : ∀ (f region n0 n1 n2 extra : AspisV8R19.DuplexFrames.Bytes),
  List.length f = 10055 →
    List.length region = 22 * 832 →
      List.length n0 = 32 * 296 →
        List.length n1 = 32 * 296 →
          List.length n2 = 32 * 254 →
            ∀ (kind : Fin 3),
              AspisR1.OraclePortCompactDraft.slice (AspisRefine.HonestMergedWire.wire f region n0 n1 n2 extra)
                  (AspisOneTx.mergedStart ↑kind) (32 * AspisOneTx.mergedCapacity ↑kind) =
                ![n0, n1, n2] kind
'AspisRefine.HonestMergedWire.slots_read' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestMergedWire.authenticated : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (c1 : ℕ → AspisR1.MixedLeafEncoding.C1) (c2 : ℕ → AspisR1.MixedLeafEncoding.C2)
  (v : ℕ → AspisR1.FoldedLeafCodec.Folded) (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (header : Fin 16 → Fin 256)
  (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256) (before : Fin 2 → AspisV8R19.DuplexFrames.Bytes)
  (frame : Fin 5 → Fin 256) (after : List AspisV8R19.DuplexFrames.Bytes) (certificate : AspisV8R19.DuplexFrames.Bytes),
  have roots := fun kind =>
    AspisRefine.HonestSparseTree.layer H (fun i => H (AspisRefine.HonestPackedOpenings.preimage c1 c2 v s kind i)) 18 0;
  ∃ n0 n1 n2,
    List.length n0 = 32 * 296 ∧
      List.length n1 = 32 * 296 ∧
        List.length n2 = 32 * 254 ∧
          have p :=
            {
              wire :=
                AspisRefine.HonestMergedWire.wire
                  (AspisRefine.HonestMergedWire.front (roots 0) (roots 2) header gap polys)
                  (AspisRefine.HonestPackedOpenings.region c1 c2 v s) n0 n1 n2 certificate,
              semantic := AspisRefine.HonestMergedWire.semantic (roots 1) before frame after };
          (∀ (kind : Fin 3),
              (AspisV8R19.MemoizedProgramLaw.eval H
                    (AspisOneTx.verifyMerged p AspisRefine.HonestMergedOrder.queries ↑kind)).2 =
                true) ∧
            (AspisV8R19.MemoizedProgramLaw.eval H
                  (AspisOneTx.verifyMergedAll p AspisRefine.HonestMergedOrder.queries)).2 =
              true
'AspisRefine.HonestMergedWire.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestOracle.code_injective : Function.Injective AspisRefine.HonestOracle.code
'AspisRefine.HonestOracle.code_injective' depends on axioms: [propext]
AspisRefine.HonestOracle.pair_first : ∀ (b tag : Fin 256),
  List.getD (AspisV8R19.SourceDuplexStep.bytes (AspisRefine.HonestOracle.code b) ++ [tag]) 0 0 = b
'AspisRefine.HonestOracle.pair_first' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestOracle.pair_tag : ∀ (st : AspisV8R19.SourceDuplexStep.State) (tag default : Fin 256),
  List.getD (AspisV8R19.SourceDuplexStep.bytes st ++ [tag]) 32 default = tag
'AspisRefine.HonestOracle.pair_tag' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestOracle.absorb_answer : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State)
  (st : AspisV8R19.SourceDuplexStep.State) (label : Fin 256) (payload : AspisV8R19.DuplexFrames.Bytes),
  AspisRefine.HonestOracle.oracle blocks
      (AspisV8R19.DuplexFrames.absorb (AspisV8R19.SourceDuplexStep.bytes st) label payload) =
    AspisRefine.HonestOracle.absorbed label
'AspisRefine.HonestOracle.absorb_answer' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestOracle.ordinary_pair : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State) (b : Fin 256),
  ↑b < 240 →
    ∀ (tag : Fin 256),
      AspisRefine.HonestOracle.oracle blocks
          (AspisV8R19.SourceDuplexStep.bytes (AspisRefine.HonestOracle.code b) ++ [tag]) =
        0
'AspisRefine.HonestOracle.ordinary_pair' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestOracle.query_squeeze : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State) (j : Fin 8),
  AspisRefine.HonestOracle.oracle blocks
      (AspisV8R19.DuplexFrames.squeeze
        (AspisV8R19.SourceDuplexStep.bytes (AspisRefine.HonestOracle.code ⟨240 + ↑j, ⋯⟩))) =
    blocks j
'AspisRefine.HonestOracle.query_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestOracle.query_advance : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State) (j : Fin 8),
  AspisRefine.HonestOracle.oracle blocks
      (AspisV8R19.DuplexFrames.advance
        (AspisV8R19.SourceDuplexStep.bytes (AspisRefine.HonestOracle.code ⟨240 + ↑j, ⋯⟩))) =
    AspisRefine.HonestOracle.code ⟨241 + ↑j, ⋯⟩
'AspisRefine.HonestOracle.query_advance' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestOracle.repeated_answer : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State)
  (a b : AspisV8R19.DuplexFrames.Bytes),
  a = b → AspisRefine.HonestOracle.oracle blocks a = AspisRefine.HonestOracle.oracle blocks b
'AspisRefine.HonestOracle.repeated_answer' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestOracleRows.label_value : ∀ i < 40, ↑(AspisR1.SelectedTranscriptParams.label i) = 160 + i
'AspisRefine.HonestOracleRows.label_value' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestOracleRows.ordinary_absorbed : ∀ i < 40,
  i ≠ 31 →
    AspisRefine.HonestOracle.absorbed (AspisR1.SelectedTranscriptParams.label i) =
      AspisRefine.HonestOracle.code (AspisR1.SelectedTranscriptParams.label i)
'AspisRefine.HonestOracleRows.ordinary_absorbed' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestOracleRows.ordinary_squeeze_distinct : ∀ (i j : ℕ),
  i < 40 →
    j < 40 →
      i ≠ 31 →
        j ≠ 31 →
          i ≠ j →
            AspisV8R19.DuplexFrames.squeeze
                (AspisV8R19.SourceDuplexStep.bytes
                  (AspisRefine.HonestOracle.absorbed (AspisR1.SelectedTranscriptParams.label i))) ≠
              AspisV8R19.DuplexFrames.squeeze
                (AspisV8R19.SourceDuplexStep.bytes
                  (AspisRefine.HonestOracle.absorbed (AspisR1.SelectedTranscriptParams.label j)))
'AspisRefine.HonestOracleRows.ordinary_squeeze_distinct' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestOracleRows.ordinary_row : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State),
  ∀ i < 40,
    i ≠ 0 →
      i ≠ 26 →
        i ≠ 31 →
          ∀
            (P :
              AspisR1.UnifiedSampler.Prefix AspisR1.SelectedTranscriptParams.Message AspisWideTower.WideExact
                AspisR1.SelectedTranscriptParams.L)
            (m : AspisR1.SelectedTranscriptParams.Message),
            (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracleRows.bounded blocks)
                  (AspisR1.UnifiedSampler.samp AspisR1.SelectedTranscriptParams.params ⋯ i P
                      (AspisR1.TranscriptView.Message.payload m)).toProgram).2 =
              (AspisR1.TranscriptView.Value.ordinary (AspisR1.SelectedTranscriptParams.params.σ i 0), 0)
'AspisRefine.HonestOracleRows.ordinary_row' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisRefine.HonestOracleRows.query_path : ∀ {M Cv : Type} {L : ℕ} (p : FS2.Duplex.Params M Cv L)
  (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State) (j : ℕ) (hj : j ≤ 8),
  AspisR1.QuerySampler.state p (AspisRefine.HonestOracleRows.bounded blocks) (AspisRefine.HonestOracle.code 240) j =
    AspisRefine.HonestOracle.code ⟨240 + j, ⋯⟩
'AspisRefine.HonestOracleRows.query_path' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisRefine.HonestOracleRows.query_blocks : ∀ {M Cv : Type} {L : ℕ} (p : FS2.Duplex.Params M Cv L)
  (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State),
  AspisR1.QueryStateList.blocks p (AspisRefine.HonestOracleRows.bounded blocks)
      (AspisR1.QuerySampler.state p (AspisRefine.HonestOracleRows.bounded blocks) (AspisRefine.HonestOracle.code 240))
      8 =
    List.ofFn blocks
'AspisRefine.HonestOracleRows.query_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestOracleRows.row31_blocks : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State)
  (P :
    AspisR1.UnifiedSampler.Prefix AspisR1.SelectedTranscriptParams.Message AspisWideTower.WideExact
      AspisR1.SelectedTranscriptParams.L)
  (m : AspisR1.SelectedTranscriptParams.Message),
  AspisRefine.AcceptedQuery.rowBlocks AspisR1.SelectedTranscriptParams.params
      (AspisRefine.HonestOracleRows.bounded blocks) P m =
    List.ofFn blocks
'AspisRefine.HonestOracleRows.row31_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestOracleSchedule.sampler_value : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State) (i : ℕ)
  (P : AspisR1.LiteralTranscript.Prefix) (m : AspisR1.LiteralTranscript.Message),
  (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracle.oracle blocks)
        (AspisR1.LiteralByteSampler.samp i P m).toProgram).2 =
    (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracleRows.bounded blocks)
        (AspisR1.UnifiedSampler.samp AspisR1.SelectedTranscriptParams.params ⋯ i
            (AspisR1.LiteralTranscript.erasePrefix P) (AspisR1.LiteralTranscript.erase m)).toProgram).2
'AspisRefine.HonestOracleSchedule.sampler_value' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestOracleSchedule.ordinary_literal : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State),
  ∀ i < 40,
    i ≠ 0 →
      i ≠ 26 →
        i ≠ 31 →
          ∀ (P : AspisR1.LiteralTranscript.Prefix) (m : AspisR1.LiteralTranscript.Message)
            (payload : AspisR1.SelectedTranscriptParams.Message),
            AspisR1.LiteralTranscript.erase m = AspisR1.TranscriptView.Message.payload payload →
              (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracle.oracle blocks)
                    (AspisR1.LiteralByteSampler.samp i P m).toProgram).2 =
                (AspisR1.TranscriptView.Value.ordinary (AspisR1.SelectedTranscriptParams.params.σ i 0), 0)
'AspisRefine.HonestOracleSchedule.ordinary_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestOracleSchedule.initial_bounded : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State)
  (P :
    AspisR1.UnifiedSampler.Prefix AspisR1.SelectedTranscriptParams.Message AspisWideTower.WideExact
      AspisR1.SelectedTranscriptParams.L)
  (root : AspisV8R19.SourceDuplexStep.State),
  (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracleRows.bounded blocks)
        (AspisR1.UnifiedSampler.samp AspisR1.SelectedTranscriptParams.params ⋯ 0 P
            (AspisR1.TranscriptView.Message.initial root)).toProgram).2 =
    (AspisR1.TranscriptView.Value.ordinary 0, 0)
'AspisRefine.HonestOracleSchedule.initial_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestOracleSchedule.reseed_bounded : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State)
  (P :
    AspisR1.UnifiedSampler.Prefix AspisR1.SelectedTranscriptParams.Message AspisWideTower.WideExact
      AspisR1.SelectedTranscriptParams.L)
  (m : AspisR1.SelectedTranscriptParams.Message),
  (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracleRows.bounded blocks)
        (AspisR1.UnifiedSampler.samp AspisR1.SelectedTranscriptParams.params ⋯ 26 P
            (AspisR1.TranscriptView.Message.payload m)).toProgram).2 =
    (AspisR1.TranscriptView.Value.ordinary (AspisR1.SelectedTranscriptParams.params.σ 26 0),
      AspisRefine.HonestOracle.oracle blocks (AspisR1.OpeningReseedFrame.frame P.statement.tag 0))
'AspisRefine.HonestOracleSchedule.reseed_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestOracleSchedule.initial_literal : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State)
  (P : AspisR1.LiteralTranscript.Prefix) (root : AspisV8R19.SourceDuplexStep.State)
  (word : AspisR1.LiteralTranscript.C1Word),
  (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracle.oracle blocks)
        (AspisR1.LiteralByteSampler.samp 0 P (AspisR1.LiteralTranscript.Message.initial root word)).toProgram).2 =
    (AspisR1.TranscriptView.Value.ordinary 0, 0)
'AspisRefine.HonestOracleSchedule.initial_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestPackedOpenings.block_length : ∀ (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (pos : Fin 22),
  List.length (AspisRefine.HonestPackedOpenings.block c1 c2 v s pos) = 832
'AspisRefine.HonestPackedOpenings.block_length' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestPackedOpenings.block_parts : ∀ (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (pos : Fin 22),
  have b := AspisRefine.HonestPackedOpenings.block c1 c2 v s pos;
  List.take 480 b = AspisR1.MixedLeafEncoding.encodeC1 (c1 (4 * ↑pos)) ∧
    AspisR1.OraclePortCompactDraft.slice b 480 128 = AspisR1.MixedLeafEncoding.encodeC2 (c2 (4 * ↑pos)) ∧
      AspisR1.OraclePortCompactDraft.slice b 608 32 = AspisV8R19.SourceDuplexStep.bytes (s 0 (4 * ↑pos)) ∧
        AspisR1.OraclePortCompactDraft.slice b 640 32 = AspisV8R19.SourceDuplexStep.bytes (s 1 (4 * ↑pos)) ∧
          AspisR1.OraclePortCompactDraft.slice b 672 128 = AspisR1.FoldedLeafCodec.encodeFolded (v ↑pos) ∧
            AspisR1.OraclePortCompactDraft.slice b 800 32 = AspisV8R19.SourceDuplexStep.bytes (s 2 ↑pos)
'AspisRefine.HonestPackedOpenings.block_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestPackedOpenings.region_length : ∀ (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State),
  List.length (AspisRefine.HonestPackedOpenings.region c1 c2 v s) = 22 * 832
'AspisRefine.HonestPackedOpenings.region_length' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestPackedOpenings.opening_read : ∀ (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (front extra : AspisV8R19.DuplexFrames.Bytes),
  List.length front = 10055 →
    ∀ (semantic : List AspisV8R19.DuplexFrames.Bytes) (pos : Fin 22),
      AspisR1.OraclePortSelectedDraft.opening
          { wire := front ++ AspisRefine.HonestPackedOpenings.region c1 c2 v s ++ extra, semantic := semantic } ↑pos =
        AspisRefine.HonestPackedOpenings.block c1 c2 v s pos
'AspisRefine.HonestPackedOpenings.opening_read' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestPackedOpenings.leaf_read : ∀ (c1 : ℕ → AspisR1.MixedLeafEncoding.C1)
  (c2 : ℕ → AspisR1.MixedLeafEncoding.C2) (v : ℕ → AspisR1.FoldedLeafCodec.Folded)
  (s : ℕ → ℕ → AspisV8R19.SourceDuplexStep.State) (front extra : AspisV8R19.DuplexFrames.Bytes),
  List.length front = 10055 →
    ∀ (semantic : List AspisV8R19.DuplexFrames.Bytes) (pos : Fin 22) (kind : Fin 3),
      AspisR1.OraclePortSelectedDraft.leaf
          { wire := front ++ AspisRefine.HonestPackedOpenings.region c1 c2 v s ++ extra, semantic := semantic } ↑kind
          ↑pos =
        AspisRefine.HonestPackedOpenings.preimage c1 c2 v s (↑kind)
          (AspisR1.OraclePortSelectedDraft.index AspisRefine.HonestMergedOrder.queries ↑kind ↑pos)
'AspisRefine.HonestPackedOpenings.leaf_read' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQueryDecode.collected : AspisRefine.AcceptedQuery.collect 8 R0C.V3.Q22.q0
    (List.ofFn AspisRefine.HonestQueryWords.block) =
  { accepted := AspisRefine.HonestQueryScan.queryPrefix 22, draws := 22 }
'AspisRefine.HonestQueryDecode.collected' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQueryDecode.actual_result : ∀
  (P :
    AspisR1.UnifiedSampler.Prefix AspisR1.SelectedTranscriptParams.Message AspisWideTower.WideExact
      AspisR1.SelectedTranscriptParams.L)
  (m : AspisR1.SelectedTranscriptParams.Message),
  (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracleRows.bounded AspisRefine.HonestQueryWords.block)
          (AspisR1.UnifiedSampler.samp AspisR1.SelectedTranscriptParams.params ⋯ 31 P
              (AspisR1.TranscriptView.Message.payload m)).toProgram).2.1 =
    AspisR1.TranscriptView.Value.queries (Except.ok (AspisRefine.HonestQueryScan.queryPrefix 22))
'AspisRefine.HonestQueryDecode.actual_result' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQueryDecode.chosen_enumeration : (List.ofFn fun j => ↑(AspisRefine.HonestMergedOrder.queries j)) =
  AspisRefine.HonestQueryScan.queryPrefix 22
'AspisRefine.HonestQueryDecode.chosen_enumeration' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestQueryDecode.decode_chosen : AspisR1.LiteralQueryRead.decode
    (AspisRefine.HonestQueryScan.queryPrefix 22) =
  some AspisRefine.HonestMergedOrder.queries
'AspisRefine.HonestQueryDecode.decode_chosen' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQueryScan.queryPrefix_length : ∀ (n : ℕ), (AspisRefine.HonestQueryScan.queryPrefix n).length = n
'AspisRefine.HonestQueryScan.queryPrefix_length' depends on axioms: [propext]
AspisRefine.HonestQueryScan.queryPrefix_keep : ∀ (n : ℕ),
  AspisV8R19.Q22WordScan.keep (AspisRefine.HonestQueryScan.queryPrefix n) (4 * n) =
    AspisRefine.HonestQueryScan.queryPrefix (n + 1)
'AspisRefine.HonestQueryScan.queryPrefix_keep' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQueryScan.segment_cons : ∀ (n m : ℕ),
  AspisRefine.HonestQueryScan.segment n (m + 1) = 4 * n :: AspisRefine.HonestQueryScan.segment (n + 1) m
'AspisRefine.HonestQueryScan.segment_cons' depends on axioms: [propext]
AspisRefine.HonestQueryScan.grow : ∀ (n m : ℕ),
  n + m ≤ 22 →
    AspisV8R19.Q22WordScan.scan { accepted := AspisRefine.HonestQueryScan.queryPrefix n, draws := n }
        (AspisRefine.HonestQueryScan.segment n m) =
      ({ accepted := AspisRefine.HonestQueryScan.queryPrefix (n + m), draws := n + m }, false)
'AspisRefine.HonestQueryScan.grow' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQueryScan.scan_append : ∀ (q : AspisV8R19.Q22WordScan.ScanState) (xs ys : List ℕ),
  AspisV8R19.Q22WordScan.scan q (xs ++ ys) =
    if (AspisV8R19.Q22WordScan.scan q xs).2 = true then AspisV8R19.Q22WordScan.scan q xs
    else AspisV8R19.Q22WordScan.scan (AspisV8R19.Q22WordScan.scan q xs).1 ys
'AspisRefine.HonestQueryScan.scan_append' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQueryScan.segment_append : ∀ (n a b : ℕ),
  AspisRefine.HonestQueryScan.segment n (a + b) =
    AspisRefine.HonestQueryScan.segment n a ++ AspisRefine.HonestQueryScan.segment (n + a) b
'AspisRefine.HonestQueryScan.segment_append' depends on axioms: [propext]
AspisRefine.HonestQueryScan.third_block : AspisV8R19.Q22WordScan.scan
    { accepted := AspisRefine.HonestQueryScan.queryPrefix 16, draws := 16 } (AspisRefine.HonestQueryScan.segment 16 8) =
  ({ accepted := AspisRefine.HonestQueryScan.queryPrefix 22, draws := 22 }, true)
'AspisRefine.HonestQueryScan.third_block' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQuerySuccess.words_segment : ∀ (b : Fin 8),
  AspisV8R19.SamplerWords.words 18 (AspisRefine.HonestQueryWords.block b) =
    AspisRefine.HonestQueryScan.segment (8 * ↑b) 8
'AspisRefine.HonestQuerySuccess.words_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQuerySuccess.collect_three : ∀ (rest : List AspisV8R19.SourceDuplexStep.State),
  AspisRefine.AcceptedQuery.collect 8 R0C.V3.Q22.q0
      (AspisRefine.HonestQueryWords.block 0 ::
        AspisRefine.HonestQueryWords.block 1 :: AspisRefine.HonestQueryWords.block 2 :: rest) =
    { accepted := AspisRefine.HonestQueryScan.queryPrefix 22, draws := 22 }
'AspisRefine.HonestQuerySuccess.collect_three' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQuerySuccess.chosen_good : AspisRefine.AcceptedQuery.GoodBlocks
  (List.ofFn AspisRefine.HonestQueryWords.block)
'AspisRefine.HonestQuerySuccess.chosen_good' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQuerySuccess.actual_good : ∀
  (P :
    AspisR1.UnifiedSampler.Prefix AspisR1.SelectedTranscriptParams.Message AspisWideTower.WideExact
      AspisR1.SelectedTranscriptParams.L)
  (m : AspisR1.SelectedTranscriptParams.Message),
  AspisRefine.AcceptedQuery.GoodBlocks
    (AspisRefine.AcceptedQuery.rowBlocks AspisR1.SelectedTranscriptParams.params
      (AspisRefine.HonestOracleRows.bounded AspisRefine.HonestQueryWords.block) P m)
'AspisRefine.HonestQuerySuccess.actual_good' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQuerySuccess.actual_success : ∀
  (P :
    AspisR1.UnifiedSampler.Prefix AspisR1.SelectedTranscriptParams.Message AspisWideTower.WideExact
      AspisR1.SelectedTranscriptParams.L)
  (m : AspisR1.SelectedTranscriptParams.Message),
  ∃ is st,
    (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracleRows.bounded AspisRefine.HonestQueryWords.block)
            (AspisR1.UnifiedSampler.samp AspisR1.SelectedTranscriptParams.params ⋯ 31 P
                (AspisR1.TranscriptView.Message.payload m)).toProgram).2 =
        (AspisR1.TranscriptView.Value.queries (Except.ok is), st) ∧
      is.length = 22 ∧ is.Nodup ∧ ∀ x ∈ is, x < 262144
'AspisRefine.HonestQuerySuccess.actual_success' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestQueryWords.word_read : ∀ (b j : Fin 8),
  AspisV8R19.SamplerWords.word (AspisRefine.HonestQueryWords.block b) j = 4 * (8 * ↑b + ↑j)
'AspisRefine.HonestQueryWords.word_read' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestQueryWords.words_read : ∀ (b : Fin 8),
  AspisV8R19.SamplerWords.words 18 (AspisRefine.HonestQueryWords.block b) =
    List.map (fun x => 4 * x) (List.map (fun j => 8 * ↑b + j) (List.range 8))
'AspisRefine.HonestQueryWords.words_read' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestStoredSlices.middle : ∀ (a b c : AspisV8R19.DuplexFrames.Bytes),
  AspisR1.OraclePortCompactDraft.slice (a ++ b ++ c) (List.length a) (List.length b) = b
'AspisRefine.HonestStoredSlices.middle' depends on axioms: [propext]
AspisRefine.HonestStoredSlices.before_suffix : ∀ (a b : AspisV8R19.DuplexFrames.Bytes) (off n : ℕ),
  off + n ≤ List.length a →
    AspisR1.OraclePortCompactDraft.slice (a ++ b) off n = AspisR1.OraclePortCompactDraft.slice a off n
'AspisRefine.HonestStoredSlices.before_suffix' depends on axioms: [propext, Quot.sound]
AspisRefine.HonestStoredSlices.chunk : ∀ (bs : List AspisV8R19.DuplexFrames.Bytes) (width : ℕ),
  (∀ b ∈ bs, List.length b = width) →
    ∀ (i : ℕ) (hi : i < bs.length) (extra : AspisV8R19.DuplexFrames.Bytes),
      AspisR1.OraclePortCompactDraft.slice (bs.flatten ++ extra) (i * width) width = bs[i]
'AspisRefine.HonestStoredSlices.chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisRefine.HonestStoredSlices.ofFn_chunk : ∀ {n : ℕ} (b : Fin n → AspisV8R19.DuplexFrames.Bytes) (width : ℕ),
  (∀ (i : Fin n), List.length (b i) = width) →
    ∀ (i : Fin n) (extra : AspisV8R19.DuplexFrames.Bytes),
      AspisR1.OraclePortCompactDraft.slice ((List.ofFn b).flatten ++ extra) (↑i * width) width = b i
'AspisRefine.HonestStoredSlices.ofFn_chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestZeroChallenge.blockRank_zero : R0C.ModuloField.blockRank 0 = 0
'AspisRefine.HonestZeroChallenge.blockRank_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestZeroChallenge.qm31Rank_zero : R0P.SemSource.qm31Rank 0 = 0
'AspisRefine.HonestZeroChallenge.qm31Rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestZeroChallenge.qm31Sample_zero : R0P.SemSource.qm31Sample 0 = 0
'AspisRefine.HonestZeroChallenge.qm31Sample_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestZeroChallenge.semChal_zero : R0P.SemSource.semChal 0 = 0
'AspisRefine.HonestZeroChallenge.semChal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.HonestZeroChallenge.semantic_row_zero : ∀ (blocks : Fin 8 → AspisV8R19.SourceDuplexStep.State) (i : ℕ),
  0 < i →
    i < 25 →
      ∀
        (P :
          AspisR1.UnifiedSampler.Prefix AspisR1.SelectedTranscriptParams.Message AspisWideTower.WideExact
            AspisR1.SelectedTranscriptParams.L)
        (m : AspisR1.SelectedTranscriptParams.Message),
        (AspisV8R19.MemoizedProgramLaw.eval (AspisRefine.HonestOracleRows.bounded blocks)
              (AspisR1.UnifiedSampler.samp AspisR1.SelectedTranscriptParams.params ⋯ i P
                  (AspisR1.TranscriptView.Message.payload m)).toProgram).2 =
          (AspisR1.TranscriptView.Value.ordinary 0, 0)
'AspisRefine.HonestZeroChallenge.semantic_row_zero' depends on axioms: [propext, Classical.choice, Quot.sound]

```
