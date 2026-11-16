# Round 26 declaration statements

All declarations below are mathematical model/construction or generic algebra/codec helpers, not emitted source refinements or security theorems. The complete statements are copied from the final sources. Field/Fintype/DecidableEq/prime-field Algebra instances in each file's variable context are mathematical typing requirements; concrete declarations use the existing exact tower. No new trust contract or external axiom is used.

The final `honest_semantic_identities` theorem takes only spend/coordinate/challenge/coefficient/root data. It has no acceptance, Checks, semantic-endpoint, collision-free or runtime premise. Generic recursive-to-flat lemmas (`degrees`, `chain`, `terminal`, `checks`) receive recursive sumcheck acceptance solely to prove the structural implication; `placed_checks` discharges that premise with the constructed serialized sumcheck. This is not an assumed model run. Generic slot/pattern lemmas take only the explicit layout/shape equalities in their statements. The opening-reader helpers additionally take `rs.length = 25`, a framing condition on arbitrary prior rows; they assume no read or check success. Opening `Data` and block `Source` contain only data.

Scope: production/balance/helper sums are on M31; exact C1/C2 encoding and flat sumcheck checks are on its existing Wide embedding. No unproved blanket transport of `ProductionHolds` to Wide is asserted. The accepted-run target is unchanged and remains open.

## AspisHonestCommittedWords.lean

Typed C1/C2 word definitions and full 29-lane exact encoder equality to the embedded trace coefficients; excludes root authentication and candidate-list membership.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestCommittedWords
open R0P AspisR1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
```

[field_comp](../lean/refine/AspisHonestCommittedWords.lean:31) — full statement:

```lean
theorem field_comp : (algebraMap QM31Exact WideExact).comp (algebraMap M31Exact QM31Exact) =
    ExactBaseProjection.embed
```

[word_read](../lean/refine/AspisHonestCommittedWords.lean:34) — full statement:

```lean
theorem word_read (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (c : Fin 29) (i : Fin 1048576) :
    word d pi c i = ExactBaseProjection.embed (baseWord d pi c i)
```

[word_encoded](../lean/refine/AspisHonestCommittedWords.lean:50) — full statement:

```lean
theorem word_encoded (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024) :
    word d pi = fun c => exactInitialEncoder (fun r => ExactBaseProjection.embed (coeffs d pi c r))
```

[rows_read](../lean/refine/AspisHonestCommittedWords.lean:56) — full statement:

```lean
theorem rows_read (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024) :
    SemSource.rowsOf pi (fun c r => ExactBaseProjection.embed (coeffs d pi c r)) =
      HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d)
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestCopyPatterns.lean

Fourteen fixed descriptor formulas, symbolic in every trace value; no hash or full trace evaluation.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestCopyPatterns
open R0P
variable {K : Type} [Field K]
```

[pattern0](../lean/refine/AspisHonestCopyPatterns.lean:10) — full statement:

```lean
theorem pattern0 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 0) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => A (j.castAdd 13) b)
```

[pattern1](../lean/refine/AspisHonestCopyPatterns.lean:16) — full statement:

```lean
theorem pattern1 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 1) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨j.val, by omega⟩ b else 0)
```

[pattern2](../lean/refine/AspisHonestCopyPatterns.lean:22) — full statement:

```lean
theorem pattern2 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 2) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 6 then A ⟨2+j.val, by omega⟩ b else 0)
```

[pattern3](../lean/refine/AspisHonestCopyPatterns.lean:28) — full statement:

```lean
theorem pattern3 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 3) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 6 then A ⟨j.val, by omega⟩ b else 0)
```

[pattern4](../lean/refine/AspisHonestCopyPatterns.lean:34) — full statement:

```lean
theorem pattern4 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 4) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 2 then A ⟨j.val, by omega⟩ b else 0)
```

[pattern5](../lean/refine/AspisHonestCopyPatterns.lean:40) — full statement:

```lean
theorem pattern5 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 5) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 2 then A ⟨6+j.val, by omega⟩ b else 0)
```

[pattern6](../lean/refine/AspisHonestCopyPatterns.lean:46) — full statement:

```lean
theorem pattern6 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 6) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if j = 0 then A 0 b else 0)
```

[pattern7](../lean/refine/AspisHonestCopyPatterns.lean:52) — full statement:

```lean
theorem pattern7 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 7) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if j = 0 then A 10 b else 0)
```

[pattern8](../lean/refine/AspisHonestCopyPatterns.lean:58) — full statement:

```lean
theorem pattern8 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 8) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if j = 0 then A 1 b else 0)
```

[pattern9](../lean/refine/AspisHonestCopyPatterns.lean:64) — full statement:

```lean
theorem pattern9 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 9) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if j = 0 then A 2 b else 0)
```

[pattern10](../lean/refine/AspisHonestCopyPatterns.lean:70) — full statement:

```lean
theorem pattern10 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 10) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨8+j.val, by omega⟩ b + (if j.val = 7 then 1051521018 else 0) else 0)
```

[pattern11](../lean/refine/AspisHonestCopyPatterns.lean:76) — full statement:

```lean
theorem pattern11 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 11) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨2+j.val, by omega⟩ b else 0)
```

[pattern12](../lean/refine/AspisHonestCopyPatterns.lean:82) — full statement:

```lean
theorem pattern12 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 12) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨1+j.val, by omega⟩ b else 0)
```

[pattern13](../lean/refine/AspisHonestCopyPatterns.lean:88) — full statement:

```lean
theorem pattern13 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 13) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨8+j.val, by omega⟩ b else 0)
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestCopyZero.lean

Cleared-denominator Copy equations at selected chi zero from sparse slot support, for arbitrary trace/lambda. This does not assert chi is off the LogUp bad set.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestCopyZero
open R0P
variable {K : Type} [Field K]
```

[consumer_support](../lean/refine/AspisHonestCopyZero.lean:16) — full statement:

```lean
theorem consumer_support (link : CopyLink) (hl : link ∈ copyLinks) (hs : link.consumer.slot = 1) : ConsumerDouble link.consumer.row
```

[producer_absent](../lean/refine/AspisHonestCopyZero.lean:32) — full statement:

```lean
theorem producer_absent (link : CopyLink) (hl : link ∈ copyLinks) (hb : ConsumerDouble link.producer.row) : link.producer.slot ≠ 1
```

[empty_slot](../lean/refine/AspisHonestCopyZero.lean:48) — full statement:

```lean
theorem empty_slot (pub : Public K) (A : Trace K) (lam : K) (b : Fin 1024)
    (endpoint : CopyLink → CopyEndpoint)
    (h : ∀ link ∈ copyLinks, ¬ ((endpoint link).row = b ∧ (endpoint link).slot = 1)) :
    copyRowValues A lam b endpoint 1 = 0 ∧ copyRowWeights pub b endpoint 1 = 0
```

[copy_holds](../lean/refine/AspisHonestCopyZero.lean:60) — full statement:

```lean
theorem copy_holds (pub : Public K) (A : Trace K) (lam : K) :
    CHolds copyFamily pub lam 0 A
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestEncoderMap.lean

Cross-field homomorphism commutation with the exact mathematical encoder, by symbolic polynomial/basis formulas; excludes FFT/source refinement.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestEncoderMap
open AspisCircleTensorBinding AspisV5FriConcreteEncoderApplicability
open AspisV5FriInitialCircleEncoderIdentity AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialEncoder
variable {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L]
  [Algebra (ZMod AspisCircleGroupOrder.P) K] [Algebra (ZMod AspisCircleGroupOrder.P) L]
```

[doubled](../lean/refine/AspisHonestEncoderMap.lean:14) — full statement:

```lean
theorem doubled (f : K →+* L) (x : K) (n : Nat) :
    f (doubledFactor x n) = doubledFactor (f x) n
```

[line](../lean/refine/AspisHonestEncoderMap.lean:20) — full statement:

```lean
theorem line (f : K →+* L) (x : K) (n : Nat) :
    f (naturalLineValue x n) = naturalLineValue (f x) n
```

[polynomial_eval](../lean/refine/AspisHonestEncoderMap.lean:24) — full statement:

```lean
theorem polynomial_eval (f : K →+* L) {n : Nat} (hn : 0 < n)
    (a : Fin n → K) (x : K) :
    f ((naturalCoefficientPolynomial a).eval x) =
      (naturalCoefficientPolynomial (fun i => f (a i))).eval (f x)
```

[prime](../lean/refine/AspisHonestEncoderMap.lean:31) — full statement:

```lean
theorem prime (f : K →+* L) (x : ZMod AspisCircleGroupOrder.P) :
    f (algebraMap (ZMod AspisCircleGroupOrder.P) K x) =
      algebraMap (ZMod AspisCircleGroupOrder.P) L x
```

[encoder](../lean/refine/AspisHonestEncoderMap.lean:38) — full statement:

```lean
theorem encoder (f : K →+* L) (m : InitialMessage K) :
    exactInitialEncoder (fun i => f (m i)) = fun i => f (exactInitialEncoder m i)
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestOpeningReader.lean

Milestone 8 progress: literal rows 25–30 and every staged strict reader; retains all 116 values and the second literal word. Values/V/challenges remain data; no fold, functional, sampling or transcript theorem.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestOpeningReader
open AspisR1
```

[valid](../lean/refine/AspisHonestOpeningReader.lean:35) — full statement:

```lean
theorem valid (p : Data) (v : LiteralTranscript.VWord) (i : Fin 6) :
    LiteralTranscript.valid (25+i.val) (message p v i)
```

[get_rows](../lean/refine/AspisHonestOpeningReader.lean:39) — full statement:

```lean
theorem get_rows (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) (i : Fin 6) :
    (rows rs p v ch)[25+i.val]? = some (message p v i, ch i)
```

[at25](../lean/refine/AspisHonestOpeningReader.lean:47) — full statement:

```lean
theorem at25 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 25 (CircleRecordCodec.decode 0) =
      some p.row25
```

[at26](../lean/refine/AspisHonestOpeningReader.lean:62) — full statement:

```lean
theorem at26 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 26 (CircleRecordCodec.decode 1) =
      some p.row26
```

[at27](../lean/refine/AspisHonestOpeningReader.lean:77) — full statement:

```lean
theorem at27 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 27 (OpeningRecordCodec.decode .gamma) =
      some p.row27
```

[at28](../lean/refine/AspisHonestOpeningReader.lean:92) — full statement:

```lean
theorem at28 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 28 (OpeningRecordCodec.decode .kappa) =
      some p.row28
```

[at29](../lean/refine/AspisHonestOpeningReader.lean:107) — full statement:

```lean
theorem at29 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 29 (OpeningRecordCodec.decode .first) =
      some p.row29
```

[at30](../lean/refine/AspisHonestOpeningReader.lean:122) — full statement:

```lean
theorem at30 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 30 (OpeningRecordCodec.decode .second) =
      some p.row30
```

[readGamma](../lean/refine/AspisHonestOpeningReader.lean:137) — full statement:

```lean
theorem readGamma (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readGamma (rows rs p v ch) = some ⟨p.row25, p.row26, p.row27⟩
```

[readKappa](../lean/refine/AspisHonestOpeningReader.lean:145) — full statement:

```lean
theorem readKappa (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readKappa (rows rs p v ch) = some ⟨⟨p.row25, p.row26, p.row27⟩, p.row28⟩
```

[readFirst](../lean/refine/AspisHonestOpeningReader.lean:153) — full statement:

```lean
theorem readFirst (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readFirst (rows rs p v ch) = some ⟨⟨⟨p.row25, p.row26, p.row27⟩, p.row28⟩, p.row29⟩
```

[readSecond](../lean/refine/AspisHonestOpeningReader.lean:161) — full statement:

```lean
theorem readSecond (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readSecond (rows rs p v ch) = some ⟨⟨⟨⟨p.row25, p.row26, p.row27⟩, p.row28⟩, p.row29⟩, p.row30⟩
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestPlacedClosure.lean

All M31 production families, direct balance and both actual/Boolean H1 sums on the same placed trace. No model acceptance.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestPlacedClosure
open R0P AspisR1 HonestDigestPlacement
```

[high_zero](../lean/refine/AspisHonestPlacedClosure.lean:14) — full statement:

```lean
theorem high_zero (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024) (hc : 16 ≤ c.val) :
    trace d c b = 0
```

[production](../lean/refine/AspisHonestPlacedClosure.lean:23) — full statement:

```lean
theorem production (d : HonestSpend.Data) (lam : K) :
    ProductionHolds (HonestSpend.statement d) lam 0 (trace d)
```

[production_balance](../lean/refine/AspisHonestPlacedClosure.lean:30) — full statement:

```lean
theorem production_balance (d : HonestSpend.Data) (lam : K) :
    ProductionHolds (HonestSpend.statement d) lam 0 (trace d) ∧
      CopyLinkBalance (HonestSpend.statement d) (trace d)
```

[helper_sums](../lean/refine/AspisHonestPlacedClosure.lean:35) — full statement:

```lean
theorem helper_sums (d : HonestSpend.Data) :
    (∑ b : Fin 1024, trace d 26 b) = 0 ∧
      (∑ b ∈ copyInactiveRows, trace d 26 b) = 0
```

[boolean_helper_sums](../lean/refine/AspisHonestPlacedClosure.lean:40) — full statement:

```lean
theorem boolean_helper_sums (d : HonestSpend.Data) :
    Sumcheck.bsumB 10 (fun b => trace d 26 (rowOf b)) = 0 ∧
      Sumcheck.bsumB 10 (fun b =>
        (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
          trace d 26 (rowOf b)) = 0
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestPlacedFamilies.lean

Closes value, path and asset families on the placed trace; excludes schedule/copy until their separate proofs.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestPlacedFamilies
open R0P AspisR1 HonestDigestPlacement
```

[value_holds](../lean/refine/AspisHonestPlacedFamilies.lean:13) — full statement:

```lean
theorem value_holds (d : HonestSpend.Data) :
    Holds valueFamily (HonestSpend.statement d) (trace d)
```

[path_holds](../lean/refine/AspisHonestPlacedFamilies.lean:30) — full statement:

```lean
theorem path_holds (d : HonestSpend.Data) :
    Holds pathFamily (HonestSpend.statement d) (trace d)
```

[asset_cells](../lean/refine/AspisHonestPlacedFamilies.lean:44) — full statement:

```lean
theorem asset_cells (d : HonestSpend.Data) :
    trace d 1 44 = d.asset ∧ trace d 1 508 = d.asset
```

[asset_holds](../lean/refine/AspisHonestPlacedFamilies.lean:52) — full statement:

```lean
theorem asset_holds (d : HonestSpend.Data) :
    Holds assetFamily (HonestSpend.statement d) (trace d)
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestPlacedRegistry.lean

Direct per-enabled-link balance for all 136 production entries, from the named tuple lemmas; no probabilistic LogUp implication.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestPlacedRegistry
open R0P AspisR1 HonestDigestPlacement
```

[balance](../lean/refine/AspisHonestPlacedRegistry.lean:13) — full statement:

```lean
theorem balance (d : HonestSpend.Data) :
    CopyLinkBalance (HonestSpend.statement d) (trace d)
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestPlacedSchedule.lean

Actual destination initial/absorption support after block relocation; no assumed schedule.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestPlacedSchedule
open R0P AspisR1 HonestDigestPlacement
```

[fallback_read](../lean/refine/AspisHonestPlacedSchedule.lean:11) — full statement:

```lean
theorem fallback_read (d : HonestSpend.Data) (b : Fin 57)
    (h0 : b.val ≠ 0) (hi : ¬ (1 ≤ b.val ∧ b.val < 4))
    (hn : ¬ (25 ≤ b.val ∧ b.val < 27)) (hc : ¬ (30 ≤ b.val ∧ b.val < 33))
    (ha : ¬ (33 ≤ b.val ∧ b.val < 54)) (r : Fin 16) :
    poseidonState (trace d) b r = poseidonState (HonestLinkedTrace.trace d) b r
```

[full_initial](../lean/refine/AspisHonestPlacedSchedule.lean:20) — full statement:

```lean
theorem full_initial (d : HonestSpend.Data) (b : Fin 57)
    (hb : ScheduleFull (HonestSpend.statement d).variant b.val) (c : Fin 16) :
    poseidonState (trace d) b 0 c = scheduleTarget (HonestSpend.statement d).variant b.val c
```

[node_initial](../lean/refine/AspisHonestPlacedSchedule.lean:63) — full statement:

```lean
theorem node_initial (d : HonestSpend.Data) (b : Fin 57)
    (hb : ScheduleNode b.val) (c : Fin 8) : poseidonState (trace d) b 0 (c.castAdd 8) = 0
```

[absorption](../lean/refine/AspisHonestPlacedSchedule.lean:77) — full statement:

```lean
theorem absorption (d : HonestSpend.Data) (b : Fin 57) (c : Fin 16)
    (hc : ScheduleAbsorbs (HonestSpend.statement d).variant b.val c.val) :
    poseidonState (trace d) b 12 c = 0
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestRegistryPaths.lean

Membership/append and empty-slot tuple links, with actual right tweak; excludes global composition until balance.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestRegistryPaths
open R0P AspisR1 HonestDigestPlacement HonestCopyPatterns
```

[eq_of_pattern](../lean/refine/AspisHonestRegistryPaths.lean:11) — full statement:

```lean
private theorem eq_of_pattern {A : Trace K} {tag : Nat} {p q : CopyEndpoint}
    (h : copyPatternTuple (copyPatterns p.pattern) (fun c => A (Fin.castLE (by omega) c) p.row) =
      copyPatternTuple (copyPatterns q.pattern) (fun c => A (Fin.castLE (by omega) c) q.row)) :
    copyEndpointTuple A tag p = copyEndpointTuple A tag q
```

[path_left](../lean/refine/AspisHonestRegistryPaths.lean:16) — full statement:

```lean
theorem path_left (d : HonestSpend.Data) (tag : Nat) (i : Fin 24) :
    copyEndpointTuple (trace d) tag ⟨succRow (pathBaseRow i), 0, 1⟩ = copyEndpointTuple (trace d) tag ⟨poseidonBlockRow (nodeBlock i) 12, 0, 1⟩
```

[path_right](../lean/refine/AspisHonestRegistryPaths.lean:26) — full statement:

```lean
theorem path_right (d : HonestSpend.Data) (tag : Nat) (i : Fin 24) :
    copyEndpointTuple (trace d) tag ⟨succRow (pathBaseRow i), 0, 13⟩ = copyEndpointTuple (trace d) tag ⟨poseidonBlockRow (nodeBlock i) 0, 0, 10⟩
```

[path_output](../lean/refine/AspisHonestRegistryPaths.lean:36) — full statement:

```lean
theorem path_output (d : HonestSpend.Data) (tag : Nat) (i : Fin 23) :
    copyEndpointTuple (trace d) tag ⟨poseidonBlockRow (nodeBlock i.castSucc) 11, 0, 1⟩ = copyEndpointTuple (trace d) tag ⟨pathBaseRow i.succ, 0, 12⟩
```

[input_leaf](../lean/refine/AspisHonestRegistryPaths.lean:46) — full statement:

```lean
theorem input_leaf (d : HonestSpend.Data) (tag : Nat)  :
    copyEndpointTuple (trace d) tag ⟨59, 0, 1⟩ = copyEndpointTuple (trace d) tag ⟨913, 0, 12⟩
```

[append_copy](../lean/refine/AspisHonestRegistryPaths.lean:56) — full statement:

```lean
theorem append_copy (d : HonestSpend.Data) (tag : Nat) (i : Fin 20) :
    copyEndpointTuple (trace d) tag ⟨poseidonBlockRow ⟨33+i.val, by omega⟩ 11, 0, 1⟩ = copyEndpointTuple (trace d) tag ⟨poseidonBlockRow ⟨34+i.val, by omega⟩ 12, 0, 1⟩
```

[input_right_zero](../lean/refine/AspisHonestRegistryPaths.lean:66) — full statement:

```lean
theorem input_right_zero (d : HonestSpend.Data) (j : Fin 8) :
    AppendNode.right (trace d) 4 j = 0
```

[append_right_zero](../lean/refine/AspisHonestRegistryPaths.lean:73) — full statement:

```lean
theorem append_right_zero (d : HonestSpend.Data) (j : Fin 8) :
    AppendNode.right (trace d) 33 j = 0
```

[empty_input](../lean/refine/AspisHonestRegistryPaths.lean:85) — full statement:

```lean
theorem empty_input (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨64,0,10⟩ =
      copyEndpointTuple (trace d) tag ⟨1017,0,11⟩
```

[empty_direction](../lean/refine/AspisHonestRegistryPaths.lean:97) — full statement:

```lean
theorem empty_direction (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨913,0,6⟩ =
      copyEndpointTuple (trace d) tag ⟨1017,1,7⟩
```

[empty_output](../lean/refine/AspisHonestRegistryPaths.lean:107) — full statement:

```lean
theorem empty_output (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1018,0,11⟩ =
      copyEndpointTuple (trace d) tag ⟨528,0,10⟩
```

[change_pair](../lean/refine/AspisHonestRegistryPaths.lean:119) — full statement:

```lean
theorem change_pair (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨523,1,1⟩ =
      copyEndpointTuple (trace d) tag ⟨540,1,1⟩
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestRegistryPrefix.lean

Sponge carries and owner/key/salt/value/positivity tuple links; excludes the rest of the registry.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestRegistryPrefix
open R0P AspisR1 HonestDigestPlacement HonestCopyPatterns
```

[input_abs](../lean/refine/AspisHonestRegistryPrefix.lean:13) — full statement:

```lean
theorem input_abs (d : HonestSpend.Data) (b : Fin 3) (j : Fin 8) :
    trace d (j.castAdd 21) (poseidonBlockRow ⟨1+b.val, by omega⟩ 12) =
      HonestHashChain.noteChunks (ownerKey d.sk) 2 d.asset d.salt b.val j
```

[change_abs](../lean/refine/AspisHonestRegistryPrefix.lean:19) — full statement:

```lean
theorem change_abs (d : HonestSpend.Data) (b : Fin 3) (j : Fin 8) :
    trace d (j.castAdd 21) (poseidonBlockRow ⟨30+b.val, by omega⟩ 12) =
      HonestHashChain.noteChunks d.changeOwner 1 d.asset d.changeSalt b.val j
```

[nullifier_abs](../lean/refine/AspisHonestRegistryPrefix.lean:25) — full statement:

```lean
theorem nullifier_abs (d : HonestSpend.Data) (b : Fin 2) (j : Fin 8) :
    trace d (j.castAdd 21) (poseidonBlockRow ⟨25+b.val, by omega⟩ 12) =
      (if b.val = 0 then d.sk else d.salt) j
```

[owner_abs](../lean/refine/AspisHonestRegistryPrefix.lean:31) — full statement:

```lean
theorem owner_abs (d : HonestSpend.Data) (j : Fin 8) : trace d (j.castAdd 21) 12 = d.sk j
```

[late](../lean/refine/AspisHonestRegistryPrefix.lean:35) — full statement:

```lean
theorem late (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    trace d c b = HonestValueTrace.putValues (HonestAssetTrace.seed d) c b
```

[eq_of_pattern](../lean/refine/AspisHonestRegistryPrefix.lean:39) — full statement:

```lean
private theorem eq_of_pattern {A : Trace K} {tag : Nat} {p q : CopyEndpoint}
    (h : copyPatternTuple (copyPatterns p.pattern) (fun c => A (Fin.castLE (by omega) c) p.row) =
      copyPatternTuple (copyPatterns q.pattern) (fun c => A (Fin.castLE (by omega) c) q.row)) :
    copyEndpointTuple A tag p = copyEndpointTuple A tag q
```

[link0](../lean/refine/AspisHonestRegistryPrefix.lean:44) — full statement:

```lean
theorem link0 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨27, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨32, 0, 0⟩
```

[link1](../lean/refine/AspisHonestRegistryPrefix.lean:52) — full statement:

```lean
theorem link1 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨43, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨48, 0, 0⟩
```

[link2](../lean/refine/AspisHonestRegistryPrefix.lean:60) — full statement:

```lean
theorem link2 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨411, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨416, 0, 0⟩
```

[link5](../lean/refine/AspisHonestRegistryPrefix.lean:68) — full statement:

```lean
theorem link5 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨491, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨496, 0, 0⟩
```

[link6](../lean/refine/AspisHonestRegistryPrefix.lean:76) — full statement:

```lean
theorem link6 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨507, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨512, 0, 0⟩
```

[link7](../lean/refine/AspisHonestRegistryPrefix.lean:84) — full statement:

```lean
theorem link7 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨11, 0, 1⟩ =
      copyEndpointTuple (trace d) tag ⟨28, 0, 1⟩
```

[link8](../lean/refine/AspisHonestRegistryPrefix.lean:95) — full statement:

```lean
theorem link8 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨12, 0, 1⟩ =
      copyEndpointTuple (trace d) tag ⟨412, 0, 1⟩
```

[link9](../lean/refine/AspisHonestRegistryPrefix.lean:106) — full statement:

```lean
theorem link9 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨44, 0, 2⟩ =
      copyEndpointTuple (trace d) tag ⟨428, 0, 3⟩
```

[link10](../lean/refine/AspisHonestRegistryPrefix.lean:122) — full statement:

```lean
theorem link10 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨60, 0, 4⟩ =
      copyEndpointTuple (trace d) tag ⟨428, 0, 5⟩
```

[link11](../lean/refine/AspisHonestRegistryPrefix.lean:137) — full statement:

```lean
theorem link11 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨44, 0, 6⟩ =
      copyEndpointTuple (trace d) tag ⟨1008, 0, 7⟩
```

[link13](../lean/refine/AspisHonestRegistryPrefix.lean:152) — full statement:

```lean
theorem link13 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨508, 0, 6⟩ =
      copyEndpointTuple (trace d) tag ⟨1012, 0, 7⟩
```

[link14](../lean/refine/AspisHonestRegistryPrefix.lean:167) — full statement:

```lean
theorem link14 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1008, 0, 7⟩ =
      copyEndpointTuple (trace d) tag ⟨1014, 0, 6⟩
```

[link15](../lean/refine/AspisHonestRegistryPrefix.lean:180) — full statement:

```lean
theorem link15 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1010, 0, 7⟩ =
      copyEndpointTuple (trace d) tag ⟨1014, 0, 8⟩
```

[link16](../lean/refine/AspisHonestRegistryPrefix.lean:193) — full statement:

```lean
theorem link16 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1012, 0, 7⟩ =
      copyEndpointTuple (trace d) tag ⟨1015, 0, 8⟩
```

[link17](../lean/refine/AspisHonestRegistryPrefix.lean:206) — full statement:

```lean
theorem link17 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1014, 0, 9⟩ =
      copyEndpointTuple (trace d) tag ⟨1015, 0, 6⟩
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestSemanticIdentities.lean

Milestone 7 local join of full M31 production, direct registry balance, H1 sums, exact embedded committed-word encoding and actual Wide sumcheck checks. Only construction data are parameters. Actual transcript/oracle realization and authentication remain open.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestSemanticIdentities
open R0P AspisR1 AspisWideTower AspisWide.InitialEncoder
open SemanticCoefficientCodec
```

[honest_semantic_identities](../lean/refine/AspisHonestSemanticIdentities.lean:15) — full statement:

```lean
theorem honest_semantic_identities (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (lam : WideExact) (zc : Fin 10 → WideExact) (alpha : Fin 10 → LowWide)
    (root : AspisV8R19.SourceDuplexStep.State) :
    ProductionHolds (HonestSpend.statement d) 0 0 (HonestDigestPlacement.trace d) ∧
    CopyLinkBalance (HonestSpend.statement d) (HonestDigestPlacement.trace d) ∧
    ((∑ b : Fin 1024, HonestDigestPlacement.trace d 26 b) = 0 ∧
      (∑ b ∈ copyInactiveRows, HonestDigestPlacement.trace d 26 b) = 0) ∧
    (HonestCommittedWords.word d pi = fun c => exactInitialEncoder
      (fun r => ExactBaseProjection.embed (HonestCommittedWords.coeffs d pi c r))) ∧
    Mask.sumcheckChecksZ (Mask.maskClaimsR0 HonestSelectedSerialized.B)
      (HonestPlacedSerialization.pub d) HonestSelectedSerialized.B
      (HonestSelectedSemantic.pre lam 0 zc) 0
      (Mask.maskTotal (Mask.maskClaimsR0 HonestSelectedSerialized.B) pi
        (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d)))
      (fun i => (alpha i).val)
      (fun i => polynomial (SemanticPayloadView.coeffAt
        (HonestPlacedSerialization.payloads d pi lam 0 zc alpha root) i))
      (SemSource.honestClaims (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun i => (alpha i).val))
      (Mask.honestExtra pi (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun i => (alpha i).val))
```

[selected_values](../lean/refine/AspisHonestSemanticIdentities.lean:42) — full statement:

```lean
theorem selected_values (lam : WideExact) (zc : Fin 10 → WideExact) (alpha : Fin 10 → LowWide) :
    HonestSelectedSerialized.challenges lam 0 zc alpha 1 = 0 ∧
    HonestSelectedSerialized.challenges lam 0 zc alpha 2 = 0 ∧
    HonestSelectedSerialized.challenges lam 0 zc alpha 13 = 0 ∧
    HonestSelectedSerialized.challenges lam 0 zc alpha 14 = 0
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

## AspisHonestSumcheckChecks.lean

All four actual flat semantic sumcheck checks on decoded constructed polynomials and honest trace claims; excludes a complete semantic endpoint/transcript.

Context (read with the explicit declaration binders):

```lean
namespace AspisRefine.HonestSumcheckChecks
open R0P R0P.Sumcheck Polynomial
variable {K : Type} [Field K]
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open SemanticCoefficientCodec
```

[degrees](../lean/refine/AspisHonestSumcheckChecks.lean:12) — full statement:

```lean
theorem degrees (d n : Nat) (G : (Fin n → K) → K) (claim : K)
    (polys : Fin n → K[X]) (alpha : Fin n → K)
    (h : accept d n G claim polys alpha) : ∀ i, (polys i).natDegree ≤ d
```

[chain](../lean/refine/AspisHonestSumcheckChecks.lean:22) — full statement:

```lean
theorem chain (d n : Nat) (G : (Fin (n+2) → K) → K) (claim : K)
    (polys : Fin (n+2) → K[X]) (alpha : Fin (n+2) → K)
    (h : accept d (n+2) G claim polys alpha) :
    ∀ j : Fin (n+1), (polys j.succ).eval 0 + (polys j.succ).eval 1 =
      (polys j.castSucc).eval (alpha j.castSucc)
```

[terminal](../lean/refine/AspisHonestSumcheckChecks.lean:37) — full statement:

```lean
theorem terminal (d n : Nat) (G : (Fin (n+1) → K) → K) (claim : K)
    (polys : Fin (n+1) → K[X]) (alpha : Fin (n+1) → K)
    (h : accept d (n+1) G claim polys alpha) :
    (polys (Fin.last n)).eval (alpha (Fin.last n)) = G alpha
```

[virtual_terminal](../lean/refine/AspisHonestSumcheckChecks.lean:50) — full statement:

```lean
theorem virtual_terminal (maskClaims : (Fin 29 → K) → (Fin 29 → K) → (Fin 10 → K) → K)
    (pi : Fin 1024 ≃ Fin 1024) (pub : Public K) {F : Subfield K} (B : PackBasis F)
    (t : Trace K) (pre : Fin 14 → K) (eta : K) (alpha : Fin 10 → K) :
    Mask.virtualPolyZ maskClaims pi pub B t pre eta alpha =
      Mask.terminalZ maskClaims pub (pre 0) (pre 1) (pre 2) (pre 13) eta
        (SemSource.preZc pre) B (SemSource.honestClaims t alpha) (Mask.honestExtra pi t alpha) alpha
```

[checks](../lean/refine/AspisHonestSumcheckChecks.lean:59) — full statement:

```lean
theorem checks (maskClaims : (Fin 29 → K) → (Fin 29 → K) → (Fin 10 → K) → K)
    (pi : Fin 1024 ≃ Fin 1024) (pub : Public K) {F : Subfield K} (B : PackBasis F)
    (t : Trace K) (pre : Fin 14 → K) (eta claim : K) (alpha : Fin 10 → K)
    (polys : Fin 10 → K[X])
    (h : accept 27 10 (Mask.virtualPolyZ maskClaims pi pub B t pre eta) claim polys alpha) :
    Mask.sumcheckChecksZ maskClaims pub B pre eta claim alpha polys
      (SemSource.honestClaims t alpha) (Mask.honestExtra pi t alpha)
```

[placed_checks](../lean/refine/AspisHonestSumcheckChecks.lean:75) — full statement:

```lean
theorem placed_checks (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → SemanticCoefficientCodec.LowWide)
    (root : AspisV8R19.SourceDuplexStep.State) :
    Mask.sumcheckChecksZ (Mask.maskClaimsR0 HonestSelectedSerialized.B)
      (HonestPlacedSerialization.pub d) HonestSelectedSerialized.B
      (HonestSelectedSemantic.pre lam chi zc) 0
      (Mask.maskTotal (Mask.maskClaimsR0 HonestSelectedSerialized.B) pi
        (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d)))
      (fun i => (alpha i).val)
      (fun i => polynomial (SemanticPayloadView.coeffAt
        (HonestPlacedSerialization.payloads d pi lam chi zc alpha root) i))
      (SemSource.honestClaims (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun i => (alpha i).val))
      (Mask.honestExtra pi (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun i => (alpha i).val))
```

Data definitions (including the exact trace, embedding, selected challenge and codec definitions) remain in the linked source; no hypothesis is hidden in a new proof-bearing structure.

