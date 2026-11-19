Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**.

All declarations below are authored model results. The hypotheses and the exact
remaining composition gap are listed in RR-LEAN-ROUND178-RECORD.md. Definitions,
namespace openings and local attributes are in the linked sources. In the generic
partial-renewal file, the section variables shown below remain in scope.

## AspisRR178Campaign.lean

### `AspisRR.Round178.campaign_pair_nodup`

[AspisRR178Campaign.lean:23](../lean/refine/AspisRR178Campaign.lean#L23)

Establishes: Both actual tree logs together have distinct addresses off original END Collision. Scope: this does not reorder the intervening phases.

```lean
theorem campaign_pair_nodup (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q (run H (Round168.Fixed.campaign tape f D))) :
    ((pairTreeLog tape H).map Prod.fst).Nodup
```

### `AspisRR.Round178.staged_pair_partial_fresh`

[AspisRR178Campaign.lean:73](../lean/refine/AspisRR178Campaign.lean#L73)

Establishes: The actual staged two-tree log permits installed hits and has fresh remaining cells off Collision. Scope: this does not establish a whole-campaign product law.

```lean
theorem staged_pair_partial_fresh (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : let K := complete (Round174.stagedTable coins salt labels) H
      ¬ Round56.Collision iv Round168.Fixed.Q (run K (Round168.campaign coins f D))) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let tape := Round168.expand (Round168.decodeCoins coins)
    PartialFresh t t (pairTreeLog tape K)
```

### `AspisRR.Round178.staged_pair_product`

[AspisRR178Campaign.lean:99](../lean/refine/AspisRR178Campaign.lean#L99)

Establishes: The staged two-tree sublaw equals independent noninstalled-cell draws with its indicator. Scope: this does not identify an arbitrary supplied address map with the campaign.

```lean
theorem staged_pair_product (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (a b : Nat → Bytes) (score : View Bytes State (State × State) → ℚ) :
    let t := Round174.stagedTable coins salt labels
    let tree := perfect 18 0
    let p := bind (program a tree) fun left => bind (program b tree) fun right => .done (left,right)
    lazyMean p t (fun r => if PartialFresh t t r.1 then score r else 0) =
      mean (fun s : PartialTree.Samples a t tree × PartialTree.Samples b t tree =>
        let r := (PartialTree.log a t tree s.1 ++ PartialTree.log b t tree s.2,
          (PartialTree.root a t tree s.1,PartialTree.root b t tree s.2))
        if PartialFresh t t r.1 then score r else 0)
```

## AspisRR178Census.lean

### `AspisRR.Round178.deduplicated_G`

[AspisRR178Census.lean:22](../lean/refine/AspisRR178Census.lean#L22)

Establishes: The distinct original tree-address set has G entries off Collision. Scope: this does not assert a touch probability.

```lean
theorem deduplicated_G (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q (run H (Round168.Fixed.campaign tape f D))) :
    (touchAddresses tape H).card = G
```

### `AspisRR.Round178.deduplicated_derivations`

[AspisRR178Census.lean:33](../lean/refine/AspisRR178Census.lean#L33)

Establishes: The derivation-address set has N distinct entries. Scope: this does not assert independence of a public transcript.

```lean
theorem deduplicated_derivations (coins : Fin Round168.coinCount) :
    (Finset.univ.image (Round168.address coins)).card = Round168.Fixed.N
```

### `AspisRR.Round178.seedIndex_surjective`

[AspisRR178Census.lean:44](../lean/refine/AspisRR178Census.lean#L44)

Establishes: Every per-call seed coordinate is represented by a derivation coordinate. Scope: this does not assert distinct seed values.

```lean
theorem seedIndex_surjective : Function.Surjective seedIndex
```

### `AspisRR.Round178.deduplicated_S`

[AspisRR178Census.lean:53](../lean/refine/AspisRR178Census.lean#L53)

Establishes: The image of the seed-coordinate selector has S entries. Scope: this does not equate S with the number of derivation addresses.

```lean
theorem deduplicated_S : (Finset.univ.image seedIndex).card = S
```

### `AspisRR.Round178.seed_tests_grouped`

[AspisRR178Census.lean:60](../lean/refine/AspisRR178Census.lean#L60)

Establishes: Unioning seed tests over derivation positions equals unioning them over per-call seed coordinates. Scope: this does not change the seed decoder or constrain inputs.

```lean
theorem seed_tests_grouped (seeds : Fin S → State) (input : Bytes) :
    (∃ i : Fin Round168.Fixed.N, bytes (seeds (seedIndex i)) =
      Round123.seedSuffix (Round168.seedCandidate input)) ↔
    (∃ call : Fin S, bytes (seeds call) = Round123.seedSuffix (Round168.seedCandidate input))
```

### `AspisRR.Round178.sum_distinct_le`

[AspisRR178Census.lean:71](../lean/refine/AspisRR178Census.lean#L71)

Establishes: A nonnegative address weight summed once per address is bounded by its issued-list sum. Scope: this does not assert an oracle law.

```lean
theorem sum_distinct_le (inputs : List Bytes) (weight : Bytes → Nat) :
    (∑ input ∈ inputs.toFinset, weight input) ≤ (inputs.map weight).sum
```

### `AspisRR.Round178.distinctW_le_issuedW`

[AspisRR178Census.lean:83](../lean/refine/AspisRR178Census.lean#L83)

Establishes: The distinct-input window ledger is no larger than the existing issued ledger. Scope: this does not discharge a campaign work attachment.

```lean
theorem distinctW_le_issuedW (log : List (Bytes × State)) :
    distinctW log ≤ Round133.W (Round167.inputReads log)
```

### `AspisRR.Round178.distinctW_first_read_cap`

[AspisRR178Census.lean:90](../lean/refine/AspisRR178Census.lean#L90)

Establishes: An explicit input-width bound gives the first-read weighted-window bound. Scope: this does not assume that width bound for END.

```lean
theorem distinctW_first_read_cap (log : List (Bytes × State)) (L : Nat)
    (width : ∀ entry ∈ log, entry.1.length ≤ L) :
    distinctW log ≤ firstReads emptyTable log * (L-31)
```

## AspisRR178Clean.lean

### `AspisRR.Round178.partial_fresh_of_nodup`

[AspisRR178Clean.lean:17](../lean/refine/AspisRR178Clean.lean#L17)

Establishes: Honest read consistency, distinct keys and initial misses imply the partial-fresh data predicate. Scope: this does not assume a probability law.

```lean
theorem partial_fresh_of_nodup {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (installed current : Table I A) (tr : List (I × A))
    (extension : Extends installed current) (valid : Round172.ReadLog current tr)
    (distinct : (tr.map Prod.fst).Nodup)
    (missing : ∀ input ∈ tr.map Prod.fst, installed input = none → current input = none) :
    PartialFresh installed current tr
```

### `AspisRR.Round178.SeparateTrees.values_ne`

[AspisRR178Clean.lean:52](../lean/refine/AspisRR178Clean.lean#L52)

Establishes: Honest trees with separated leaves have unequal values under local hash injectivity. Scope: this does not assume global oracle injectivity.

```lean
theorem values_ne (a b : Nat → Bytes) (H : Bytes → State)
    (left right : Round176.HashTree)
    (wa : ∀ i, (a i).length = 514) (wb : ∀ i, (b i).length = 514)
    (leaves : ∀ i ∈ left.leaves, ∀ j ∈ right.leaves, a i ≠ b j)
    (clean : ∀ x ∈ left.inputs a H ++ right.inputs b H,
      ∀ y ∈ left.inputs a H ++ right.inputs b H, H x = H y → x = y) :
    left.value a H ≠ right.value b H
```

### `AspisRR.Round178.SeparateTrees.inputs_disjoint`

[AspisRR178Clean.lean:89](../lean/refine/AspisRR178Clean.lean#L89)

Establishes: The same honest-tree conditions give disjoint tree input sets. Scope: this does not restrict a continuation.

```lean
theorem inputs_disjoint (a b : Nat → Bytes) (H : Bytes → State)
    (left right : Round176.HashTree)
    (wa : ∀ i, (a i).length = 514) (wb : ∀ i, (b i).length = 514)
    (leaves : ∀ i ∈ left.leaves, ∀ j ∈ right.leaves, a i ≠ b j)
    (clean : ∀ x ∈ left.inputs a H ++ right.inputs b H,
      ∀ y ∈ left.inputs a H ++ right.inputs b H, H x = H y → x = y) :
    ∀ x ∈ left.inputs a H, ∀ y ∈ right.inputs b H, x ≠ y
```

### `AspisRR.Round178.staged_no_parents`

[AspisRR178Clean.lean:115](../lean/refine/AspisRR178Clean.lean#L115)

Establishes: The salt/eligible-label staged cache contains no parent address. Scope: this does not classify later public/background writes.

```lean
theorem staged_no_parents (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State) (l r : State) :
    Round174.stagedTable coins salt labels (Fixed.nodeAddress l r) = none
```

## AspisRR178FirstBound.lean

### `AspisRR.Round178.reference_first_three_term`

[AspisRR178FirstBound.lean:15](../lean/refine/AspisRR178FirstBound.lean#L15)

Establishes: The arbitrary reference program satisfies the combined first-read three-term estimate. Scope: this does not attach its reference law or budgets to END.

```lean
theorem reference_first_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, distinctW (eval (complete base H) p).1 ≤ W)
    (queries : ∀ H, firstReads emptyTable (eval (complete base H) p).1 ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round177.danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

### `AspisRR.Round178.guarded_first_three_term`

[AspisRR178FirstBound.lean:60](../lean/refine/AspisRR178FirstBound.lean#L60)

Establishes: Honest guarded writes give unnormalized first-bad domination by that reference estimate. Scope: this does not assume or prove the whole-campaign guard instance.

```lean
theorem guarded_first_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (entries : (Fin M → State) → List (Bytes × State))
    (shape : ∀ values entry, entry ∈ entries values →
      Round177.danger labels seeds guards seedDecode guardDecode values entry.1)
    (good : (Fin M → State) → View Bytes State O → Prop)
    (windows : ∀ H, distinctW (eval (complete base H) p).1 ≤ W)
    (queries : ∀ H, firstReads emptyTable (eval (complete base H) p).1 ≤ Q) :
    mean (fun values : Fin M → State =>
      lazyMean p (Round167.cacheWrites (entries values) base) (fun r =>
        if good values r ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
          Round177.danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

## AspisRR178FirstReads.lean

### `AspisRR.Round178.distinct_test`

[AspisRR178FirstReads.lean:19](../lean/refine/AspisRR178FirstReads.lean#L19)

Establishes: Distinct address tests preserve the exact existence of an address-based hit. Scope: this does not alter or reconstruct oracle answers.

```lean
theorem distinct_test (log : List (Bytes × State)) (test : Bytes → Prop) :
    (∃ input answer, (input,answer) ∈ log ∧ test input) ↔
      (∃ input answer, (input,answer) ∈ distinctLog log ∧ test input)
```

### `AspisRR.Round178.distinct_length`

[AspisRR178FirstReads.lean:32](../lean/refine/AspisRR178FirstReads.lean#L32)

Establishes: The distinct test-list length equals firstReads from emptyTable. Scope: this does not identify it with a suffix-relative miss count.

```lean
theorem distinct_length (log : List (Bytes × State)) :
    (distinctLog log).length = firstReads emptyTable log
```

### `AspisRR.Round178.fixed_first_touch`

[AspisRR178FirstReads.lean:39](../lean/refine/AspisRR178FirstReads.lean#L39)

Establishes: A fixed log satisfies the touch/seed estimate using first reads. Scope: this does not require independent inventories.

```lean
theorem fixed_first_touch (M G : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (log : List (Bytes × State)) :
    mean (fun values : Fin M → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ Round176.coordinateHit pick decode values input
        then (1:ℚ) else 0) ≤ (firstReads emptyTable log:ℚ)*G/(2:ℚ)^256
```

### `AspisRR.Round178.reference_first_touch`

[AspisRR178FirstReads.lean:48](../lean/refine/AspisRR178FirstReads.lean#L48)

Establishes: The same estimate holds for an arbitrary adaptive reference program with the stated first-read budget. Scope: this does not attach that budget to the actual campaign.

```lean
theorem reference_first_touch {O : Type} (M G Q : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (p : Program Bytes State O) (base : Table Bytes State)
    (queries : ∀ H, firstReads emptyTable (eval (complete base H) p).1 ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ Round176.coordinateHit pick decode values input
        then (1:ℚ) else 0)) ≤ (Q:ℚ)*G/(2:ℚ)^256
```

### `AspisRR.Round178.fixed_first_windows`

[AspisRR178FirstReads.lean:66](../lean/refine/AspisRR178FirstReads.lean#L66)

Establishes: A fixed log satisfies the label-window estimate using the distinct-input window ledger. Scope: this does not attach an eligible-label inventory.

```lean
theorem fixed_first_windows (M B : Nat) (pick : Fin B → Fin M)
    (log : List (Bytes × State)) :
    mean (fun values : Fin M → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ Round177.projectedWindow pick values input
        then (1:ℚ) else 0) ≤ (distinctW log:ℚ)*B/(2:ℚ)^256
```

### `AspisRR.Round178.reference_first_windows`

[AspisRR178FirstReads.lean:74](../lean/refine/AspisRR178FirstReads.lean#L74)

Establishes: The distinct-window estimate integrates over arbitrary reference oracle branches. Scope: this does not attach reference independence to END.

```lean
theorem reference_first_windows {O : Type} (M B W : Nat) (pick : Fin B → Fin M)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, distinctW (eval (complete base H) p).1 ≤ W) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ Round177.projectedWindow pick values input
        then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(2:ℚ)^256
```

### `AspisRR.Round178.suffix_relative_count_counterexample`

[AspisRR178FirstReads.lean:90](../lean/refine/AspisRR178FirstReads.lean#L90)

Establishes: A cached repeated input tests a candidate although its suffix-relative miss count is zero. Scope: this does not refute the END empty-table first-read kernel.

```lean
theorem suffix_relative_count_counterexample (value : State) :
    let base := put (emptyTable : Table Bytes State) [] value
    let log := [([],value),([],value)]
    firstReads base log = 0 ∧ firstReads emptyTable log = 1 ∧
      ∃ input answer, (input,answer) ∈ log ∧
        Round176.coordinateHit (fun i : Fin 1 => i) (fun _ _ => bytes value)
          (fun _ => value) input
```

## AspisRR178FixedTrees.lean

### `AspisRR.Round178.staged_leaf_address`

[AspisRR178FixedTrees.lean:16](../lean/refine/AspisRR178FixedTrees.lean#L16)

Establishes: Every actual staged leaf address equals the address selected by its sampled salt. Scope: this does not assert blindness.

```lean
theorem staged_leaf_address (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (i : Fin Round168.Fixed.N) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let t := Round168.expand (Round168.decodeCoins coins)
    Round168.Fixed.indexedAddress t (Round156.base (i.val / Round168.Fixed.L)) K
      (i.val % Round168.Fixed.L) = Round168.leafAddress salt i
```

### `AspisRR.Round178.leafCoord_parts`

[AspisRR178FixedTrees.lean:60](../lean/refine/AspisRR178FixedTrees.lean#L60)

Establishes: The fixed global leaf coordinate has the stated call and position components. Scope: this does not assert an oracle law.

```lean
theorem leafCoord_parts (call : Fin 2) (i : Nat) (bound : i < Round168.Fixed.L) :
    (leafCoord call i).val / Round168.Fixed.L = call.val ∧
      (leafCoord call i).val % Round168.Fixed.L = i
```

### `AspisRR.Round178.staged_fixed_leaf`

[AspisRR178FixedTrees.lean:68](../lean/refine/AspisRR178FixedTrees.lean#L68)

Establishes: Each in-range actual leaf address equals the fixed salt-stage map. Scope: this does not cover out-of-range leaves as campaign coordinates.

```lean
theorem staged_fixed_leaf (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (call : Fin 2)
    (i : Nat) (bound : i < Round168.Fixed.L) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    Round177.callLeafAddress tape K call i = fixedLeaf salt call i
```

### `AspisRR.Round178.program_congr_leaves`

[AspisRR178FixedTrees.lean:80](../lean/refine/AspisRR178FixedTrees.lean#L80)

Establishes: Agreeing leaf maps give identical tree programs. Scope: this does not identify their surrounding phases.

```lean
theorem program_congr_leaves (a b : Nat → Bytes) (tree : Round176.HashTree)
    (same : ∀ i ∈ tree.leaves, a i = b i) : program a tree = program b tree
```

### `AspisRR.Round178.staged_fixed_program`

[AspisRR178FixedTrees.lean:88](../lean/refine/AspisRR178FixedTrees.lean#L88)

Establishes: The actual staged tree program equals the salt-stage fixed program. Scope: this does not move the public phases.

```lean
theorem staged_fixed_program (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (call : Fin 2) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    program (Round177.callLeafAddress tape K call) (perfect 18 0) =
      program (fixedLeaf salt call) (perfect 18 0)
```

### `AspisRR.Round178.staged_pair_eval`

[AspisRR178FixedTrees.lean:104](../lean/refine/AspisRR178FixedTrees.lean#L104)

Establishes: The fixed two-tree program evaluates to the original pair of tree logs. Scope: this does not equate that block with the full interleaved experiment.

```lean
theorem staged_pair_eval (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    let p := bind (program (fixedLeaf salt 0) (perfect 18 0)) fun left =>
      bind (program (fixedLeaf salt 1) (perfect 18 0)) fun right => .done (left,right)
    (eval K p).1 = pairTreeLog tape K
```

### `AspisRR.Round178.fixed_pair_product`

[AspisRR178FixedTrees.lean:123](../lean/refine/AspisRR178FixedTrees.lean#L123)

Establishes: The fixed-address tree block has the partial product law with its indicator. Scope: this does not factor an original END background.

```lean
theorem fixed_pair_product (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (score : View Bytes State (State × State) → ℚ) :
    let t := Round174.stagedTable coins salt labels
    let tree := perfect 18 0
    let p := bind (program (fixedLeaf salt 0) tree) fun left =>
      bind (program (fixedLeaf salt 1) tree) fun right => .done (left,right)
    lazyMean p t (fun r => if PartialFresh t t r.1 then score r else 0) =
      mean (fun s : PartialTree.Samples (fixedLeaf salt 0) t tree ×
          PartialTree.Samples (fixedLeaf salt 1) t tree =>
        let r := (PartialTree.log (fixedLeaf salt 0) t tree s.1 ++
          PartialTree.log (fixedLeaf salt 1) t tree s.2,
          (PartialTree.root (fixedLeaf salt 0) t tree s.1,PartialTree.root (fixedLeaf salt 1) t tree s.2))
        if PartialFresh t t r.1 then score r else 0)
```

## AspisRR178Partial.lean

Ambient variables (in addition to the opened namespaces in the source):

```lean
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]
```

### `AspisRR.Round178.extends_put`

[AspisRR178Partial.lean:40](../lean/refine/AspisRR178Partial.lean#L40)

Establishes: A consistent write preserves extension of the installed table. Scope: this does not assert a probability law.

```lean
theorem extends_put (installed current : Table I A) (extension : Extends installed current)
    (input : I) (answer : A)
    (valid : ∀ value, installed input = some value → answer = value) :
    Extends installed (put current input answer)
```

### `AspisRR.Round178.partialMean_const`

[AspisRR178Partial.lean:49](../lean/refine/AspisRR178Partial.lean#L49)

Establishes: Partial renewal preserves a constant score. Scope: this does not assert freshness.

```lean
theorem partialMean_const (p : Program I A O) (installed : Table I A) (c : ℚ) :
    partialMean installed p (fun _ => c) = c
```

### `AspisRR.Round178.partial_fresh_law`

[AspisRR178Partial.lean:57](../lean/refine/AspisRR178Partial.lean#L57)

Establishes: Lazy and partial-renewal laws agree with the partial-fresh indicator on both sides. Scope: this does not condition or normalize by its mass.

```lean
theorem partial_fresh_law (p : Program I A O) (installed current : Table I A)
    (extension : Extends installed current) (score : View I A O → ℚ) :
    lazyMean p current (fun r => if PartialFresh installed current r.1 then score r else 0) =
      partialMean installed p (fun r => if PartialFresh installed current r.1 then score r else 0)
```

### `AspisRR.Round178.partial_bind`

[AspisRR178Partial.lean:82](../lean/refine/AspisRR178Partial.lean#L82)

Establishes: Partial renewal composes sequential programs while preserving their complete logs. Scope: this does not identify the original campaign phase order.

```lean
theorem partial_bind {X Y : Type} (p : Program I A X) (next : X → Program I A Y)
    (installed : Table I A) (score : View I A Y → ℚ) :
    partialMean installed (bind p next) score =
      partialMean installed p (fun r => partialMean installed (next r.2)
        (fun s => score (r.1 ++ s.1,s.2)))
```

## AspisRR178TerminalProduct.lean

### `AspisRR.Round178.fixed_pair_clean`

[AspisRR178TerminalProduct.lean:21](../lean/refine/AspisRR178TerminalProduct.lean#L21)

Establishes: Original END Collision exclusion implies freshness of the fixed two-tree evaluation on the injective-salt branch. Scope: this does not assert uniformity conditioned on the clean event.

```lean
theorem fixed_pair_clean (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : let K := complete (Round174.stagedTable coins salt labels) H
      ¬ Round56.Collision iv Round168.Fixed.Q (run K (Round168.campaign coins f D))) :
    let t := Round174.stagedTable coins salt labels
    let p := bind (program (fixedLeaf salt 0) (perfect 18 0)) fun left =>
      bind (program (fixedLeaf salt 1) (perfect 18 0)) fun right => .done (left,right)
    PartialFresh t t (eval (complete t H) p).1
```

### `AspisRR.Round178.fixed_pair_terminal_product`

[AspisRR178TerminalProduct.lean:39](../lean/refine/AspisRR178TerminalProduct.lean#L39)

Establishes: An arbitrary continuation retains the exact tree-product law, honest cache and full views. Scope: this does not join this block to the original intervening public/background phases.

```lean
theorem fixed_pair_terminal_product {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : State × State → Program Bytes State O)
    (score : View Bytes State (State × State) → View Bytes State O → ℚ) :
    let t := Round174.stagedTable coins salt labels
    let tree := perfect 18 0
    let p := bind (program (fixedLeaf salt 0) tree) fun left =>
      bind (program (fixedLeaf salt 1) tree) fun right => .done (left,right)
    lazyMean p t (fun r => if PartialFresh t t r.1 then
      lazyMean (post r.2) (Round167.cacheWrites r.1 t) (score r) else 0) =
      mean (fun s : PartialTree.Samples (fixedLeaf salt 0) t tree ×
          PartialTree.Samples (fixedLeaf salt 1) t tree =>
        let r := (PartialTree.log (fixedLeaf salt 0) t tree s.1 ++
          PartialTree.log (fixedLeaf salt 1) t tree s.2,
          (PartialTree.root (fixedLeaf salt 0) t tree s.1,PartialTree.root (fixedLeaf salt 1) t tree s.2))
        if PartialFresh t t r.1 then
          lazyMean (post r.2) (Round167.cacheWrites r.1 t) (score r) else 0)
```

### `AspisRR.Round178.RootFactor.roots_first`

[AspisRR178TerminalProduct.lean:80](../lean/refine/AspisRR178TerminalProduct.lean#L80)

Establishes: An explicit sample permutation groups both public roots before the non-root cells. Scope: this does not erase retained caches or assert a uniform posterior.

```lean
theorem roots_first (a b : Nat → Bytes) (t : Table Bytes State) (n i : Nat)
    (score : PartialTree.Samples a t (perfect (n+1) i) ×
      PartialTree.Samples b t (perfect (n+1) i) → ℚ) :
    mean score = mean (fun roots : State × State =>
      mean (fun body : Body a t n i × Body b t n i =>
        score (assemble a t n i body.1 roots.1,assemble b t n i body.2 roots.2)))
```

## AspisRR178Trees.lean

### `AspisRR.Round178.PartialTree.cell_law`

[AspisRR178Trees.lean:28](../lean/refine/AspisRR178Trees.lean#L28)

Establishes: An installed cell consumes Unit and an absent cell consumes one uniform State. Scope: this does not assert anything about a complete campaign.

```lean
theorem cell_law (v : Option State) (score : State → ℚ) :
    (match v with
     | some value => score value
     | none => mean score) =
      mean (fun s : Cell v => score (answer v s))
```

### `AspisRR.Round178.PartialTree.product_law`

[AspisRR178Trees.lean:64](../lean/refine/AspisRR178Trees.lean#L64)

Establishes: A tree with no installed parent has the partial-renewal product law. Scope: this does not claim all original reads are fresh.

```lean
theorem product_law (a : Nat → Bytes) (installed : Table Bytes State)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (tree : Round176.HashTree) (score : View Bytes State State → ℚ) :
    partialMean installed (program a tree) score =
      mean (fun s : Samples a installed tree => score (log a installed tree s,root a installed tree s))
```

### `AspisRR.Round178.PartialTree.two_tree_law`

[AspisRR178Trees.lean:96](../lean/refine/AspisRR178Trees.lean#L96)

Establishes: Two trees retain installed hits and complete logs under the unnormalized partial-fresh law. Scope: this does not reorder the original public/background phases.

```lean
theorem two_tree_law (a b : Nat → Bytes) (left right : Round176.HashTree)
    (installed current : Table Bytes State) (extension : Extends installed current)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (score : View Bytes State (State × State) → ℚ) :
    let p := bind (program a left) fun l => bind (program b right) fun r => .done (l,r)
    lazyMean p current (fun r => if PartialFresh installed current r.1 then score r else 0) =
      mean (fun s : Samples a installed left × Samples b installed right =>
        let r := (log a installed left s.1 ++ log b installed right s.2,
          (root a installed left s.1,root b installed right s.2))
        if PartialFresh installed current r.1 then score r else 0)
```
