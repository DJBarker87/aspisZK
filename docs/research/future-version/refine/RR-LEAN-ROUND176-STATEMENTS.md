Round 176 full theorem statements. All statements are authored model mathematics.

Scope and hypothesis interpretation are in RR-LEAN-ROUND176-RECORD.md.


**AspisRR.Round176.suffix_bytes** — `lean/refine/AspisRR176Addresses.lean:19`

```lean
theorem suffix_bytes (value : State) : Round123.seedSuffix (bytes value) = bytes value
```


**AspisRR.Round176.leaf_touch_candidate** — `lean/refine/AspisRR176Addresses.lean:22`

```lean
theorem leaf_touch_candidate (salt : State) :
    touchCandidate ([16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes salt) =
      bytes salt
```


**AspisRR.Round176.parent_touch_candidate** — `lean/refine/AspisRR176Addresses.lean:32`

```lean
theorem parent_touch_candidate (left right : State) :
    touchCandidate (Fixed.nodeAddress left right) = bytes left
```


**AspisRR.Round176.indexed_address_frame** — `lean/refine/AspisRR176Addresses.lean:42`

```lean
theorem indexed_address_frame (σ : Leaf → Nat → State) (b : Leaf) (i : Nat) :
    Round163Core.indexedAddress σ b i =
      [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (σ b i)
```


**AspisRR.Round176.tree_touch_shape** — `lean/refine/AspisRR176Addresses.lean:61`

```lean
theorem tree_touch_shape (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) (entry : Bytes × State)
    (mem : entry ∈ Round163Core.indexedLog σ b H n i) :
    treeTouch σ b H n i entry.1
```


**AspisRR.Round176.tree_touch_coverage** — `lean/refine/AspisRR176Addresses.lean:90`

```lean
theorem tree_touch_coverage {O : Type} (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n i : Nat) (base : Table Bytes State)
    (p : Program Bytes State O) :
    Round132.StoppedCoverage (fun a c e => a = c ∧ e = Equiv.refl State)
      (Round167.stopBefore (treeTouch σ b H n i) p)
      (Round167.stopBefore (treeTouch σ b H n i) p)
      (Round167.cacheWrites (Round163Core.indexedLog σ b H n i) base) base
```


**AspisRR.Round176.campaign_touch_count** — `lean/refine/AspisRR176Addresses.lean:103`

```lean
theorem campaign_touch_count (σ τ : Leaf → Nat → State) (b c : Leaf) (H : Bytes → State) :
    (Round174.saltGuards σ b 18 0).length +
      (Round174.saltGuards τ c 18 0).length +
      (Round174.childGuards σ b H 18 0).length +
      (Round174.childGuards τ c H 18 0).length = touchCount
```


**AspisRR.Round176.campaign_tree_included** — `lean/refine/AspisRR176CampaignFresh.lean:15`

```lean
theorem campaign_tree_included (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (a : Fin 2) (entry : Bytes × State)
    (mem : entry ∈ Round163Core.indexedLog
      (Round168.Fixed.saltAt tape H (Round156.base a.val)) (Round156.base a.val) H 18 0) :
    entry ∈ (run H (Round168.Fixed.campaign tape f D)).1
```


**AspisRR.Round176.campaign_hash_injective** — `lean/refine/AspisRR176CampaignFresh.lean:33`

```lean
theorem campaign_hash_injective (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q (run H (Round168.Fixed.campaign tape f D))) :
    ∀ x ∈ (run H (Round168.Fixed.campaign tape f D)).1.map Prod.fst,
      ∀ y ∈ (run H (Round168.Fixed.campaign tape f D)).1.map Prod.fst,
      H x = H y → x = y
```


**AspisRR.Round176.campaign_tree_inputs_nodup** — `lean/refine/AspisRR176CampaignFresh.lean:48`

```lean
theorem campaign_tree_inputs_nodup (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q (run H (Round168.Fixed.campaign tape f D)))
    (a : Fin 2) :
    ((Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base a.val))
      (Round156.base a.val) H 18 0).map Prod.fst).Nodup
```


**AspisRR.Round176.projected_guesses** — `lean/refine/AspisRR176TouchKernel.lean:20`

```lean
theorem projected_guesses (M G : Nat) (pick : Fin G → Fin M)
    (queries : Fin G → List Bytes) (Q : Nat) (cap : ∀ i, (queries i).length ≤ Q) :
    mean (fun values : Fin M → State =>
      if ∃ i q, q ∈ queries i ∧ bytes (values (pick i)) = Round123.seedSuffix q
        then (1:ℚ) else 0) ≤ (Q:ℚ)*G/(2:ℚ)^256
```


**AspisRR.Round176.fixed_touch_bound** — `lean/refine/AspisRR176TouchKernel.lean:62`

```lean
theorem fixed_touch_bound (M G : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (log : List (Bytes × State)) :
    mean (fun values : Fin M → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ coordinateHit pick decode values input
        then (1:ℚ) else 0) ≤ (log.length:ℚ)*G/(2:ℚ)^256
```


**AspisRR.Round176.reference_touch_bound** — `lean/refine/AspisRR176TouchKernel.lean:82`

```lean
theorem reference_touch_bound {O : Type} (M G Q : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (p : Program Bytes State O)
    (base : Table Bytes State)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ coordinateHit pick decode values input
        then (1:ℚ) else 0)) ≤ (Q:ℚ)*G/(2:ℚ)^256
```


**AspisRR.Round176.guarded_touch_transport** — `lean/refine/AspisRR176TouchKernel.lean:100`

```lean
theorem guarded_touch_transport {O : Type} (M G Q : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (p : Program Bytes State O)
    (base : Table Bytes State) (entries : (Fin M → State) → List (Bytes × State))
    (shape : ∀ values entry, entry ∈ entries values → coordinateHit pick decode values entry.1)
    (good : (Fin M → State) → View Bytes State O → Prop)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State =>
      lazyMean p (Round167.cacheWrites (entries values) base) (fun r =>
        if good values r ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
          coordinateHit pick decode values input then (1:ℚ) else 0)) ≤
      (Q:ℚ)*G/(2:ℚ)^256
```


**AspisRR.Round176.guarded_touch_coverage** — `lean/refine/AspisRR176TouchKernel.lean:131`

```lean
theorem guarded_touch_coverage {O : Type} {M G : Nat} (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (p : Program Bytes State O)
    (base : Table Bytes State) (entries : (Fin M → State) → List (Bytes × State))
    (shape : ∀ values entry, entry ∈ entries values → coordinateHit pick decode values entry.1)
    (values : Fin M → State) :
    Round132.StoppedCoverage (fun a b e => a = b ∧ e = Equiv.refl State)
      (Round167.stopBefore (coordinateHit pick decode values) p)
      (Round167.stopBefore (coordinateHit pick decode values) p)
      (Round167.cacheWrites (entries values) base) base
```


**AspisRR.Round176.HashTree.subtree_nodes_subset** — `lean/refine/AspisRR176TreeFresh.lean:15`

```lean
theorem subtree_nodes_subset (tree sub : HashTree) (mem : sub ∈ tree.nodes) :
    ∀ node ∈ sub.nodes, node ∈ tree.nodes
```


**AspisRR.Round176.HashTree.subtree_inputs_subset** — `lean/refine/AspisRR176TreeFresh.lean:26`

```lean
theorem subtree_inputs_subset (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree sub : HashTree) (mem : sub ∈ tree.nodes) :
    ∀ input ∈ sub.inputs leafAddress H, input ∈ tree.inputs leafAddress H
```


**AspisRR.Round176.HashTree.inputs_nodup** — `lean/refine/AspisRR176TreeFresh.lean:35`

```lean
theorem inputs_nodup (leafAddress : Nat → Bytes) (H : Bytes → State) (tree : HashTree)
    (width : ∀ i, (leafAddress i).length = 514)
    (leafNodup : tree.leaves.Nodup)
    (leafInjective : ∀ i ∈ tree.leaves, ∀ j ∈ tree.leaves,
      leafAddress i = leafAddress j → i = j)
    (clean : ∀ x ∈ tree.inputs leafAddress H, ∀ y ∈ tree.inputs leafAddress H,
      H x = H y → x = y) : (tree.inputs leafAddress H).Nodup
```


**AspisRR.Round176.HashTree.perfect_leaf_bounds** — `lean/refine/AspisRR176TreeFresh.lean:64`

```lean
theorem perfect_leaf_bounds (n i j : Nat) (mem : j ∈ (perfect n i).leaves) :
    i*2^n ≤ j ∧ j < (i+1)*2^n
```


**AspisRR.Round176.HashTree.perfect_leaves_nodup** — `lean/refine/AspisRR176TreeFresh.lean:77`

```lean
theorem perfect_leaves_nodup (n i : Nat) : (perfect n i).leaves.Nodup
```


**AspisRR.Round176.HashTree.perfect_value** — `lean/refine/AspisRR176TreeFresh.lean:91`

```lean
theorem perfect_value (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (n i : Nat) :
    (perfect n i).value (Round163Core.indexedAddress σ b) H =
      Round163Core.indexedValue σ b H n i
```


**AspisRR.Round176.HashTree.perfect_inputs** — `lean/refine/AspisRR176TreeFresh.lean:98`

```lean
theorem perfect_inputs (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (n i : Nat) :
    (perfect n i).inputs (Round163Core.indexedAddress σ b) H =
      (Round163Core.indexedLog σ b H n i).map Prod.fst
```


**AspisRR.Round176.HashTree.indexed_inputs_nodup** — `lean/refine/AspisRR176TreeFresh.lean:111`

```lean
theorem indexed_inputs_nodup (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat)
    (salts : ∀ j ∈ (perfect n i).leaves, ∀ k ∈ (perfect n i).leaves,
      σ b j = σ b k → j = k)
    (clean : ∀ x ∈ (Round163Core.indexedLog σ b H n i).map Prod.fst,
      ∀ y ∈ (Round163Core.indexedLog σ b H n i).map Prod.fst, H x = H y → x = y) :
    ((Round163Core.indexedLog σ b H n i).map Prod.fst).Nodup
```


**AspisRR.Round176.renewal_bind** — `lean/refine/AspisRR176TreeLaw.lean:14`

```lean
theorem renewal_bind {I A X Y : Type} [Fintype A] [Nonempty A]
    (p : Program I A X) (next : X → Program I A Y) (score : View I A Y → ℚ) :
    Round171.renewalMean (bind p next) score =
      Round171.renewalMean p (fun r => Round171.renewalMean (next r.2)
        (fun s => score (r.1 ++ s.1,s.2)))
```


**AspisRR.Round176.HashTree.program_eval** — `lean/refine/AspisRR176TreeLaw.lean:59`

```lean
theorem program_eval (leafAddress : Nat → Bytes) (H : Bytes → State) (tree : HashTree) :
    eval H (program leafAddress tree) =
      ((tree.inputs leafAddress H).map (fun input => (input,H input)),tree.value leafAddress H)
```


**AspisRR.Round176.HashTree.renewal_tree_law** — `lean/refine/AspisRR176TreeLaw.lean:70`

```lean
theorem renewal_tree_law (leafAddress : Nat → Bytes) (tree : HashTree)
    (score : View Bytes State State → ℚ) :
    Round171.renewalMean (program leafAddress tree) score =
      mean (fun samples : Samples tree => score (sampleLog leafAddress tree samples,sampleRoot tree samples))
```


**AspisRR.Round176.HashTree.fresh_tree_law** — `lean/refine/AspisRR176TreeLaw.lean:97`

```lean
theorem fresh_tree_law (leafAddress : Nat → Bytes) (tree : HashTree)
    (base : Table Bytes State) (score : View Bytes State State → ℚ) :
    lazyMean (program leafAddress tree) base
      (fun r => if Round171.FreshLog base r.1 then score r else 0) =
      mean (fun samples : Samples tree =>
        let r := (sampleLog leafAddress tree samples,sampleRoot tree samples)
        if Round171.FreshLog base r.1 then score r else 0)
```


**AspisRR.Round176.HashTree.fresh_tree_domination** — `lean/refine/AspisRR176TreeLaw.lean:108`

```lean
theorem fresh_tree_domination (leafAddress : Nat → Bytes) (tree : HashTree)
    (base : Table Bytes State) (score : View Bytes State State → ℚ)
    (nonneg : ∀ r, 0 ≤ score r) :
    lazyMean (program leafAddress tree) base
      (fun r => if Round171.FreshLog base r.1 then score r else 0) ≤
      mean (fun samples : Samples tree => score (sampleLog leafAddress tree samples,sampleRoot tree samples))
```


**AspisRR.Round176.HashTree.perfect_program** — `lean/refine/AspisRR176TreeLaw.lean:118`

```lean
theorem perfect_program (σ : PVSim.Round23.Leaf → Nat → State) (b : PVSim.Round23.Leaf)
    (n i : Nat) : program (Round163Core.indexedAddress σ b) (perfect n i) =
      Round163Core.indexedProgram σ b n i
```


**AspisRR.Round176.HashTree.value_address** — `lean/refine/AspisRR176TreeShape.lean:43`

```lean
theorem value_address (leafAddress : Nat → Bytes) (H : Bytes → State) (tree : HashTree) :
    tree.value leafAddress H = H (tree.address leafAddress H) := by cases tree <;> rfl

theorem self_node (tree : HashTree) : tree ∈ tree.nodes
```


**AspisRR.Round176.HashTree.self_node** — `lean/refine/AspisRR176TreeShape.lean:46`

```lean
theorem self_node (tree : HashTree) : tree ∈ tree.nodes
```


**AspisRR.Round176.HashTree.cells_positive** — `lean/refine/AspisRR176TreeShape.lean:51`

```lean
theorem cells_positive (tree : HashTree) : 0 < tree.cells
```


**AspisRR.Round176.HashTree.subtree_cells** — `lean/refine/AspisRR176TreeShape.lean:54`

```lean
theorem subtree_cells (tree sub : HashTree) (mem : sub ∈ tree.nodes) : sub.cells ≤ tree.cells
```


**AspisRR.Round176.HashTree.subtree_leaves_subset** — `lean/refine/AspisRR176TreeShape.lean:64`

```lean
theorem subtree_leaves_subset (tree sub : HashTree) (mem : sub ∈ tree.nodes) :
    ∀ i ∈ sub.leaves, i ∈ tree.leaves
```


**AspisRR.Round176.HashTree.leaves_nonempty** — `lean/refine/AspisRR176TreeShape.lean:75`

```lean
theorem leaves_nonempty (tree : HashTree) : ∃ i, i ∈ tree.leaves
```


**AspisRR.Round176.HashTree.nodes_nodup** — `lean/refine/AspisRR176TreeShape.lean:82`

```lean
theorem nodes_nodup (tree : HashTree) (distinct : tree.leaves.Nodup) : tree.nodes.Nodup
```


**AspisRR.Round176.HashTree.parent_values_injective** — `lean/refine/AspisRR176TreeShape.lean:110`

```lean
theorem parent_values_injective (a b c d : State)
    (eq : Fixed.nodeAddress a b = Fixed.nodeAddress c d) : a = c ∧ b = d
```


**AspisRR.Round176.HashTree.values_injective** — `lean/refine/AspisRR176TreeShape.lean:122`

```lean
theorem values_injective (leafAddress : Nat → Bytes) (H : Bytes → State)
    (a b : HashTree)
    (width : ∀ i, (leafAddress i).length = 514)
    (distinct : ∀ i ∈ a.leaves ++ b.leaves, ∀ j ∈ a.leaves ++ b.leaves,
      leafAddress i = leafAddress j → i = j)
    (clean : ∀ x ∈ a.inputs leafAddress H ++ b.inputs leafAddress H,
      ∀ y ∈ a.inputs leafAddress H ++ b.inputs leafAddress H,
      H x = H y → x = y)
    (same : a.value leafAddress H = b.value leafAddress H) : a = b
```
