# Round 177 theorem statements

All declarations below are authored model results. The source namespaces and open declarations apply. In `AspisRR177Logical.lean`, the ambient parameters are `{I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]`; unused parameters are omitted by Lean. No emitted-code refinement is asserted.

## AspisRR.Round177.Tree.coordinates_inverse

Source: [AspisRR177Coordinates.lean:46](../lean/refine/AspisRR177Coordinates.lean#L46).

```lean
theorem coordinates_inverse (tree : Round176.HashTree) (s : Samples tree) :
    ofCoordinates tree (coordinates tree s) = s
```

## AspisRR.Round177.Tree.ofCoordinates_inverse

Source: [AspisRR177Coordinates.lean:55](../lean/refine/AspisRR177Coordinates.lean#L55).

```lean
theorem ofCoordinates_inverse (tree : Round176.HashTree) (v : Cell tree → State) :
    coordinates tree (ofCoordinates tree v) = v
```

## AspisRR.Round177.Tree.root_coordinate

Source: [AspisRR177Coordinates.lean:72](../lean/refine/AspisRR177Coordinates.lean#L72).

```lean
theorem root_coordinate (tree : Round176.HashTree) (s : Samples tree) :
    coordinates tree s (rootCell tree) = sampleRoot tree s
```

## AspisRR.Round177.Tree.cell_card

Source: [AspisRR177Coordinates.lean:76](../lean/refine/AspisRR177Coordinates.lean#L76).

```lean
theorem cell_card (tree : Round176.HashTree) : Fintype.card (Cell tree) = tree.cells
```

## AspisRR.Round177.Tree.evaluated_root

Source: [AspisRR177Coordinates.lean:88](../lean/refine/AspisRR177Coordinates.lean#L88).

```lean
theorem evaluated_root (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) : sampleRoot tree (evaluated leafAddress H tree) =
      tree.value leafAddress H
```

## AspisRR.Round177.Tree.evaluated_log

Source: [AspisRR177Coordinates.lean:92](../lean/refine/AspisRR177Coordinates.lean#L92).

```lean
theorem evaluated_log (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) : sampleLog leafAddress tree (evaluated leafAddress H tree) =
      (eval H (program leafAddress tree)).1
```

## AspisRR.Round177.Tree.fresh_coordinate_law

Source: [AspisRR177Coordinates.lean:106](../lean/refine/AspisRR177Coordinates.lean#L106).

```lean
theorem fresh_coordinate_law (leafAddress : Nat → Bytes) (tree : Round176.HashTree)
    (base : Table Bytes State) (score : View Bytes State State → ℚ) :
    lazyMean (program leafAddress tree) base
      (fun r => if Round171.FreshLog base r.1 then score r else 0) =
      mean (fun values : Cell tree → State =>
        let s := ofCoordinates tree values
        let r := (sampleLog leafAddress tree s,sampleRoot tree s)
        if Round171.FreshLog base r.1 then score r else 0)
```

## AspisRR.Round177.projected_fixed_windows

Source: [AspisRR177Kernel.lean:17](../lean/refine/AspisRR177Kernel.lean#L17).

```lean
theorem projected_fixed_windows (M B : Nat) (pick : Fin B → Fin M)
    (log : List (Bytes × State)) :
    mean (fun values : Fin M → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ projectedWindow pick values input
        then (1:ℚ) else 0) ≤
      (Round133.W (Round167.inputReads log):ℚ)*B/(2:ℚ)^256
```

## AspisRR.Round177.projected_reference_windows

Source: [AspisRR177Kernel.lean:51](../lean/refine/AspisRR177Kernel.lean#L51).

```lean
theorem projected_reference_windows {O : Type} (M B W : Nat) (pick : Fin B → Fin M)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ projectedWindow pick values input
        then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(2:ℚ)^256
```

## AspisRR.Round177.reference_three_term

Source: [AspisRR177Kernel.lean:76](../lean/refine/AspisRR177Kernel.lean#L76).

```lean
theorem reference_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧
        danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

## AspisRR.Round177.guarded_three_term

Source: [AspisRR177Kernel.lean:121](../lean/refine/AspisRR177Kernel.lean#L121).

```lean
theorem guarded_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (entries : (Fin M → State) → List (Bytes × State))
    (shape : ∀ values entry, entry ∈ entries values →
      danger labels seeds guards seedDecode guardDecode values entry.1)
    (good : (Fin M → State) → View Bytes State O → Prop)
    (windows : ∀ H, Round133.W (Round167.inputReads (eval (complete base H) p).1) ≤ W)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State =>
      lazyMean p (Round167.cacheWrites (entries values) base) (fun r =>
        if good values r ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
          danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

## AspisRR.Round177.complete_new_cell

Source: [AspisRR177Logical.lean:15](../lean/refine/AspisRR177Logical.lean#L15).

```lean
theorem complete_new_cell (base : Table I A) (H : I → A) (input : I)
    (fresh : base input = none) :
    complete (put base input (H input)) H = complete base H
```

## AspisRR.Round177.logical_reads_eval

Source: [AspisRR177Logical.lean:25](../lean/refine/AspisRR177Logical.lean#L25).

```lean
theorem logical_reads_eval (p : Program I A O) (base : Table I A) (H : I → A) :
    eval H (Round172.logicalReads base p) =
      (Round172.logicalWrites base (eval (complete base H) p).1,
        eval (complete base H) p)
```

## AspisRR.Round177.logical_write_member

Source: [AspisRR177Logical.lean:52](../lean/refine/AspisRR177Logical.lean#L52).

```lean
theorem logical_write_member (base : Table I A) (H : I → A) (tr : List (I × A))
    (consistent : ∀ e ∈ tr, e.2 = H e.1) (input : I)
    (fresh : base input = none) (mem : (input,H input) ∈ tr) :
    (input,H input) ∈ Round172.logicalWrites base tr
```

## AspisRR.Round177.logical_cell_coordinate

Source: [AspisRR177Logical.lean:78](../lean/refine/AspisRR177Logical.lean#L78).

```lean
theorem logical_cell_coordinate (p : Program I A O) (base : Table I A) (H : I → A)
    (input : I) (fresh : base input = none)
    (issued : (input,complete base H input) ∈ (eval (complete base H) p).1) :
    ∃ j : Nat, (eval H (Round172.logicalReads base p)).1[j]? =
      some (input,complete base H input)
```

## AspisRR.Round177.logical_coordinate_law

Source: [AspisRR177Logical.lean:89](../lean/refine/AspisRR177Logical.lean#L89).

```lean
theorem logical_coordinate_law
    (p : Program I A O) (base : Table I A)
    (score : List (I × A) → View I A O → ℚ) :
    lazyMean p base (fun r => score (Round172.logicalWrites base r.1) r) =
      Round171.renewalMean (Round172.logicalReads base p) (fun r => score r.1 r.2)
```

## AspisRR.Round177.Tree.subtree_mem

Source: [AspisRR177Campaign.lean:24](../lean/refine/AspisRR177Campaign.lean#L24).

```lean
theorem subtree_mem (tree : Round176.HashTree) (i : Cell tree) : subtree tree i ∈ tree.nodes
```

## AspisRR.Round177.Tree.evaluated_coordinate

Source: [AspisRR177Campaign.lean:34](../lean/refine/AspisRR177Campaign.lean#L34).

```lean
theorem evaluated_coordinate (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) (i : Cell tree) :
    coordinates tree (evaluated leafAddress H tree) i = (subtree tree i).value leafAddress H
```

## AspisRR.Round177.Tree.cell_issued

Source: [AspisRR177Campaign.lean:45](../lean/refine/AspisRR177Campaign.lean#L45).

```lean
theorem cell_issued (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) (i : Cell tree) :
    ((subtree tree i).address leafAddress H,coordinates tree (evaluated leafAddress H tree) i) ∈
      (eval H (program leafAddress tree)).1
```

## AspisRR.Round177.Tree.indexed_cell_issued

Source: [AspisRR177Campaign.lean:52](../lean/refine/AspisRR177Campaign.lean#L52).

```lean
theorem indexed_cell_issued (σ : PVSim.Round23.Leaf → Nat → State)
    (b : PVSim.Round23.Leaf) (H : Bytes → State) (n k : Nat) (i : Cell (perfect n k)) :
    ((subtree (perfect n k) i).address (Round163Core.indexedAddress σ b) H,
      coordinates (perfect n k) (evaluated (Round163Core.indexedAddress σ b) H (perfect n k)) i) ∈
        Round163Core.indexedLog σ b H n k
```

## AspisRR.Round177.Tree.address_width

Source: [AspisRR177Campaign.lean:61](../lean/refine/AspisRR177Campaign.lean#L61).

```lean
theorem address_width (leafAddress : Nat → Bytes) (width : ∀ i, (leafAddress i).length = 514)
    (H : Bytes → State) (tree : Round176.HashTree) :
    (tree.address leafAddress H).length = 514 ∨ (tree.address leafAddress H).length = 65
```

## AspisRR.Round177.install_source

Source: [AspisRR177Campaign.lean:72](../lean/refine/AspisRR177Campaign.lean#L72).

```lean
theorem install_source {I A : Type} [DecidableEq I] {n : Nat}
    (address : Fin n → I) (values : Fin n → A) (base : Table I A) (input : I) (answer : A)
    (hit : Round102.install address values base input = some answer) :
    base input = some answer ∨ ∃ j, input = address j ∧ answer = values j
```

## AspisRR.Round177.campaign_cell_issued

Source: [AspisRR177Campaign.lean:101](../lean/refine/AspisRR177Campaign.lean#L101).

```lean
theorem campaign_cell_issued (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (a : Fin 2) (i : Tree.Cell fullTree) :
    (cellAddress tape H a i,Tree.coordinates fullTree (callSamples tape H a) i) ∈
      (run H (Round168.Fixed.campaign tape f D)).1
```

## AspisRR.Round177.cell_address_width

Source: [AspisRR177Campaign.lean:109](../lean/refine/AspisRR177Campaign.lean#L109).

```lean
theorem cell_address_width (tape : Nat → State) (H : Bytes → State)
    (a : Fin 2) (i : Tree.Cell fullTree) :
    (cellAddress tape H a i).length = 514 ∨ (cellAddress tape H a i).length = 65
```

## AspisRR.Round177.issued_cell_sample

Source: [AspisRR177Campaign.lean:118](../lean/refine/AspisRR177Campaign.lean#L118).

```lean
theorem issued_cell_sample {O : Type} (coins : Fin Round168.coinCount)
    (p : Program Bytes State O) (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (H : Bytes → State) (a : Fin 2) (i : Tree.Cell fullTree)
    (issued : let K := complete (Round174.stagedTable coins salt labels) H
      let tape := Round168.expand (Round168.decodeCoins coins)
      (cellAddress tape K a i,Tree.coordinates fullTree (callSamples tape K a) i) ∈ (eval K p).1) :
    let base := Round174.stagedTable coins salt labels
    let K := complete base H
    let tape := Round168.expand (Round168.decodeCoins coins)
    let input := cellAddress tape K a i
    let value := Tree.coordinates fullTree (callSamples tape K a) i
    (∃ j, input = Round174.hiddenAddress salt j ∧ value = labels j) ∨
      ∃ k : Nat, (eval H (Round172.logicalReads base p)).1[k]? = some (input,value)
```

## AspisRR.Round177.campaign_cell_sample

Source: [AspisRR177Campaign.lean:164](../lean/refine/AspisRR177Campaign.lean#L164).

```lean
theorem campaign_cell_sample (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (H : Bytes → State) (a : Fin 2) (i : Tree.Cell fullTree) :
    let base := Round174.stagedTable coins salt labels
    let K := complete base H
    let tape := Round168.expand (Round168.decodeCoins coins)
    let input := cellAddress tape K a i
    let value := Tree.coordinates fullTree (callSamples tape K a) i
    (∃ j, input = Round174.hiddenAddress salt j ∧ value = labels j) ∨
      ∃ k : Nat, (eval H (Round172.logicalReads base
        (Round104.materialize (Round168.campaign coins f D)))).1[k]? = some (input,value)
```

## AspisRR.Round177.two_call_tree_included

Source: [AspisRR177Campaign.lean:183](../lean/refine/AspisRR177Campaign.lean#L183).

```lean
theorem two_call_tree_included {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State)
    (a : Fin 2) (entry : Bytes × State)
    (mem : entry ∈ Round163Core.indexedLog
      (Round168.Fixed.saltAt tape H (Round156.base a.val)) (Round156.base a.val) H 18 0) :
    entry ∈ (eval H (Round174.twoCallProgram tape post)).1
```

## AspisRR.Round177.two_call_cell_sample

Source: [AspisRR177Campaign.lean:202](../lean/refine/AspisRR177Campaign.lean#L202).

```lean
theorem two_call_cell_sample {O : Type} (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State O)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (H : Bytes → State) (a : Fin 2) (i : Tree.Cell fullTree) :
    let base := Round174.stagedTable coins salt labels
    let K := complete base H
    let tape := Round168.expand (Round168.decodeCoins coins)
    let input := cellAddress tape K a i
    let value := Tree.coordinates fullTree (callSamples tape K a) i
    (∃ j, input = Round174.hiddenAddress salt j ∧ value = labels j) ∨
      ∃ k : Nat, (eval H (Round172.logicalReads base (Round174.twoCallProgram tape post))).1[k]? =
        some (input,value)
```

## AspisRR.Round177.charged_terminal_coordinate_law

Source: [AspisRR177Campaign.lean:222](../lean/refine/AspisRR177Campaign.lean#L222).

```lean
theorem charged_terminal_coordinate_law (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.mass (Round168.campaign coins f D)
        (Round170.chargedTerminal D iv Round168.Fixed.Q) =
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          Round171.renewalMean (Round172.logicalReads (Round174.stagedTable coins salt labels)
            (Round104.materialize (Round168.campaign coins f D)))
            (fun r => if Round170.chargedTerminal D iv Round168.Fixed.Q r.2.2 then (1:ℚ) else 0))
        else 0)
```

## AspisRR.Round177.Tree.child_cells_projection

Source: [AspisRR177Guards.lean:25](../lean/refine/AspisRR177Guards.lean#L25).

```lean
theorem child_cells_projection (tree : Round176.HashTree) (s : Samples tree) :
    childValues tree s = (childCells tree).map (coordinates tree s)
```

## AspisRR.Round177.Tree.child_cells_no_root

Source: [AspisRR177Guards.lean:33](../lean/refine/AspisRR177Guards.lean#L33).

```lean
theorem child_cells_no_root (tree : Round176.HashTree) : rootCell tree ∉ childCells tree
```

## AspisRR.Round177.Tree.child_cells_count

Source: [AspisRR177Guards.lean:41](../lean/refine/AspisRR177Guards.lean#L41).

```lean
theorem child_cells_count (tree : Round176.HashTree) :
    (childCells tree).length + tree.leaves.length = tree.cells
```

## AspisRR.Round177.Tree.indexed_child_coordinates

Source: [AspisRR177Guards.lean:52](../lean/refine/AspisRR177Guards.lean#L52).

```lean
theorem indexed_child_coordinates (σ : PVSim.Round23.Leaf → Nat → State)
    (b : PVSim.Round23.Leaf) (H : Bytes → State) (n i : Nat) :
    Round174.childGuards σ b H n i =
      (childCells (perfect n i)).map (coordinates (perfect n i)
        (evaluated (Round163Core.indexedAddress σ b) H (perfect n i)))
```

## AspisRR.Round177.Tree.fresh_guard_coordinate_law

Source: [AspisRR177Guards.lean:65](../lean/refine/AspisRR177Guards.lean#L65).

```lean
theorem fresh_guard_coordinate_law (σ : PVSim.Round23.Leaf → Nat → State)
    (b : PVSim.Round23.Leaf) (n i : Nat) (base : Table Bytes State)
    (score : View Bytes State State → ℚ) :
    lazyMean (Round163Core.indexedProgram σ b n i) base
      (fun r => if Round171.FreshLog base r.1 then score r else 0) =
      mean (fun values : Cell (perfect n i) → State =>
        let s := ofCoordinates (perfect n i) values
        let r := (sampleLog (Round163Core.indexedAddress σ b) (perfect n i) s,
          values (rootCell (perfect n i)))
        if Round171.FreshLog base r.1 then score r else 0)
```

## AspisRR.Round177.staged_tree_not_fresh

Source: [AspisRR177Mismatch.lean:19](../lean/refine/AspisRR177Mismatch.lean#L19).

```lean
theorem staged_tree_not_fresh (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    let base := Round174.stagedTable coins salt labels
    let K := complete base H
    let tape := Round168.expand (Round168.decodeCoins coins)
    ¬ Round171.FreshLog base (Round163Core.indexedLog
      (Round168.Fixed.saltAt tape K (Round156.base 0)) (Round156.base 0) K 18 0)
```

## AspisRR.Round177.staged_logical_reads_fresh

Source: [AspisRR177Mismatch.lean:54](../lean/refine/AspisRR177Mismatch.lean#L54).

```lean
theorem staged_logical_reads_fresh (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (H : Bytes → State) :
    Round171.FreshLog (Round174.stagedTable coins salt labels)
      (eval H (Round172.logicalReads (Round174.stagedTable coins salt labels)
        (Round104.materialize (Round168.campaign coins f D)))).1
```

## AspisRR.Round177.repeated_query_budget_mismatch

Source: [AspisRR177Mismatch.lean:66](../lean/refine/AspisRR177Mismatch.lean#L66).

```lean
theorem repeated_query_budget_mismatch (H : Bytes → State) :
    let p : Program Bytes State Unit := .ask [] fun _ => .ask [] fun _ => .done ()
    firstReads emptyTable (eval H p).1 = 1 ∧ (eval H p).1.length = 2
```

