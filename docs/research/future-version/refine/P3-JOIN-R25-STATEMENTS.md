# Round 25 statements and hypothesis audit

All declarations are model algebra/trace/codec constructions. None is an emitted-source refinement, a composed security theorem, `ModelAccepts`, or a pinned proof/SHA witness. No external behavior contract, PlatformWord64, acceptance, Checks, semantic endpoint, runtime, collision-free or oracle-consistency premise is added. The source statements below include inherited section parameters where used; all introduced structures contain data only.

## AspisHonestAppendTrace

Hypotheses and data: Fixed M31, HonestSpend.Data, arbitrary seed trace and finite level indices.

Scope limit for each result: Proves the output pair, append recurrence, actual next root/carry and twenty carry copies. It does not assert the other families or whole copy registry.

Section context:

```lean
open R0P AspisR1
abbrev K := HonestSpend.M31
```

### `AspisRefine.HonestAppendTrace.bit_zero`

`lean/refine/AspisHonestAppendTrace.lean:28`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem bit_zero (d : HonestSpend.Data) (i : Fin 20) :
    digestBitZero (HonestSpend.seed d) i
```

### `AspisRefine.HonestAppendTrace.current_step`

`lean/refine/AspisHonestAppendTrace.lean:32`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem current_step (d : HonestSpend.Data) (i : Fin 20) :
    current d (i.val+1) = nodeCompress (current d i.val) (AppendNode.frozenEmpty i.castSucc)
```

### `AspisRefine.HonestAppendTrace.pair_output`

`lean/refine/AspisHonestAppendTrace.lean:39`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem pair_output (d : HonestSpend.Data) (A : Trace K) :
    digestOf (poseidonState (trace d A) 33 11) = HonestSpend.outputPair d
```

### `AspisRefine.HonestAppendTrace.level_output`

`lean/refine/AspisHonestAppendTrace.lean:47`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem level_output (d : HonestSpend.Data) (A : Trace K) (i : Fin 20) :
    digestOf (poseidonState (trace d A) ⟨34+i.val, by omega⟩ 11) = current d (i.val+1)
```

### `AspisRefine.HonestAppendTrace.prefix_output`

`lean/refine/AspisHonestAppendTrace.lean:63`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem prefix_output (d : HonestSpend.Data) (A : Trace K) (i : Fin 21) :
    digestOf (poseidonState (trace d A) ⟨33+i.val, by omega⟩ 11) = current d i.val
```

### `AspisRefine.HonestAppendTrace.next_root`

`lean/refine/AspisHonestAppendTrace.lean:75`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem next_root (d : HonestSpend.Data) (A : Trace K) (i : Fin 8) :
    trace d A (i.castAdd 21) 859 = (HonestSpend.statement d).nextRoot i
```

### `AspisRefine.HonestAppendTrace.carry`

`lean/refine/AspisHonestAppendTrace.lean:80`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem carry (d : HonestSpend.Data) (A : Trace K) (i : Fin 8) :
    trace d A (i.castAdd 21) 539 = (HonestSpend.statement d).nextFrontier 0 i
```

### `AspisRefine.HonestAppendTrace.output_copy`

`lean/refine/AspisHonestAppendTrace.lean:91`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem output_copy (d : HonestSpend.Data) (A : Trace K) (i : Fin 20) :
    digestOf (poseidonState (trace d A) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.left (trace d A) ⟨34+i.val, by omega⟩
```

## AspisHonestBlockPlacement

Hypotheses and data: Generic Field K. Source has exactly two data fields, seed : Trace K and block : Fin 57. The late-read bound is an index/support condition.

Scope limit for each result: Relocates/fills symbolic blocks and proves scalar transitions; schedule or copy constraints do not follow from relocation alone.

Section context:

```lean
open R0P
variable {K : Type} [Field K]
```

### `AspisRefine.HonestBlockPlacement.seed_read`

`lean/refine/AspisHonestBlockPlacement.lean:25`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem seed_read (sources : Fin 57 → Source K) (base : Trace K)
    (b : Fin 57) (r : Fin 16) (c : Fin 16) :
    seed sources base (c.castAdd 13) (poseidonBlockRow b r) =
      (sources b).seed (c.castAdd 13) (poseidonBlockRow (sources b).block r)
```

### `AspisRefine.HonestBlockPlacement.state_read`

`lean/refine/AspisHonestBlockPlacement.lean:34`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem state_read (sources : Fin 57 → Source K) (base : Trace K)
    (b : Fin 57) (r : Fin 16) :
    poseidonState (trace sources base) b r =
      poseidonState (HonestPoseidonTrace.fill (sources b).seed) (sources b).block r
```

### `AspisRefine.HonestBlockPlacement.poseidon_holds`

`lean/refine/AspisHonestBlockPlacement.lean:67`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem poseidon_holds (pub : Public K) (sources : Fin 57 → Source K) (base : Trace K) :
    Holds poseidonScalarFamily pub (trace sources base)
```

### `AspisRefine.HonestBlockPlacement.preserves_late`

`lean/refine/AspisHonestBlockPlacement.lean:76`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem preserves_late (sources : Fin 57 → Source K) (base : Trace K)
    (c : Fin 29) (b : Fin 1024) (h : 57 ≤ b.val/16) : trace sources base c b = base c b
```

## AspisHonestDigestBindings

Hypotheses and data: Fixed M31, HonestSpend.Data, finite frontier/lane indices; initial_untweak additionally has arbitrary right-digest data. Characteristic 2147483647 is discharged by the existing exact-field instance, not a hypothesis.

Scope limit for each result: All enabled production digest-family calls hold on the placed trace, including the reduced frozen-empty frontier targets. No full copy registry, original-total or acceptance conclusion follows.

Section context:

```lean
open R0P AspisR1 HonestDigestPlacement
```

### `AspisRefine.HonestDigestBindings.index_zero`

`lean/refine/AspisHonestDigestBindings.lean:13`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem index_zero (d : HonestSpend.Data) : (HonestSpend.statement d).nextPairIndex = 0
```

### `AspisRefine.HonestDigestBindings.carry_zero`

`lean/refine/AspisHonestDigestBindings.lean:15`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem carry_zero : digestCarry 0 = 0
```

### `AspisRefine.HonestDigestBindings.bit_zero`

`lean/refine/AspisHonestDigestBindings.lean:19`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem bit_zero (d : HonestSpend.Data) (level : Fin 20) :
    digestBitZero (HonestSpend.statement d) level
```

### `AspisRefine.HonestDigestBindings.initial_untweak`

`lean/refine/AspisHonestDigestBindings.lean:24`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem initial_untweak (right : Digest K) (i : Fin 8) :
    HonestNodeTrace.initial right ⟨8+i.val, by omega⟩ +
      (if i.val = 7 then (1051521018 : K) else 0) = right i
```

### `AspisRefine.HonestDigestBindings.frontier_target`

`lean/refine/AspisHonestDigestBindings.lean:41`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem frontier_target (d : HonestSpend.Data) (level : Fin 20) (i : Fin 8) :
    trace d ⟨8+i.val, by omega⟩ (g2Row ⟨34+level.val, by omega⟩ 0) =
      emptyRootRightTarget level i
```

### `AspisRefine.HonestDigestBindings.digest_holds`

`lean/refine/AspisHonestDigestBindings.lean:67`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem digest_holds (d : HonestSpend.Data) :
    Holds digestFamily (HonestSpend.statement d) (trace d)
```

## AspisHonestDigestPlacement

Hypotheses and data: Fixed M31, HonestSpend.Data, finite block/row indices and explicit region bounds only. sources uses the already constructed chain seeds, membership seed and append seed.

Scope limit for each result: One trace has all scalar transitions and all named public hash-output bindings. No transfer of all six prior families or full copy/LogUp closure is claimed.

Section context:

```lean
open R0P AspisR1 HonestBlockPlacement
abbrev K := HonestSpend.M31
```

### `AspisRefine.HonestDigestPlacement.poseidon_holds`

`lean/refine/AspisHonestDigestPlacement.lean:47`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem poseidon_holds (d : HonestSpend.Data) :
    Holds poseidonScalarFamily (HonestSpend.statement d) (trace d)
```

### `AspisRefine.HonestDigestPlacement.late_read`

`lean/refine/AspisHonestDigestPlacement.lean:51`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem late_read (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024) (h : 57 ≤ b.val/16) :
    trace d c b = HonestLinkedTrace.trace d c b
```

### `AspisRefine.HonestDigestPlacement.owner_read`

`lean/refine/AspisHonestDigestPlacement.lean:55`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem owner_read (d : HonestSpend.Data) (r : Fin 16) :
    poseidonState (trace d) 0 r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0001 8) (fun _ => d.sk)) 0 r
```

### `AspisRefine.HonestDigestPlacement.input_read`

`lean/refine/AspisHonestDigestPlacement.lean:61`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem input_read (d : HonestSpend.Data) (b : Fin 3) (r : Fin 16) :
    poseidonState (trace d) ⟨1+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0003 18)
        (HonestHashChain.noteChunks (ownerKey d.sk) 2 d.asset d.salt)) (b.castLE (by omega)) r
```

### `AspisRefine.HonestDigestPlacement.nullifier_read`

`lean/refine/AspisHonestDigestPlacement.lean:72`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem nullifier_read (d : HonestSpend.Data) (b : Fin 2) (r : Fin 16) :
    poseidonState (trace d) ⟨25+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0002 16) (fun n => if n = 0 then d.sk else d.salt))
      (b.castLE (by omega)) r
```

### `AspisRefine.HonestDigestPlacement.change_read`

`lean/refine/AspisHonestDigestPlacement.lean:84`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem change_read (d : HonestSpend.Data) (b : Fin 3) (r : Fin 16) :
    poseidonState (trace d) ⟨30+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0003 18)
        (HonestHashChain.noteChunks d.changeOwner 1 d.asset d.changeSalt)) (b.castLE (by omega)) r
```

### `AspisRefine.HonestDigestPlacement.append_read`

`lean/refine/AspisHonestDigestPlacement.lean:97`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem append_read (d : HonestSpend.Data) (b : Fin 57) (hb : 33 ≤ b.val ∧ b.val < 54)
    (r : Fin 16) : poseidonState (trace d) b r =
      poseidonState (HonestAppendTrace.trace d (HonestLinkedTrace.trace d)) b r
```

### `AspisRefine.HonestDigestPlacement.membership_read`

`lean/refine/AspisHonestDigestPlacement.lean:107`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem membership_read (d : HonestSpend.Data) (b : Fin 57)
    (hb : (4 ≤ b.val ∧ b.val < 25) ∨ 54 ≤ b.val) (r : Fin 16) :
    poseidonState (trace d) b r = poseidonState (HonestLinkedTrace.trace d) b r
```

### `AspisRefine.HonestDigestPlacement.output_bindings`

`lean/refine/AspisHonestDigestPlacement.lean:119`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem output_bindings (d : HonestSpend.Data) :
    (∀ i : Fin 8, trace d (i.castAdd 21) 907 = (HonestSpend.statement d).anchor i) ∧
    (∀ i : Fin 8, trace d (i.castAdd 21) 427 = (HonestSpend.statement d).nullifier i) ∧
    (∀ i : Fin 8, trace d (i.castAdd 21) 523 = (HonestSpend.statement d).change i) ∧
    (∀ i : Fin 8, trace d (i.castAdd 21) 859 = (HonestSpend.statement d).nextRoot i) ∧
    (∀ i : Fin 8, trace d (i.castAdd 21) 539 = (HonestSpend.statement d).nextFrontier 0 i)
```

## AspisHonestLinkedTrace

Hypotheses and data: Fixed M31, HonestSpend.Data and explicit index/support domains only.

Scope limit for each result: Six families, anchor and selected canonical input pair hold on this membership trace. This is the pre-placement trace; its schedule/value/asset conclusions are not automatically transferred to DigestPlacement.trace.

Section context:

```lean
open R0P
abbrev K := HonestSpend.M31
```

### `AspisRefine.HonestLinkedTrace.late_read`

`lean/refine/AspisHonestLinkedTrace.lean:20`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem late_read (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    trace d c b = HonestValueTrace.putValues (HonestAssetTrace.seed d) c b
```

### `AspisRefine.HonestLinkedTrace.value_holds`

`lean/refine/AspisHonestLinkedTrace.lean:25`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem value_holds (d : HonestSpend.Data) : Holds valueFamily (HonestSpend.statement d) (trace d)
```

### `AspisRefine.HonestLinkedTrace.asset_cells`

`lean/refine/AspisHonestLinkedTrace.lean:44`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem asset_cells (d : HonestSpend.Data) : trace d 1 44 = d.asset ∧ trace d 1 508 = d.asset
```

### `AspisRefine.HonestLinkedTrace.asset_holds`

`lean/refine/AspisHonestLinkedTrace.lean:51`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem asset_holds (d : HonestSpend.Data) : Holds assetFamily (HonestSpend.statement d) (trace d)
```

### `AspisRefine.HonestLinkedTrace.five_families`

`lean/refine/AspisHonestLinkedTrace.lean:65`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem five_families (d : HonestSpend.Data) :
    Holds valueFamily (HonestSpend.statement d) (trace d) ∧
    Holds pathFamily (HonestSpend.statement d) (trace d) ∧
    Holds scheduleFamily (HonestSpend.statement d) (trace d) ∧
    Holds poseidonScalarFamily (HonestSpend.statement d) (trace d) ∧
    Holds assetFamily (HonestSpend.statement d) (trace d)
```

### `AspisRefine.HonestLinkedTrace.anchor_binding`

`lean/refine/AspisHonestLinkedTrace.lean:74`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem anchor_binding (d : HonestSpend.Data) (i : Fin 8) :
    trace d (i.castAdd 21) 907 = (HonestSpend.statement d).anchor i
```

### `AspisRefine.HonestLinkedTrace.empty_cell`

`lean/refine/AspisHonestLinkedTrace.lean:79`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem empty_cell (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024)
    (hb : b = 1017 ∨ b = 1018) : trace d c b = 0
```

### `AspisRefine.HonestLinkedTrace.occupancy_holds`

`lean/refine/AspisHonestLinkedTrace.lean:85`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem occupancy_holds (d : HonestSpend.Data) :
    Holds occupancyFamily (HonestSpend.statement d) (trace d)
```

### `AspisRefine.HonestLinkedTrace.input_first`

`lean/refine/AspisHonestLinkedTrace.lean:94`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem input_first (d : HonestSpend.Data) :
    AspisR1.AppendNode.left (trace d) 4 = HonestSpend.inputCommitment d
```

### `AspisRefine.HonestLinkedTrace.chosen_pair`

`lean/refine/AspisHonestLinkedTrace.lean:112`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem chosen_pair (d : HonestSpend.Data) :
    AspisR1.InputPair.leaf (trace d) =
      AspisPool.V7PairLeafOccupancy.singleOutputPair (HonestSpend.inputCommitment d)
```

### `AspisRefine.HonestLinkedTrace.six_families`

`lean/refine/AspisHonestLinkedTrace.lean:121`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem six_families (d : HonestSpend.Data) :
    Holds valueFamily (HonestSpend.statement d) (trace d) ∧
    Holds pathFamily (HonestSpend.statement d) (trace d) ∧
    Holds scheduleFamily (HonestSpend.statement d) (trace d) ∧
    Holds poseidonScalarFamily (HonestSpend.statement d) (trace d) ∧
    Holds assetFamily (HonestSpend.statement d) (trace d) ∧
    Holds occupancyFamily (HonestSpend.statement d) (trace d)
```

## AspisHonestMembershipTrace

Hypotheses and data: Generic Field K; public, trace, leaf and Boolean path are data; node/late support bounds are local index domains. The chosen result uses fixed M31 and HonestSpend.Data.

Scope limit for each result: Proves the membership recurrence, path family and anchor, not other public hashes or full copy balance.

Section context:

```lean
open R0P
variable {K : Type} [Field K]
```

### `AspisRefine.HonestMembershipTrace.level_nodeBlock`

`lean/refine/AspisHonestMembershipTrace.lean:21`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem level_nodeBlock (i : Fin 24) : level (nodeBlock i) = i
```

### `AspisRefine.HonestMembershipTrace.node_output`

`lean/refine/AspisHonestMembershipTrace.lean:50`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem node_output (pub : Public K) (A : Trace K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 24) :
    digestOf (poseidonState (trace pub A leaf path) (nodeBlock i) 11) =
      merkleRootAux leaf path (i.val+1)
```

### `AspisRefine.HonestMembershipTrace.anchor_output`

`lean/refine/AspisHonestMembershipTrace.lean:59`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem anchor_output (pub : Public K) (A : Trace K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 8) :
    trace pub A leaf path (i.castAdd 21) 907 = merkleRoot leaf path i
```

### `AspisRefine.HonestMembershipTrace.preserves_late`

`lean/refine/AspisHonestMembershipTrace.lean:65`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem preserves_late (pub : Public K) (A : Trace K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) (c : Fin 29) (b : Fin 1024)
    (hb : 57 ≤ b.val/16) :
    trace pub A leaf path c b = HonestPathTrace.fill A (current leaf path) path c b
```

### `AspisRefine.HonestMembershipTrace.path_holds`

`lean/refine/AspisHonestMembershipTrace.lean:73`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem path_holds (pub : Public K) (A : Trace K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds pathFamily pub (trace pub A leaf path)
```

### `AspisRefine.HonestMembershipTrace.chosen_anchor`

`lean/refine/AspisHonestMembershipTrace.lean:93`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem chosen_anchor (d : HonestSpend.Data) (A : Trace HonestSpend.M31) (i : Fin 8) :
    trace (HonestSpend.statement d) A (HonestSpend.inputCommitment d) HonestSpend.path
      (i.castAdd 21) 907 = (HonestSpend.statement d).anchor i
```

## AspisHonestPathReadback

Hypotheses and data: Generic Field K, arbitrary trace/current-digest/Boolean-path data and finite indices.

Scope limit for each result: Symbolic readback of the path constructor only; no hash computation, oracle, or full registry theorem.

Section context:

```lean
open R0P
variable {K : Type} [Field K]
```

### `AspisRefine.HonestPathReadback.level_base`

`lean/refine/AspisHonestPathReadback.lean:9`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem level_base (i : Fin 24) : HonestPathTrace.level (pathBaseRow i) = i
```

### `AspisRefine.HonestPathReadback.direction`

`lean/refine/AspisHonestPathReadback.lean:14`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem direction (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 24) :
    HonestPathTrace.fill A cur path 0 (pathBaseRow i) = if (path i).1 then 1 else 0
```

### `AspisRefine.HonestPathReadback.current`

`lean/refine/AspisHonestPathReadback.lean:24`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem current (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 24) (j : Fin 8) :
    HonestPathTrace.fill A cur path ⟨1+j.val, by omega⟩ (pathBaseRow i) = cur i j
```

### `AspisRefine.HonestPathReadback.sides`

`lean/refine/AspisHonestPathReadback.lean:38`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem sides (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 24) (j : Fin 16) :
    HonestPathTrace.fill A cur path (j.castAdd 13) (succRow (pathBaseRow i)) =
      if h : j.val < 8 then
        (if (path i).1 then (path i).2 ⟨j.val,h⟩ else cur i ⟨j.val,h⟩)
      else (if (path i).1 then cur i ⟨j.val-8, by omega⟩ else (path i).2 ⟨j.val-8, by omega⟩)
```

## AspisHonestPlacedCopies

Hypotheses and data: Fixed M31, HonestSpend.Data and finite level/lane indices; path_read and empty_cell have local support domains only.

Scope limit for each result: On DigestPlacement.trace proves chosen-pair occupancy, path left/right/output copies, chosen leaf copy and append carry copies. Does not prove all 136 production CopyLinkBalance entries, CHolds copyFamily, LogUp helper sums or all original families.

Section context:

```lean
open R0P AspisR1 HonestDigestPlacement
```

### `AspisRefine.HonestPlacedCopies.path_read`

`lean/refine/AspisHonestPlacedCopies.lean:17`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem path_read (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024)
    (hb : 57 ≤ b.val/16) : trace d c b = pathSeed d c b
```

### `AspisRefine.HonestPlacedCopies.current_read`

`lean/refine/AspisHonestPlacedCopies.lean:22`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem current_read (d : HonestSpend.Data) (i : Fin 24) (j : Fin 8) :
    trace d ⟨1+j.val, by omega⟩ (pathBaseRow i) =
      merkleRootAux (HonestSpend.inputCommitment d) HonestSpend.path i.val j
```

### `AspisRefine.HonestPlacedCopies.sides_read`

`lean/refine/AspisHonestPlacedCopies.lean:28`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem sides_read (d : HonestSpend.Data) (i : Fin 24) (j : Fin 16) :
    trace d (j.castAdd 13) (succRow (pathBaseRow i)) =
      if h : j.val < 8 then
        merkleRootAux (HonestSpend.inputCommitment d) HonestSpend.path i.val ⟨j.val,h⟩ else 0
```

### `AspisRefine.HonestPlacedCopies.empty_cell`

`lean/refine/AspisHonestPlacedCopies.lean:40`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem empty_cell (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024)
    (hb : b = 1017 ∨ b = 1018) : trace d c b = 0
```

### `AspisRefine.HonestPlacedCopies.occupancy_holds`

`lean/refine/AspisHonestPlacedCopies.lean:45`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem occupancy_holds (d : HonestSpend.Data) :
    Holds occupancyFamily (HonestSpend.statement d) (trace d)
```

### `AspisRefine.HonestPlacedCopies.input_first`

`lean/refine/AspisHonestPlacedCopies.lean:54`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem input_first (d : HonestSpend.Data) :
    AppendNode.left (trace d) 4 = HonestSpend.inputCommitment d
```

### `AspisRefine.HonestPlacedCopies.chosen_pair`

`lean/refine/AspisHonestPlacedCopies.lean:62`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem chosen_pair (d : HonestSpend.Data) :
    InputPair.leaf (trace d) =
      AspisPool.V7PairLeafOccupancy.singleOutputPair (HonestSpend.inputCommitment d)
```

### `AspisRefine.HonestPlacedCopies.path_left`

`lean/refine/AspisHonestPlacedCopies.lean:72`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem path_left (d : HonestSpend.Data) (i : Fin 24) (j : Fin 8) :
    trace d (j.castAdd 21) (succRow (pathBaseRow i)) =
      AppendNode.left (trace d) (nodeBlock i) j
```

### `AspisRefine.HonestPlacedCopies.path_right`

`lean/refine/AspisHonestPlacedCopies.lean:99`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem path_right (d : HonestSpend.Data) (i : Fin 24) (j : Fin 8) :
    trace d ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) =
      AppendNode.right (trace d) (nodeBlock i) j
```

### `AspisRefine.HonestPlacedCopies.path_output`

`lean/refine/AspisHonestPlacedCopies.lean:124`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem path_output (d : HonestSpend.Data) (i : Fin 23) (j : Fin 8) :
    trace d (j.castAdd 21) (poseidonBlockRow (nodeBlock i.castSucc) 11) =
      trace d ⟨1+j.val, by omega⟩ (pathBaseRow i.succ)
```

### `AspisRefine.HonestPlacedCopies.input_leaf_copy`

`lean/refine/AspisHonestPlacedCopies.lean:139`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem input_leaf_copy (d : HonestSpend.Data) (j : Fin 8) :
    trace d (j.castAdd 21) 59 = trace d ⟨1+j.val, by omega⟩ 913
```

### `AspisRefine.HonestPlacedCopies.append_copy`

`lean/refine/AspisHonestPlacedCopies.lean:146`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem append_copy (d : HonestSpend.Data) (i : Fin 20) :
    digestOf (poseidonState (trace d) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.left (trace d) ⟨34+i.val, by omega⟩
```

## AspisHonestPlacedHashCopies

Hypotheses and data: Fixed M31, HonestSpend.Data and finite indices selecting the two note carries.

Scope limit for each result: On DigestPlacement.trace proves all five intra-sponge carries and owner-to-note copy. Remaining salt/value/occupancy/positivity registry composition and LogUp helpers are not inferred.

Section context:

```lean
open R0P AspisR1 HonestDigestPlacement
```

### `AspisRefine.HonestPlacedHashCopies.input_copy`

`lean/refine/AspisHonestPlacedHashCopies.lean:10`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem input_copy (d : HonestSpend.Data) (i : Fin 2) :
    poseidonState (trace d) ⟨1+i.val, by omega⟩ 11 =
      poseidonState (trace d) ⟨2+i.val, by omega⟩ 0
```

### `AspisRefine.HonestPlacedHashCopies.change_copy`

`lean/refine/AspisHonestPlacedHashCopies.lean:21`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem change_copy (d : HonestSpend.Data) (i : Fin 2) :
    poseidonState (trace d) ⟨30+i.val, by omega⟩ 11 =
      poseidonState (trace d) ⟨31+i.val, by omega⟩ 0
```

### `AspisRefine.HonestPlacedHashCopies.nullifier_copy`

`lean/refine/AspisHonestPlacedHashCopies.lean:32`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem nullifier_copy (d : HonestSpend.Data) :
    poseidonState (trace d) 25 11 = poseidonState (trace d) 26 0
```

### `AspisRefine.HonestPlacedHashCopies.owner_note`

`lean/refine/AspisHonestPlacedHashCopies.lean:42`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem owner_note (d : HonestSpend.Data) :
    digestOf (poseidonState (trace d) 0 11) = AppendNode.left (trace d) 1
```

## AspisHonestPlacedSerialization

Hypotheses and data: Fixed exact tower; HonestSpend.Data; existing ring embedding; row permutation, lam/chi/zc, LowWide alpha, roots, compact extra rows, C1/C2 words, challenges and states are data only. Degree and coefficient closure are discharged by the selected eta-zero constructor.

Scope limit for each result: Serializes the same placed trace and mapped public statement. It proves a local sumcheck accept predicate and exact compact semantic reader readback, not ModelAccepts, Checks, literal full semantic endpoint, actual C2/word commitment, causal transcript or full stored input. theta=mu=eta=0 remain whole-oracle obligations.

Section context:

```lean
open R0P AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open SemanticCoefficientCodec HonestPolynomialCodec
open AspisV8R19.SourceDuplexStep
```

### `AspisRefine.HonestPlacedSerialization.trace_read`

`lean/refine/AspisHonestPlacedSerialization.lean:27`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem trace_read (d : HonestSpend.Data) :
    HonestSelectedSerialized.trace (cells d) =
      fun c r => ExactBaseProjection.embed (HonestDigestPlacement.trace d c r)
```

### `AspisRefine.HonestPlacedSerialization.serialized_sumcheck`

`lean/refine/AspisHonestPlacedSerialization.lean:37`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem serialized_sumcheck (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (root : State) :
    R0P.Sumcheck.accept 27 10
      (HonestSelectedSerialized.G pi (pub d) (cells d) lam chi zc)
      (R0P.Mask.maskTotal (R0P.Mask.maskClaimsR0 HonestSelectedSerialized.B) pi
        (fun c r => ExactBaseProjection.embed (HonestDigestPlacement.trace d c r)))
      (fun i => polynomial (SemanticPayloadView.coeffAt (payloads d pi lam chi zc alpha root) i))
      (fun i => (alpha i).val)
```

### `AspisRefine.HonestPlacedSerialization.compact_read`

`lean/refine/AspisHonestPlacedSerialization.lean:49`. Establishes exactly the conclusion below; retains only the data/type/local support parameters listed above and in the statement. The module scope limit applies.

```lean
theorem compact_read (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (lam chi : WideExact) (zc : Fin 10 → WideExact) (alpha : Fin 10 → LowWide)
    (root initialRoot : State) (a : Fin 116 → LowWide) (b : Fin 29 → LowWide)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → WideExact) (states : Fin 25 → State) :
    HonestCompactReadback.readCompact (algebraMap QM31Exact WideExact)
      (HonestCompactAssembly.storedSemantic (payloads d pi lam chi zc alpha root) a b)
      initialRoot c1 c2 ch states = some (SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair (algebraMap QM31Exact WideExact) c2)
        (payloads d pi lam chi zc alpha root) ch)
```

The final source hashes and attempts are in P3-JOIN-R25-FINAL.json; final axioms in P3-JOIN-R25-AXIOMS.json. Failed elaborations are retained in COMPILES and excluded from the accepted audits.

Status: target not yet established.
