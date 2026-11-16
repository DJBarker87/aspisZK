# Round 23 statements and hypothesis audit

No target hypothesis was added. Parameters are data, a field instance and (where used) the existing packing basis. `preserves`, `preserves_late`, `preserves_values` and `late_read` have only row/column support conditions; `level_succ` has the exact path-row support condition. These are local helper domains, not semantic, runtime, collision or acceptance premises. The occupied-row result is an iff/case split, with no assumed nonzero limb. The selected-prefix result fixes theta and mu to zero by data definition; it is not arbitrary-prefix completeness.

## AspisHonestAssetTrace

Model/local constructor lemmas; no emitted-source refinement or model acceptance is asserted.

### `AspisRefine.HonestAssetTrace.asset_cells`

Establishes: For the existing spend statement, both selected asset cells equal the chosen asset. Scope limit: The path digests remain independent data; digest, occupancy, copy and full acceptance are open.

`lean/refine/AspisHonestAssetTrace.lean:20`

```lean
theorem asset_cells (d : HonestSpend.Data) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) :
    trace d cur path 1 44 = d.asset ∧ trace d cur path 1 508 = d.asset
```

### `AspisRefine.HonestAssetTrace.asset_holds`

Establishes: All actual asset-family equations hold, including withdrawal amount one. Scope limit: The path digests remain independent data; digest, occupancy, copy and full acceptance are open.

`lean/refine/AspisHonestAssetTrace.lean:28`

```lean
theorem asset_holds (d : HonestSpend.Data) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) :
    Holds assetFamily (HonestSpend.statement d) (trace d cur path)
```

### `AspisRefine.HonestAssetTrace.five_families`

Establishes: One trace satisfies value, path, schedule, scalar Poseidon and asset simultaneously for the round 22 spend statement. Scope limit: The path digests remain independent data; digest, occupancy, copy and full acceptance are open.

`lean/refine/AspisHonestAssetTrace.lean:44`

```lean
theorem five_families (d : HonestSpend.Data) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) :
    Holds valueFamily (HonestSpend.statement d) (trace d cur path) ∧
    Holds pathFamily (HonestSpend.statement d) (trace d cur path) ∧
    Holds scheduleFamily (HonestSpend.statement d) (trace d cur path) ∧
    Holds poseidonScalarFamily (HonestSpend.statement d) (trace d cur path) ∧
    Holds assetFamily (HonestSpend.statement d) (trace d cur path)
```

The exact source SHA256, command and final successful attempt are in the compile record.

## AspisHonestMaskIdentity

Model/local constructor lemmas; no emitted-source refinement or model acceptance is asserted.

### `AspisRefine.HonestMaskIdentity.mask_total`

Establishes: The eta/alpha-independent claim expression equals the existing selected maskTotal, including the coefficient-indexed lane-28 Libra tail. Scope limit: No originalTotal-zero, coefficient descent, serialization or model acceptance claim.

`lean/refine/AspisHonestMaskIdentity.lean:19`

```lean
theorem mask_total (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024) (t : Trace K) :
    maskTotal (maskClaimsR0 B) pi t = claim B pi t
```

### `AspisRefine.HonestMaskIdentity.initial_sum`

Establishes: The actual virtual polynomial starts at that claim plus eta times originalTotal. Scope limit: No originalTotal-zero, coefficient descent, serialization or model acceptance claim.

`lean/refine/AspisHonestMaskIdentity.lean:26`

```lean
theorem initial_sum (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (pre : Fin 14 → K) (eta : K) :
    bsum 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta) =
      claim B pi t + eta * originalTotal pub B t pre
```

The exact source SHA256, command and final successful attempt are in the compile record.

## AspisHonestOccupancyTrace

Model/local constructor lemmas; no emitted-source refinement or model acceptance is asserted.

### `AspisRefine.HonestOccupancyTrace.occupied_row_iff`

Establishes: The constructed occupied-row constraints hold exactly when the last digest limb is nonzero. Scope limit: No nonzero digest fact for the chosen spend or complete occupancy/copy trace claim.

`lean/refine/AspisHonestOccupancyTrace.lean:18`

```lean
theorem occupied_row_iff (digest : Digest K) (value : K) :
    (∀ r ∈ occupancyLanesLiteral 1 0 0 (occupiedRow digest value), r = 0) ↔
      digest 7 ≠ 0
```

### `AspisRefine.HonestOccupancyTrace.zero_limb_residual`

Establishes: The inverse constraint residual is -1 at a zero last digest limb, and zero otherwise. Scope limit: No nonzero digest fact for the chosen spend or complete occupancy/copy trace claim.

`lean/refine/AspisHonestOccupancyTrace.lean:28`

```lean
theorem zero_limb_residual (digest : Digest K) (value : K) :
    (occupancyLanesLiteral 1 0 0 (occupiedRow digest value)).getD 1 0 =
      if digest 7 = 0 then -1 else 0
```

### `AspisRefine.HonestOccupancyTrace.empty_withdrawal_row`

Establishes: The all-zero second slot satisfies the withdrawal occupancy constraints. Scope limit: No nonzero digest fact for the chosen spend or complete occupancy/copy trace claim.

`lean/refine/AspisHonestOccupancyTrace.lean:35`

```lean
theorem empty_withdrawal_row :
    ∀ r ∈ occupancyLanesLiteral (0 : K) 1 0 (fun _ => 0), r = 0
```

The exact source SHA256, command and final successful attempt are in the compile record.

## AspisHonestPathTrace

Model/local constructor lemmas; no emitted-source refinement or model acceptance is asserted.

### `AspisRefine.HonestPathTrace.level_succ`

Establishes: The chosen path row and its successor use the same level index. Scope limit: The current/sibling digests are data; hash/copy linkage is not established.

`lean/refine/AspisHonestPathTrace.lean:32`

```lean
theorem level_succ (b : Fin 1024) (hb : PathRow b) : level (succRow b) = level b
```

### `AspisRefine.HonestPathTrace.path_holds`

Establishes: The assigned Boolean direction/current/sibling rows satisfy the literal path family. Scope limit: The current/sibling digests are data; hash/copy linkage is not established.

`lean/refine/AspisHonestPathTrace.lean:40`

```lean
theorem path_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds pathFamily pub (fill A cur path)
```

### `AspisRefine.HonestPathTrace.preserves_values`

Establishes: The path fill leaves all rows at or above 1008 unchanged. Scope limit: The current/sibling digests are data; hash/copy linkage is not established.

`lean/refine/AspisHonestPathTrace.lean:72`

```lean
theorem preserves_values (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (c : Fin 29) (b : Fin 1024)
    (hb : 1008 ≤ b.val) : fill A cur path c b = A c b
```

The exact source SHA256, command and final successful attempt are in the compile record.

## AspisHonestPoseidonTrace

Model/local constructor lemmas; no emitted-source refinement or model acceptance is asserted.

### `AspisRefine.HonestPoseidonTrace.states_step`

Establishes: One symbolic step of the forward state recurrence. Scope limit: No copy-registry, digest/public binding or full acceptance claim.

`lean/refine/AspisHonestPoseidonTrace.lean:18`

```lean
theorem states_step (initial absorption : Fin 16 → K) (r : Fin 11) :
    states initial absorption (r.val+1) =
      poseidonTransition r (states initial absorption r.val) absorption
```

### `AspisRefine.HonestPoseidonTrace.preserves`

Establishes: Filling intermediate rows preserves every cell outside columns 0–15, blocks 0–56, and local rows 1–11. Scope limit: No copy-registry, digest/public binding or full acceptance claim.

`lean/refine/AspisHonestPoseidonTrace.lean:33`

```lean
theorem preserves (A : Trace K) (c : Fin 29) (b : Fin 1024)
    (h : 16 ≤ c.val ∨ 57 ≤ b.val/16 ∨ b.val%16 = 0 ∨ 12 ≤ b.val%16) :
    fill A c b = A c b
```

### `AspisRefine.HonestPoseidonTrace.state_read`

Establishes: Each committed intermediate state reads back the symbolic recurrence. Scope limit: No copy-registry, digest/public binding or full acceptance claim.

`lean/refine/AspisHonestPoseidonTrace.lean:41`

```lean
theorem state_read (A : Trace K) (block : Fin 57) (r : Fin 12) :
    poseidonState (fill A) block (r.castLE (by omega)) =
      states (poseidonState A block 0) (poseidonState A block 12) r.val
```

### `AspisRefine.HonestPoseidonTrace.absorption_read`

Establishes: The absorption row is preserved. Scope limit: No copy-registry, digest/public binding or full acceptance claim.

`lean/refine/AspisHonestPoseidonTrace.lean:58`

```lean
theorem absorption_read (A : Trace K) (block : Fin 57) :
    poseidonState (fill A) block 12 = poseidonState A block 12
```

### `AspisRefine.HonestPoseidonTrace.poseidon_holds`

Establishes: All canonical scalar Poseidon-family successor constraints hold. Scope limit: No copy-registry, digest/public binding or full acceptance claim.

`lean/refine/AspisHonestPoseidonTrace.lean:66`

```lean
theorem poseidon_holds (pub : Public K) (A : Trace K) :
    Holds poseidonScalarFamily pub (fill A)
```

### `AspisRefine.HonestPoseidonTrace.output`

Establishes: The constructed final state equals the existing symbolic permutation on its absorbed input. Scope limit: No copy-registry, digest/public binding or full acceptance claim.

`lean/refine/AspisHonestPoseidonTrace.lean:79`

```lean
theorem output (pub : Public K) (A : Trace K) (block : Fin 57) :
    poseidonState (fill A) block 11 =
      poseidonPermutation (poseidonAbsorbedInput (fill A) block)
```

The exact source SHA256, command and final successful attempt are in the compile record.

## AspisHonestScheduleTrace

Model/local constructor lemmas; no emitted-source refinement or model acceptance is asserted.

### `AspisRefine.HonestScheduleTrace.schedule_seed`

Establishes: The seed satisfies every full-initialization, node-initialization and forbidden-absorption equation. Scope limit: No hash-input linkage across blocks or full acceptance claim.

`lean/refine/AspisHonestScheduleTrace.lean:24`

```lean
theorem schedule_seed (pub : Public K) (A : Trace K) :
    Holds scheduleFamily pub (seed pub A)
```

### `AspisRefine.HonestScheduleTrace.poseidon_holds`

Establishes: The schedule seed followed by forward filling satisfies the scalar Poseidon family. Scope limit: No hash-input linkage across blocks or full acceptance claim.

`lean/refine/AspisHonestScheduleTrace.lean:44`

```lean
theorem poseidon_holds (pub : Public K) (A : Trace K) :
    Holds poseidonScalarFamily pub (trace pub A)
```

### `AspisRefine.HonestScheduleTrace.schedule_holds`

Establishes: The forward Poseidon fill preserves the schedule family. Scope limit: No hash-input linkage across blocks or full acceptance claim.

`lean/refine/AspisHonestScheduleTrace.lean:48`

```lean
theorem schedule_holds (pub : Public K) (A : Trace K) :
    Holds scheduleFamily pub (trace pub A)
```

### `AspisRefine.HonestScheduleTrace.preserves_late`

Establishes: The composed seed/fill leaves every cell in blocks 57–63 unchanged. Scope limit: No hash-input linkage across blocks or full acceptance claim.

`lean/refine/AspisHonestScheduleTrace.lean:63`

```lean
theorem preserves_late (pub : Public K) (A : Trace K) (c : Fin 29) (b : Fin 1024)
    (hb : 57 ≤ b.val/16) : trace pub A c b = A c b
```

The exact source SHA256, command and final successful attempt are in the compile record.

## AspisHonestSelectedSemantic

Model/local constructor lemmas; no emitted-source refinement or model acceptance is asserted.

### `AspisRefine.HonestSelectedSemantic.lanesComp_zero`

Establishes: Theta zero selects exactly lane zero, by a symbolic finite-sum split. Scope limit: No arbitrary-prefix completeness, ProductionHolds, serialized transcript, consistent oracle or model acceptance claim.

`lean/refine/AspisHonestSelectedSemantic.lean:20`

```lean
theorem lanesComp_zero (lanes : Fin 29 → (Fin 10 → Bool) → K) (b : Fin 10 → Bool) :
    lanesComp 0 lanes b = lanes 0 b
```

### `AspisRefine.HonestSelectedSemantic.first_lane_zero`

Establishes: The constructed trace has zero packed Poseidon lane zero, for arbitrary lambda/chi and Boolean row. Scope limit: No arbitrary-prefix completeness, ProductionHolds, serialized transcript, consistent oracle or model acceptance claim.

`lean/refine/AspisHonestSelectedSemantic.lean:27`

```lean
theorem first_lane_zero (pub : Public K) (A : Trace K) (B : PackBasis F)
    (lam chi : K) (b : Fin 10 → Bool) :
    laneOf (HonestScheduleTrace.trace pub A) pub lam chi B 0 b = 0
```

### `AspisRefine.HonestSelectedSemantic.boolean_zero`

Establishes: For the explicitly defined prefix with theta = mu = 0, every original virtual-polynomial Boolean row is zero. Scope limit: No arbitrary-prefix completeness, ProductionHolds, serialized transcript, consistent oracle or model acceptance claim.

`lean/refine/AspisHonestSelectedSemantic.lean:42`

```lean
theorem boolean_zero (pub : Public K) (A : Trace K) (B : PackBasis F)
    (lam chi : K) (zc : Fin 10 → K) (b : Fin 10 → Bool) :
    virtualPoly pub B (HonestScheduleTrace.trace pub A) (pre lam chi zc) (ofBool b) = 0
```

### `AspisRefine.HonestSelectedSemantic.boolean_sum_zero`

Establishes: The recursive Boolean sum of zero is zero in every dimension. Scope limit: No arbitrary-prefix completeness, ProductionHolds, serialized transcript, consistent oracle or model acceptance claim.

`lean/refine/AspisHonestSelectedSemantic.lean:51`

```lean
theorem boolean_sum_zero (n : Nat) : bsumB n (fun _ => (0 : K)) = 0
```

### `AspisRefine.HonestSelectedSemantic.original_total_zero`

Establishes: The originalTotal is zero for the constructed trace and explicitly selected prefix. Scope limit: No arbitrary-prefix completeness, ProductionHolds, serialized transcript, consistent oracle or model acceptance claim.

`lean/refine/AspisHonestSelectedSemantic.lean:56`

```lean
theorem original_total_zero (pub : Public K) (A : Trace K) (B : PackBasis F)
    (lam chi : K) (zc : Fin 10 → K) :
    originalTotal pub B (HonestScheduleTrace.trace pub A) (pre lam chi zc) = 0
```

### `AspisRefine.HonestSelectedSemantic.initial_claim`

Establishes: The actual masked Boolean sum equals the eta-independent claim for the selected prefix. Scope limit: No arbitrary-prefix completeness, ProductionHolds, serialized transcript, consistent oracle or model acceptance claim.

`lean/refine/AspisHonestSelectedSemantic.lean:66`

```lean
theorem initial_claim (pub : Public K) (A : Trace K) (B : PackBasis F)
    (pi : Fin 1024 ≃ Fin 1024) (lam chi : K) (zc : Fin 10 → K) (eta : K) :
    bsum 10 (virtualPolyZ (maskClaimsR0 B) pi pub B (HonestScheduleTrace.trace pub A)
      (pre lam chi zc) eta) = HonestMaskIdentity.claim B pi (HonestScheduleTrace.trace pub A)
```

### `AspisRefine.HonestSelectedSemantic.selected_sumcheck`

Establishes: The forward polynomials satisfy recursive sumcheck acceptance at the actual selected mask claim, for every eta/alpha. Scope limit: No arbitrary-prefix completeness, ProductionHolds, serialized transcript, consistent oracle or model acceptance claim.

`lean/refine/AspisHonestSelectedSemantic.lean:72`

```lean
theorem selected_sumcheck (pub : Public K) (A : Trace K) (B : PackBasis F)
    (pi : Fin 1024 ≃ Fin 1024) (lam chi : K) (zc : Fin 10 → K)
    (eta : K) (alpha : Fin 10 → K) :
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi pub B (HonestScheduleTrace.trace pub A)
      (pre lam chi zc) eta) (HonestMaskIdentity.claim B pi (HonestScheduleTrace.trace pub A))
      (HonestSemanticSumcheck.polys B pi pub (HonestScheduleTrace.trace pub A)
        (pre lam chi zc) eta alpha) alpha
```

The exact source SHA256, command and final successful attempt are in the compile record.

## AspisHonestTraceRegions

Model/local constructor lemmas; no emitted-source refinement or model acceptance is asserted.

### `AspisRefine.HonestTraceRegions.late_read`

Establishes: The schedule/path composition preserves the existing sparse value region. Scope limit: No digest, occupancy, copy, coefficient descent or full acceptance claim.

`lean/refine/AspisHonestTraceRegions.lean:18`

```lean
theorem late_read (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    trace pub A cur path c b = HonestValueTrace.putValues A c b
```

### `AspisRefine.HonestTraceRegions.value_holds`

Establishes: The composed trace satisfies the value family. Scope limit: No digest, occupancy, copy, coefficient descent or full acceptance claim.

`lean/refine/AspisHonestTraceRegions.lean:24`

```lean
theorem value_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds valueFamily pub (trace pub A cur path)
```

### `AspisRefine.HonestTraceRegions.path_holds`

Establishes: The composed trace satisfies the path family. Scope limit: No digest, occupancy, copy, coefficient descent or full acceptance claim.

`lean/refine/AspisHonestTraceRegions.lean:44`

```lean
theorem path_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds pathFamily pub (trace pub A cur path)
```

### `AspisRefine.HonestTraceRegions.schedule_holds`

Establishes: The same composed trace satisfies the schedule family. Scope limit: No digest, occupancy, copy, coefficient descent or full acceptance claim.

`lean/refine/AspisHonestTraceRegions.lean:63`

```lean
theorem schedule_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds scheduleFamily pub (trace pub A cur path)
```

### `AspisRefine.HonestTraceRegions.poseidon_holds`

Establishes: The same composed trace satisfies the canonical scalar Poseidon family. Scope limit: No digest, occupancy, copy, coefficient descent or full acceptance claim.

`lean/refine/AspisHonestTraceRegions.lean:67`

```lean
theorem poseidon_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds poseidonScalarFamily pub (trace pub A cur path)
```

The exact source SHA256, command and final successful attempt are in the compile record.
