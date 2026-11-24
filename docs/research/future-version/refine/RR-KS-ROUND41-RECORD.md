# RR-KS round 41: initial verifier count gate

Proved the emitted verifier's initial count gate and the count bounds necessary for a Done result. Open: strict ordering and the remaining caller invariants, value-level merged-level refinement, deployed-verifier separation, construction of the cut comparison path, word alignment, failure-or-collision transport and the campaign figure. This advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The target is the item-29 pin of record: source `3f7ef8d44b9`, on-chain emission `caeba5ecb92`, X20-packaged at `14bd4af052e`; devnet run 7b passed. The call-graph check `c00a8de6d66` is lexical, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal.

The full statements below are local source-helper results in `AspisRRKS41Count.lean`: `zero_count` at line 8, `excessive_count` at line 15, and `done_count_bounds` at line 24. The last theorem's Done equation is an execution-result condition. The excessive-count theorem's nonzero and excessive conditions select the source branch; neither constrains adversary queries. The parameters are arbitrary and there are no other hypotheses or external axioms. The Done constructor includes its Boolean value, so the theorem does not assume acceptance.

```lean
theorem zero_count {H : Type} (d : aspis_core.digest.Digest32 H) (hash : H)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (slot : Slice U8) :
    aspis_r1_cost_probe.multiproof.verify_counting_merged d hash root idx val 0#usize slot =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Malformed, idx, val) := by
  simp [aspis_r1_cost_probe.multiproof.verify_counting_merged]

theorem excessive_count {H : Type} (d : aspis_core.digest.Digest32 H) (hash : H)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (n : Usize) (slot : Slice U8)
    (nonzero : n ≠ 0#usize)
    (excessive : n > aspis_r1_cost_probe.multiproof.MAX_MERGED) :
    aspis_r1_cost_probe.multiproof.verify_counting_merged d hash root idx val n slot =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Malformed, idx, val) := by
  simp [aspis_r1_cost_probe.multiproof.verify_counting_merged, nonzero, excessive]

theorem done_count_bounds {H : Type} (d : aspis_core.digest.Digest32 H) (hash : H)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (n : Usize) (slot : Slice U8)
    (b : Bool) (offset : Usize) (idx' : Array U32 22#usize)
    (val' : Array (Array U8 32#usize) 22#usize)
    (done : aspis_r1_cost_probe.multiproof.verify_counting_merged d hash root idx val n slot =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Done b offset, idx', val')) :
    n ≠ 0#usize ∧ n ≤ aspis_r1_cost_probe.multiproof.MAX_MERGED := by
  have nz : n ≠ 0#usize := by
    intro eq
    subst n
    rw [zero_count] at done
    cases (Result.ok_injective done)
  refine ⟨nz, ?_⟩
  by_contra h
  have gt : n > aspis_r1_cost_probe.multiproof.MAX_MERGED := by exact lt_of_not_ge h
  rw [excessive_count d hash root idx val n slot nz gt] at done
  cases (Result.ok_injective done)

```

The gate does not establish ordered live indices, any loop invariant, or source-to-model refinement. Round 39's unrestricted-refinement counterexample remains applicable. Round 40's `terminal_auth` is reused as the terminal authentication consequence; it assumes a separately recorded comparison path and does not construct it from the cut. Round 160's salt pre-sampling law concerns the named salt inventory; it does not by itself supply round 153's all-eligible-label coordinate selection, stored-arm routing, or the full adaptive execution transport required by MissingTarget.

The focused compile against the item-29 X20 package is in `RR-KS-ROUND41-RECEIPTS.json`, with ordered path list in `RR-KS-ROUND41-LEAN-PATH.txt`. Earlier objects were reused. landing check exits 0.

Stopped at item 1: the count portion of the initial caller gate is proved; strict ordering and the cross-level invariants remain next. Item 2 retains round 40's terminal authentication but its cut-recovery construction is open. Item 3 was not reached.

Status: target not yet established.
