Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

## Round 253

`AspisRR.Round253.address_union_indicator` in `lean/refine/AspisRR253AddressUnion.lean:11` is a model-level union inequality:

```lean
theorem address_union_indicator {A : Type} [DecidableEq A] (addresses : List A) (hit : A → Prop) :
    indicator (∃ a ∈ addresses, hit a) ≤
      ∑ a ∈ addresses.toFinset, indicator (hit a)
```

It has no adversary premise. Its generic type, decidable equality, address list and hit predicate parameterize a finite union. The set removes repeated addresses. It does not establish that a campaign win yields a hit, nor does it bound the adaptive hit mass or refine the real program.

Item 1 remains open at the link from a `genNK` campaign win to a forged-start hit of its first reader. Item 2 remains open at the adaptive first-hit mass law and the verifier-pass charge aggregation. Item 3, the four requested numerical comparisons with symbolic route mass, remains open. The honest-visit and five-case combinatorial results are reused from rounds 231–252; no new FreshKS theorem or sep campaign bound is claimed. The terminal and stored arms, the adaptive terminal transport and other END attachments remain open. `Round160.salt_log_law` alone does not establish that transport. The real program and any bit figure are out of scope.

The focused X20 compile is recorded in `RR-LEAN-ROUND253-RECEIPTS.json`; prior dependencies are reused. Raised limits: none.

Landing check exits 0.

Status: target not yet established.
