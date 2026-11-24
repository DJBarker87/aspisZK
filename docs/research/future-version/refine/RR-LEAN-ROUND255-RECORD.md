Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round255.paid_first_hit_union` (`lean/refine/AspisRR255PaidUnion.lean:22`) is a pointwise model theorem. For any aligned-entry list `log` and any predicate `hit`, it states that the indicator of a hit at an address whose first entry has adversary or verifier origin is at most the sum of hit indicators over the distinct `paidAddresses log`. The parameters are arbitrary; the theorem has no hypotheses restricting a campaign, submissions or queries. It does not prove that a campaign win has such a witness, control the adaptive mass, or refine the real program.

The full statement is:

```lean
theorem paid_first_hit_union (log : List Ent) (hit : Bytes → Prop) :
    indicator (∃ pre e post, log = pre ++ e :: post ∧
      entAddr e ∉ pre.map entAddr ∧
      (e.2 = Origin.adversary ∨ e.2 = Origin.verifier) ∧ hit (entAddr e)) ≤
    ∑ a ∈ (paidAddresses log).toFinset, indicator (hit a)
```

Item 1 remains partial: the proof stops before deriving the forged-start hit from an accepted redirect on a `genNK` submission prefix and connecting that witness to the paid first entry. Item 2 is open: the adaptive first-hit law and verifier-pass mass bound are not established. Item 3 is open because the bound is not established. The real program and any bit figure are out of scope. No numerical security figure is claimed.

Round 160's `salt_log_law` pre-samples fixed distinct salt addresses on the END experiment; it does not by itself establish the general label-window transport, the all-session inventory, or the stored-arm routing. These remain obligations. The focused X20 result and attempts are recorded in `RR-LEAN-ROUND255-RECEIPTS.json`; prior compiled dependencies were reused. Landing check exits 0.

Status: target not yet established.
