Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

## Round 254

`AspisRR.Round254.logged_hit_address_union` (`lean/refine/AspisRR254LogUnion.lean:16`) is a model theorem:

```lean
theorem logged_hit_address_union {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (hit : Bytes → State → Prop) :
    indicator (∃ a u, (a,u) ∈ (run H (genNK tape C D)).1 ∧ hit a u) ≤
      ∑ a ∈ (((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1).map entAddr).toFinset, indicator (hit a (H a))
```

The parameters are the unrestricted campaign, tape, decoder, oracle and arbitrary hit predicate; there are no additional hypotheses. The theorem uses oracle consistency and the aligned lengths of the log and origins to lift a hit at a logged answer to the distinct address set underlying `kScore`, then applies round 253's union inequality. It is pointwise and is not a probability bound or a refinement of the real program. It does not establish that the hit is a forged start or that its first reader is paid.

Item 1 is partial: the address union now has the actual `genNK` aligned support and shared-oracle answers. The missing step is to derive the required forged-start hit from a campaign win with the stated exclusions and identify it at the first reader. Item 2 is open: the adaptive first-hit law and mass bound on the interleaved campaign, including verifier-pass charges and the excluded events, have not been proved. Item 3 is open because the campaign bound is not established. No numerical figures are claimed. The real program and any bit figure are out of scope.

Round 160's `salt_log_law` presamples a fixed finite set of distinct salt addresses while retaining the END experiment; it does not by itself supply the label-window transport, all-session inventory, or the stored-arm issued-input attachment of round 153. Those obligations remain open.

The focused X20 compile and earlier attempts are recorded in `RR-LEAN-ROUND254-RECEIPTS.json`; unchanged dependencies are reused. The second attempt failed during elaboration and is not a theorem result; the final source compiles with the listed three axioms. Landing check exits 0.

Status: target not yet established.
