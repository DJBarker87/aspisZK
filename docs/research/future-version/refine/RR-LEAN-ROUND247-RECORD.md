Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target for the campaign is not proved.

## Round 247

`AspisRR.Round247.first_weight_and_later_zero` (`lean/refine/AspisRR247FirstWeight.lean:10`) is a generic model theorem:

```lean
theorem first_weight_and_later_zero {A E : Type} [DecidableEq A]
    (addr : E → A) (w : E → ℚ) (hw : ∀ e, 0 ≤ w e)
    (pre : List E) (e : E) (post : List E)
    (fresh : addr e ∉ pre.map addr) :
    w e ≤ fscore addr w [] (pre ++ e :: post) ∧
    fcount addr (addr e) (pre.reverse.map addr) [e] = 1 ∧
    fcount addr (addr e) ((pre ++ [e]).reverse.map addr) post = 0
```

The hypotheses are decidable address equality, nonnegative entry weights, and absence of the selected address from the prefix. They select a first occurrence and impose no submission or query restriction. The theorem supplies its exact entry weight as a lower bound for the total score, counts that occurrence once, and counts later occurrences zero times. It does not identify a `genNK` first reader, establish a FreshKS inequality or a mass bound, or refine the real program.

Item 1 remains open at instantiating this generic split on the aligned `genNK` log and origins, joining `prover_first_paidK` to the first-reader weight and the selected-pass case, and identifying the earlier verifier segment's charge. `prover_first_paidK` assumes `NodeInert` on the selected prefix; its complement is an excluded event. It also requires the address to be in `before`, so it does not alone cover a first read in the selected pass. No counterexample to the requested concrete statement has been established.

Item 2 remains open at a pointwise aggregation of the forged-start events and a probability transport to `kScore_le`. A per-address exact-once count alone does not bound a sum of submission indicators that may share that address. The four requested comparisons have not been derived. The route mass remains symbolic; the adaptive terminal transport and END attachments remain open. `FreshSaltInventory` and `salt_log_law` provide an exact presampling law for distinct salt addresses on the END experiment; they do not by themselves establish the stopped-cache coverage or the terminal transport.

The successful focused X20 compile and axiom audit are in `RR-LEAN-ROUND247-RECEIPTS.json`, using `RR-LEAN-ROUND212-LEAN-PATH.txt`. Two initial attempts used incorrect executable or search-path environments and did not compile the module; the corrected environment was used for the recorded compile. Imports were reused. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
