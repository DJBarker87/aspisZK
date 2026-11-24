Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 245 delivers one generic charging lemma, a partial step toward item 1. No FreshKS bound, campaign probability bound, counterexample, or source refinement is established. The real program and any bit figure are out of scope.

`AspisRR.Round245.fcount_eq_one_of_mem` (`lean/refine/AspisRR245Count.lean:9`), model theorem. Full statement:

```lean
theorem fcount_eq_one_of_mem {A E : Type} [DecidableEq A]
    (addr : E → A) (a : A) (L : List E) :
    ∀ seen : List A, a ∉ seen → a ∈ L.map addr → fcount addr a seen L = 1
```

For an arbitrary segment, an address occurring in that segment and absent from the preceding seen list is charged exactly once. The assumptions identify the segment and its first-read condition; they impose no condition on adversarial submissions or queries. The theorem does not identify the owning verifier pass or bound FreshKS. In particular, round 244's `prover_first_paidK` allows a first reader in an earlier verifier pass; the selected block's count is zero in that case. The missing bridge must place the first occurrence into the earlier pass and associate its charge with the campaign score. The present theorem is generic and does not itself construct that bridge.

The first compile failed due to a proof-script error; the changed source compiled in X20, using the existing dependency objects. Both attempts and their axiom audits are recorded in `RR-LEAN-ROUND245-RECEIPTS.json`. Raised limits: none.

Item 1 remains open at the selected-submission FreshKS definition and pointwise charging bound. Item 2 was not attempted: the campaign mass bound, symbolic route mass and requested four comparisons remain open. The terminal-arm adaptive transport and remaining END attachments also remain open. No claim is made that either requested statement is false.

Landing check exits 0.

Status: target not yet established.
