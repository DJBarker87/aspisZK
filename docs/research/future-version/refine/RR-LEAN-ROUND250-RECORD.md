Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved.

## Round 250

Item 1 is partial. The selected-pass fresh case is proved in `lean/refine/AspisRR250Fresh.lean:16`:

```lean
theorem selected_pass_fresh_charged {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (pre post : List KBlk)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (lg : (run H (genNK tape C D)).1 = (pre ++ KBlk.sub L inp ok V :: post).flatMap KBlk.log)
    (og : (run H (genNK tape C D)).2.2.1 = (pre ++ KBlk.sub L inp ok V :: post).flatMap KBlk.orig)
    (a : Bytes) (fresh : a ∉ (pre.flatMap KBlk.log ++ L).map Prod.fst)
    (present : a ∈ V.map Prod.fst) :
    ∃ (i : Nat) (u : State),
      (pre.flatMap KBlk.log ++ L ++ V)[i]? = some (a,u) ∧
      (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier ∧
      (∀ j, j < i → ∀ v, (pre.flatMap KBlk.log ++ L ++ V)[j]? ≠ some (a,v)) ∧
      wV ≤ kScore wA wV ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1)
```

This model theorem establishes that an address absent before a selected pass and present in that pass has a verifier-origin least reader, and its weight is bounded by the whole campaign score. Its hypotheses are the campaign's block-log and origin equations, nonnegative weights, absence before the pass, and presence in the pass; these select a case rather than constrain submissions or queries. It is not a source refinement. The block equations follow from `genNK_blocks`; connecting this fresh case to the specific block witness and forged-row read of `forged_start_prefix_charged` remains to be done. In particular, no unified `forged_start_charged_once` is claimed.

`repeated_address_count` (`lean/refine/AspisRR250Fresh.lean`) has the full statement:

```lean
theorem repeated_address_count :
    Round227.fcount (fun x : Nat => x) 0 [] [0, 0] = 1 ∧
    ([0, 0] : List Nat).length = 2
```

This model arithmetic example has no hypotheses. It shows that a submission-indexed count can repeat an address while first-occurrence count charges it once. It is not a counterexample to the full campaign mass inequality, for which no concrete experiment was constructed.

Item 2 remains open: prove inclusion of the campaign event in an address-deduplicated hit event, establish the associated mass bound and the verifier charge, and distinguish it from a sum of per-submission hit masses. The requested comparisons and symbolic route mass are not derived. `FreshSaltInventory` and `salt_log_law` do not by themselves establish the adaptive transport to the missing-label consumer; the stored arm also needs its issued-input routing premise. The single-submission result and prior receipts are reused.

The focused X20 compiles and axiom audits are recorded in `RR-LEAN-ROUND250-RECEIPTS.json`; the path list is `RR-LEAN-ROUND212-LEAN-PATH.txt`. The first fresh attempt failed elaboration; the source was changed before the successful attempts. The round 249 object was emitted because it was missing. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
