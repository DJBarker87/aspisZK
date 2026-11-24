Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR301Prefix.lean:16` establishes the following model theorem, not a source refinement:

```lean
theorem campaign_entry_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ L inp verdict tail,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[j]? = some (L, (inp, verdict)) ∧
      (run H (genNK tape C D)).1 = L ++ tail ∧
      (run H (genNK tape C D)).2.1.subs[j]? = some (inp, verdict)
```

The sole hypothesis `hj` selects an existing submission. All tapes, indexed campaigns, decoders, fallbacks and oracles are arbitrary; no restriction is imposed on submissions or queries. Each campaign entry records an ordered prefix of the full run, including the same answer occurrences, and the matching submission and verdict. The theorem does not identify the final prefix with the block-list cut, or establish the zero-submission case and the complete campaign read correspondence.

Item (2′) reuses `selectedFreshScore_cut`. Item (3) stops at the cut-log and complete answer correspondence. Item (4), including the pointwise fresh-failure comparison and split campaign premise, remains open, as does the sep campaign bound. The real program and any bit figure are out of scope. No earlier theorem or premise changed; `t` was not redefined.

The X20 focused compile receipt and axiom output are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
