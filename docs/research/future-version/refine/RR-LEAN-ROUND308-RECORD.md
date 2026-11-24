Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR308Entry.lean:16` establishes this model theorem:

```lean
theorem prefix_eq_of_length {α : Type} (a b x y : List α)
    (h : a ++ x = b ++ y) (hlen : a.length = b.length) : a = b
```

The two hypotheses say that `a` and `b` are prefixes of the same list and have equal length. This establishes a list fact, not a source refinement.

`lean/refine/AspisRR308Entry.lean:22` establishes this model theorem:

```lean
theorem campaign_selected_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (hs : (run H (genNK tape C D)).2.1.subs =
      (pre ++ KBlk.sub L inp ok V :: post).filterMap KBlk.subRec)
    (hl : (run H (genNK tape C D)).1 =
      (pre ++ KBlk.sub L inp ok V :: post).flatMap KBlk.log)
    (hi : (pre.filter KBlk.isSub).length < k)
    (hlen : ∀ log tail,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[(pre.filter KBlk.isSub).length]? = some (log, (inp, ok)) →
      (run H (genNK tape C D)).1 = log ++ tail →
      log.length = (pre.flatMap KBlk.log ++ L ++ V).length) :
    (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
      k [] [])).2[(pre.filter KBlk.isSub).length]? =
        some (pre.flatMap KBlk.log ++ L ++ V, (inp, ok))
```

`hs` and `hl` identify the block decomposition's records and log, and `hi` selects an existing submission. `hlen` is a structural boundary alignment hypothesis; it is not discharged here and is not a constraint on submitted or queried values. The theorem establishes the exact campaign entry conditional on that alignment. It does not prove per-submission freshness equivalence or source refinement.

Item (2′) remains established; item (3) is reused. Item (4a) remains open at unconditional boundary alignment and transport of prior honest visits. Items (4b), (4c), and (4d), the separated campaign bound, and terminal transport remain open. The proposed read-count argument needs care: `prodNK` replays honest-call reads as KS adversary reads, while `Q_H` counts ASK-position reads. A bound by `Q_H` cannot be inferred merely from a prefix of the full log; no counterexample has been compiled here. No premise or earlier theorem changed; `t` was not redefined. The real program and any bit figure are out of scope.

Focused X20 results and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
