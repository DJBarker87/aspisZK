Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`lean/refine/AspisRR305Final.lean:16` is a model-level theorem:

```lean
theorem campaign_final_record {n k : Nat} (tape : Nat → State) (C : CampNK n (k+1))
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∃ inp verdict tail,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        (k+1) [] [])).2[k]? =
        some ((eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
          (k+1) [] [])).1, (inp, verdict)) ∧
      (run H (genNK tape C D)).1 =
        (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
          (k+1) [] [])).1 ++ tail ∧
      (run H (genNK tape C D)).2.1.subs[k]? = some (inp, verdict)
```

The final campaign entry has the whole campaign log and the same indexed input and verdict as the genNK outcome; the campaign log is a prefix of the complete genNK log. The theorem does not identify the cut boundary.

`lean/refine/AspisRR305Final.lean:38` is a model-level theorem:

```lean
theorem no_sub_no_record (bs : List Round228.KBlk)
    (h : bs.filter Round228.KBlk.isSub = []) :
    bs.filterMap Round228.KBlk.subRec = []
```

A block suffix with no submission has no submission records.

`lean/refine/AspisRR305Final.lean:49` is a model-level theorem:

```lean
theorem final_block_record (pre post : List Round228.KBlk)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (h : post.filter Round228.KBlk.isSub = []) :
    ((pre ++ Round228.KBlk.sub L inp ok V :: post).filterMap Round228.KBlk.subRec)[(pre.filterMap Round228.KBlk.subRec).length]? = some (inp, ok)
```

The submission record of a final submission block occurs after the records of its preceding blocks. This does not identify its index with the campaign boundary.

`campaign_final_record` applies to arbitrary tape, campaign, decoder, fallback and oracle, with a positive submission count expressed as `k+1`. `no_sub_no_record` and `final_block_record` assume only the stated structural absence of later submission blocks; they constrain neither queries nor submitted inputs. No theorem is a source refinement.

Item (2′) reuses `selectedFreshScore_cut`. Item (3) stops before identifying the final campaign boundary with the last block cut. The positive-case cut-log equality and answer equality remain open; the zero case is reused from round 302. Item (4), the pointwise fresh-failure comparison, split campaign premise, sep campaign bound and terminal transport remain open. No earlier theorem or premise changed; `t` was not redefined. The real program and any bit figure are out of scope.

Focused compile receipts and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
