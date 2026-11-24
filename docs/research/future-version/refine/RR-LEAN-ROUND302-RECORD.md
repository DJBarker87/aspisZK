Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

The following are model theorems, not source refinements. All inputs are arbitrary. There are no hypotheses restricting submissions or queries.

`lean/refine/AspisRR302Final.lean:13`:

```lean
theorem camp_last_log (D : LiteralByteProtocol.Decoder) (d : Decision)
    (A : AspisRR.RoundKS2.Adv) (H : Bytes → State) :
    ∀ n (L : List (Bytes × State)) (h : List (Input × Bool)),
      ∃ r, (eval H (AspisRR.RoundKS2.camp D d A (n+1) L h)).2[n]? =
        some (L ++ (eval H (AspisRR.RoundKS2.camp D d A (n+1) L h)).1, r)
```

The last entry records the initial log followed by all reads of a nonempty KS campaign.

`lean/refine/AspisRR302Prefix.lean:16`:

```lean
theorem campaign_log_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∃ tail, (run H (genNK tape C D)).1 =
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).1 ++ tail
```

The complete KS campaign log is an ordered prefix of the complete genNK log. This does not identify the prefix with the cut.

`lean/refine/AspisRR302Prefix.lean:36`:

```lean
theorem campaign_answer_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∃ tail, ((run H (genNK tape C D)).1.map Prod.snd) =
      ((eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).1.map Prod.snd) ++ tail
```

The ordered campaign answer sequence is a prefix of the model answer sequence, including repeated reads.

`lean/refine/AspisRR302Zero.lean:16`:

```lean
theorem campaign_zero_cut {n : Nat} (tape : Nat → State) (C : CampNK n 0)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (Round272.cut bs).flatMap KBlk.log =
        (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
          0 [] [])).1
```

For zero submissions, a genNK block witness has empty cut log equal to the empty KS campaign log.

Item (2′) reuses `selectedFreshScore_cut`. Item (3) remains open for a positive submission count: identify the last boundary with the block cut. Then use that equality for the cut-level answer correspondence. Item (4), the pointwise fresh-failure comparison, split campaign premise, and sep campaign bound remain open. Terminal transport remains open. The real program and any bit figure are out of scope. No earlier theorem or premise changed; `t` was not redefined.

Focused X20 compile results and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. The first launch did not find its source; the second and third final-log attempts and the first prefix attempt reported proof errors. The successful replacements are recorded there. Landing check exits 0.

Status: target not yet established.
