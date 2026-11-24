Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

The following are model theorems, not source refinements. All functions, tapes, terms, decoders, fallbacks and oracles are arbitrary. No restriction is imposed on submitted inputs or queries.

`lean/refine/AspisRR300Campaign.lean:16` — The first KS campaign entry equals the first counted boundary. The only hypothesis `hk` states that the indexed term has at least one submission.

```lean
theorem campaign_initial_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (m : Nat) (hk : 0 < k) :
    ∃ inp,
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial 0)).2 = some inp ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        (m+1) [] [])).2.head? =
        some ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial 0)).1 ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2))
```

`lean/refine/AspisRR300Campaign.lean:40` — Induction through the actual campaign establishes all later counted entries from a supplied prior boundary. The hypotheses identify the prior boundary, the accumulated verdict count, and the in-range index; they do not restrict adversarial behavior.

```lean
theorem campaign_tail_boundaries {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i + 1 →
    (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp →
    i + m < k →
    ∀ j, j < m → ∃ next,
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1+j))).2 = some next ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback) m
        ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
         (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) verdicts)).2[j]? =
        some ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1+j))).1 ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).1,
          (next, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).2))
```

`lean/refine/AspisRR300Campaign.lean:87` — From empty campaign state, each in-range KS entry has the counted prefix through its verifier, the counted submitted input and its verifier verdict. The hypothesis `hj` selects an existing submission.

```lean
theorem campaign_boundaries {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial j)).2 = some inp ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[j]? =
        some ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial j)).1 ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2))
```

`lean/refine/AspisRR300Campaign.lean:126` — Each in-range KS entry has the same submission and verdict as genNK at that index. The hypothesis `hj` selects an existing submission.

```lean
theorem campaign_submission {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[j]? =
        some ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial j)).1 ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2)) ∧
      (run H (genNK tape C D)).2.1.subs[j]? =
        some (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2)
```

These results do not identify the final KS log with the block-list cut, establish a separate answer correspondence, prove the pointwise fresh-failure comparison, or provide a split campaign premise or sep bound. Item (2′) reuses `selectedFreshScore_cut`. Item (3) remains open at the cut-log and answer correspondence; item (4) remains open. The real program and any bit figure are out of scope. No earlier theorem or premise changed; `t` was not redefined.

X20 compile receipts, including failed attempts and axiom outputs, are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
