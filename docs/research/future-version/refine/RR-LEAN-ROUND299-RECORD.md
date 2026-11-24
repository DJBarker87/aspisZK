Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`docs/research/future-version/lean/refine/AspisRR299Campaign.lean:15` is a model theorem:

```lean
theorem campaign_next_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (i m : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i + 1)
    (hi : (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i + 1 < k) :
    ∃ rest next,
      let L := (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
      let N := (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))).1
      let v := (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).2
      N = L ++ rest ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        (m+1) L verdicts)).2.head? =
          some (N ++ (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).1, (next, v))
```

`docs/research/future-version/lean/refine/AspisRR299Campaign.lean:41` is a model theorem:

```lean
theorem campaign_next_step {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (i m : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i + 1)
    (hi : (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i + 1 < k) :
    ∃ rest next,
      let L := (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
      let N := (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))).1
      let V := eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)
      N = L ++ rest ∧
      eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        (m+1) L verdicts) =
        (rest ++ V.1 ++ (eval H (RoundKS2.camp D AspisR33.dV_aspisR33
          (prodNK tape C D fallback) m (N ++ V.1) (verdicts ++ [(next, V.2)]))).1,
         (N ++ V.1, (next, V.2)) :: (eval H (RoundKS2.camp D AspisR33.dV_aspisR33
          (prodNK tape C D fallback) m (N ++ V.1) (verdicts ++ [(next, V.2)]))).2)
```

These results identify a next KS campaign boundary and its actual recursive continuation when the prior counted boundary is supplied. The hypotheses `hv`, `hi`, and `hk` identify the invocation index, computed input, and an existing next submission; they impose no restriction on submitted inputs or queries. The other parameters are arbitrary. These results do not establish the invariant from the initial state or source refinement.

Item (2′) reuses `selectedFreshScore_cut`. Item (3) remains open at the induction over the actual KS campaign from the initial state, then cut-log, answer, submission and verdict correspondences. Item (4), the pointwise fresh-failure comparison, split campaign premise and sep bound, remains open. The real program and any bit figure are out of scope. No premise or earlier theorem changed; `t` was not redefined.

X20 compile receipts and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Attempt 1 had an unresolved list equality; attempts 2 and 3 succeeded after source changes. Landing check exits 0.

Status: target not yet established.
