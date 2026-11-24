Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR297Prover.lean` defines `prodNK : RoundKS2.Adv` by replaying the counted prefix from the start, using the prior verdict count as the submission index. The fallback is used only if the counted prefix returns none; its behaviour outside the in-range campaign correspondence is not established. This is a candidate model adapter, not source refinement.

`docs/research/future-version/lean/refine/AspisRR297Prover.lean:27` is a model theorem:

```lean
theorem prodNK_eval_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (L rest : List (Bytes × State)) (verdicts : List (Input × Bool)) (inp : Input)
    (hl : L ++ rest = (eval H (countedSegment (Round196.sampleN tape)
      (Round196.callCodeN tape) Round155.tape Round155.tape D C 0
      Round168.Fixed.initial verdicts.length)).1)
    (hi : (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial verdicts.length)).2 = some inp) :
    eval H (prodNK tape C D fallback L verdicts) = (rest, inp)
```

`docs/research/future-version/lean/refine/AspisRR297Prover.lean:43` is a model theorem:

```lean
theorem prodNK_first_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (hk : 0 < k) :
    ∃ inp tail,
      (eval H (prodNK tape C D fallback [] [])).2 = inp ∧
      (run H (genNK tape C D)).1 =
        (eval H (prodNK tape C D fallback [] [])).1 ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 ++ tail
```

`prodNK_eval_prefix` assumes `hl`, that the prior log is an exact occurrence-ordered prefix, and `hi`, that the counted program returns the indicated input. These are execution correspondence conditions, not restrictions on adversary queries or submissions; they remain to be proved for every campaign invocation. `prodNK_first_boundary` assumes only `hk`, selecting an existing first submission. It identifies the initial adapter output and the following verifier-read boundary; it does not establish the complete KS campaign run or its outcome list. All other parameters are universally quantified.

Item (2′) reuses `selectedFreshScore_cut`. Item (3) remains open at the induction showing prior KS logs equal the corresponding counted prefixes, and the complete cut-log, oracle-answer, submission and verdict correspondences. Item (4), pointwise fresh-failure comparison and the split campaign premise and bound, remains open. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

X20 compile receipts and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
