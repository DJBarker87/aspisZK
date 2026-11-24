Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`docs/research/future-version/lean/refine/AspisRR296Segment.lean:37` is a model theorem:

```lean
theorem countedSegment_present {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (eval H (countedSegment sample code nc pc D C j h i)).2 = some inp
```

`docs/research/future-version/lean/refine/AspisRR296Segment.lean:61` is a model theorem:

```lean
theorem countedSegment_verifier_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail, (run H (gameNK sample code nc pc D C j xs hs q h acc)).1 =
      (eval H (countedSegment sample code nc pc D C j h i)).1 ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 ++ tail
```

`docs/research/future-version/lean/refine/AspisRR296Segment.lean:102` is a model theorem:

```lean
theorem countedSegment_submission {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ pre tail, pre.length = i ∧
      (run H (gameNK sample code nc pc D C j xs hs q h acc)).2.1.subs =
      acc ++ pre ++ (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2) :: tail
```

The index bound in `countedSegment_present` selects an existing submission; the other two hypotheses identify the computed selected input. These are structural execution conditions, not restrictions on queries or submissions. All other parameters are universally quantified. The counted program executes prior verifier passes and stops before the selected verifier. These results do not establish the KS campaign correspondence or source refinement.

Item (2′) reuses `selectedFreshScore_cut`. Item (3) remains open at occurrence-aware replay of the counted prefix, `prodNK : RoundKS2.Adv`, the campaign prefix invariant and cut-log, answer, submission and verdict correspondences. Item (4), the pointwise fresh-failure comparison and separated campaign premise and bound, remains open. The real program and any bit figure are out of scope. No premise or earlier theorem was changed; `t` was not redefined.

X20 compile receipts and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`; attempts 3 and 4 failed during proof elaboration and were corrected. Landing check exits 0.

Status: target not yet established.
