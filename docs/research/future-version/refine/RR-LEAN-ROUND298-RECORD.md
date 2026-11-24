Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`docs/research/future-version/lean/refine/AspisRR298Segment.lean:15` is a model theorem:

```lean
theorem counted_next_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail, (eval H (countedSegment sample code nc pc D C j h (i+1))).1 =
      (eval H (countedSegment sample code nc pc D C j h i)).1 ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 ++ tail
```

`docs/research/future-version/lean/refine/AspisRR298Step.lean:15` is a model theorem:

```lean
theorem prodNK_next_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (i : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i + 1)
    (hi : (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i + 1 < k) :
    ∃ rest next,
      (eval H (prodNK tape C D fallback
        ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
         (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) verdicts)) = (rest, next) ∧
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))).1 =
        ((eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1 ++
         (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) ++ rest ∧
      (eval H (countedSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1))).2 = some next
```

`counted_next_prefix` establishes that the log through the selected verifier pass is a prefix of the next counted segment, by recursion on the campaign. Its `hi` hypothesis identifies the computed selected input. `prodNK_next_boundary` establishes that the adapter replays that exact prefix and emits the next segment and input; `hv` identifies the invocation index, `hi` identifies the computed input, and `hk` selects an existing next submission. These are structural execution conditions and do not constrain adversary inputs or queries. Neither result establishes the campaign invariant or source refinement.

Item (2′) reuses `selectedFreshScore_cut`. Item (3) stops at the induction establishing that actual KS campaign logs and verdict counts satisfy the boundary conditions; the cut-log, answer, submission and verdict correspondences remain open. Item (4), the pointwise fresh-failure comparison and split campaign premise and bound, remains open. The real program and any bit figure are out of scope. No premise or earlier theorem changed; `t` was not redefined.

X20 compile receipts and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. The first attempt did not launch Lean; the second had an unresolved proof goal, fixed in the successful attempt. Landing check exits 0.

Status: target not yet established.
