Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 293 defines `firstSegment` by recursion on `CampNK` in `lean/refine/AspisRR293Segment.lean`. It executes asks and honest calls, retaining ordered reads and updated history, and stops at the first submission before its verifier pass. It returns an optional input; it is not yet `RoundKS2.Adv`.

The following model-level statements are proved:

```lean
theorem firstSegment_submit {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) {n k : Nat} (P : Program Bytes State Input)
    (f : Bool → CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    eval H (firstSegment sample code nc pc (.submit P f) j h) =
      ((eval H P).1, some (eval H P).2)
```

```lean
theorem firstSegment_present {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) {n k : Nat} (C : CampNK n k)
    (j : Nat) (h : History) (H : Bytes → State) (hk : 0 < k) :
    ∃ i, (eval H (firstSegment sample code nc pc C j h)).2 = some i
```

```lean
theorem firstSegment_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    ∃ tail, (run H (gameNK sample code nc pc D C j xs hs q h acc)).1 =
      (eval H (firstSegment sample code nc pc C j h)).1 ++ tail
```

`firstSegment_submit` (line 35) identifies the reads and input at a submit constructor. `firstSegment_present` (line 45) shows that positive submission count ensures an input; `hk` is the structural index condition, not a restriction on submitted inputs or queries. `firstSegment_prefix` (line 64) shows that segment reads are a prefix of the full game log. The other parameters are universally quantified; the other statements have no proposition hypotheses. These are model results, not source refinements. The prefix result alone does not identify the submission or verifier boundary in the full run.

Item (2') reuses `selectedFreshScore_cut` from round 281. Item (3) remains open at identifying the segment output and exact boundary with the full run, constructing `prodNK : RoundKS2.Adv` with occurrence-aware replay, and proving the prefix invariant and cut-log, answer, submission and verdict correspondences. Item (4), the fresh-failure comparison and split campaign premise and bound, remains open. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

The X20 compile results and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
