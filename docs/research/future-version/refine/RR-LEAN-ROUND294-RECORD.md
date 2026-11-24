Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 294 proves the following model-level statements on the interleaved campaign. These are not source refinements.

`AspisRR294Boundary.lean:15`:

```lean
theorem firstSegment_verifier_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) (inp : Input)
    (hi : (eval H (firstSegment sample code nc pc C j h)).2 = some inp) :
    ∃ tail, (run H (gameNK sample code nc pc D C j xs hs q h acc)).1 =
      (eval H (firstSegment sample code nc pc C j h)).1 ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 ++ tail
```

`AspisRR294Submission.lean:15`:

```lean
theorem gameNK_subs_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    ∃ tail, (run H (gameNK sample code nc pc D C j xs hs q h acc)).2.1.subs = acc ++ tail
```

`AspisRR294Submission.lean:40`:

```lean
theorem firstSegment_submission {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) (inp : Input)
    (hi : (eval H (firstSegment sample code nc pc C j h)).2 = some inp) :
    ∃ tail, (run H (gameNK sample code nc pc D C j xs hs q h acc)).2.1.subs =
      acc ++ (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2) :: tail
```

`firstSegment_verifier_prefix` identifies the first segment's reads and its input's verifier reads as consecutive at the front of the full run. `firstSegment_submission` identifies the same input and verifier verdict as the next outcome entry. Their `hi` hypothesis identifies the evaluated segment output; it is a structural equality, and `firstSegment_present` supplies such an input when the submission index is positive. `gameNK_subs_prefix` shows the outcome preserves its initial submission accumulator and has no proposition hypothesis. All other parameters are universally quantified. These statements do not identify the continuation state or construct the campaign prover.

Item (2') reuses `selectedFreshScore_cut`. Item (3) remains open at continuation-state correspondence, iteration into `prodNK : RoundKS2.Adv`, the prefix invariant, and the cut-log, answer, submission and verdict correspondences. Item (4), the fresh-failure comparison and split campaign premise and bound, remains open. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

The X20 compile results and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
