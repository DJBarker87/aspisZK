Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 291 proves the following model-level submit-constructor case in `lean/refine/AspisRR291Segment.lean:18`:

```lean
theorem submit_segment {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (P : Program Bytes State Input) (f : Bool → CampNK n k) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (acc : List (Input × Bool))
    (H : Bytes → State) :
    ∃ tail, (run H (gameNK sample code nc pc D (.submit P f) j xs hs q h acc)).1 =
      (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 ++ tail ∧
      (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).2 =
        ((eval H P).2, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).2) 
```

The theorem shows that the KS single-pass program's reads form the initial segment of `gameNK` when its current constructor is `submit`, and that the KS program returns that program's input and verifier verdict. Its universally quantified campaign, oracle, programs and execution state are unrestricted; there are no proposition hypotheses. This is not a source-to-model refinement. The existential tail is not identified with an executable continuation in the theorem statement.

Item (2') reuses `selectedFreshScore_cut` from round 281. Item (3) stops at the direct `submit` case: the recursive `ask` and honest-call cases, executable segment at arbitrary submission, `prodNK : RoundKS2.Adv`, and prefix, log, answer, submission and verdict correspondences remain open. Item (4), the pointwise fresh-failure comparison and split campaign premise and bound, remains open. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

The X20 compile results and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
