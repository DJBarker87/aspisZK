Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR295Count.lean:15` proves the following model theorem:

```lean
theorem gameNK_subs_length {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    (run H (gameNK sample code nc pc D C j xs hs q h acc)).2.1.subs.length = acc.length + k
```

The remaining submission index is the exact number of outcome entries added, including for adaptive asks, calls and verdict continuations. All parameters are universally quantified; there are no proposition hypotheses. This is a model theorem, not a source refinement or campaign correspondence.

Item (2') reuses `selectedFreshScore_cut`. Item (3) remains open at the continuation-state correspondence, iteration into `prodNK : RoundKS2.Adv`, the prefix invariant, and cut-log, answer, submission and verdict correspondences. Item (4), the fresh-failure comparison and split campaign premise and bound, remains open. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

The X20 compile results and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. The first attempt did not launch Lean; the second had an unresolved proof goal, corrected in the third. Landing check exits 0.

Status: target not yet established.
