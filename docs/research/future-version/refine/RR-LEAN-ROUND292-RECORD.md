Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 292 proves these model-level statements in `lean/refine/AspisRR292Segment.lean`:

```lean
theorem ask_replay {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (a : Bytes) (f : State → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let rest := gameNK sample code nc pc D (f (H a)) j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ acc
    eval H (Round285.replay [(a,H a)]
      (erase (gameNK sample code nc pc D (.ask a f) j xs hs q h acc))) =
      ((run H rest).1, (run H rest).2.1)
```

```lean
theorem call_replay {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (f : Reply → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let P := eval H (sample j (nc j))
    let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩
    let c := eval H (code (pc j) P.2 hx)
    let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
      hx.replies ++ [c.2.reply]⟩
    let rest := gameNK sample code nc pc D (f c.2.reply) (j+1) (P.2::xs) (P.2::hs) q h' acc
    eval H (Round285.replay (P.1 ++ c.1)
      (erase (gameNK sample code nc pc D (.call f) j xs hs q h acc))) =
      ((run H rest).1, (run H rest).2.1)
```

`ask_replay` (line 17) consumes exactly one recorded ask occurrence and preserves the remainder's reads and outcome. `call_replay` (line 40) consumes the ordered sampler and honest-call reads and preserves the continuation's reads and outcome. All parameters are universally quantified; neither theorem has proposition hypotheses or constrains submissions or queries. They are model results, not source-to-model refinements. The replay lists in these statements are the actual oracle-evaluated reads; these results do not construct the executable segment or establish its campaign correspondence.

Item (2') reuses `selectedFreshScore_cut` from round 281. Item (3) remains open at assembling the executable per-submission segment and `prodNK : RoundKS2.Adv`, with its prefix invariant and cut-log, answer, submission and verdict correspondences. Item (4), the pointwise fresh-failure comparison and split campaign premise and bound, remains open. No premise or earlier theorem was changed; `t` was not redefined. The real program and any bit figure are out of scope.

The X20 compile results and axiom outputs are in `RR-LEAN-ROUND276-RECEIPTS.json`. Landing check exits 0.

Status: target not yet established.
