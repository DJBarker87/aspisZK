Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target for a campaign is not proved. The single-submission model bound remains the round 224 result.

# Round 231

Item 1 is partial. Table agreement is proved for all `genNK` visits, and the visit's honest root is drawn. The prefix result identifies the call's visit before the selected submission and shows that visit draws its root. These are model theorems, not source refinements. They do not establish binding, reuse, first-read charging, or a probability bound. Full statements:

`AspisRR231Visits.lean:15`:

```lean
theorem vagree_subRun {Tape O : Type} (H : Bytes → State)
    (P : Program Bytes State Input) (h : History) (q : Nat)
    (agree : TableAgrees H h.table) (k : Input × History × Nat → Trace Tape O)
    (tail : ∀ i hh qq, TableAgrees H hh.table → VAgree H (k (i, hh, qq))) :
    VAgree H (seq (subRun P h q) k)
```

`AspisRR231Visits.lean:25`:

```lean
theorem vagree_gameNK {Seed Tape : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) (agree : TableAgrees H h.table) :
    VAgree H (gameNK sample code nc pc D C j xs hs q h acc)
```

`AspisRR231Visits.lean:52`:

```lean
theorem genNK_visit_agree {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run H (genNK tape C D)).2.2.2) : TableAgrees H v.history.table
```

`AspisRR231Visits.lean:60`:

```lean
theorem genNK_visit_root_drawn {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run H (genNK tape C D)).2.2.2)
    (hx : v.publicInput = Round155.fixedPublic)
    (hc : v.call = callRecN tape H v.history v.history.replies.length) :
    Round163Core.indexedValue (saltsN tape v.history) (baseN v.history.replies.length) H 18 0 ∈
      (Round47.drawn v.publicInput v.history v.call).roots
```

`AspisRR231Visits.lean:70`:

```lean
theorem prefix_call_root_drawn {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).2.2.2 = bs.flatMap KBlk.vis ∧
      ∀ (before between after : List KBlk) (S CL : List (Bytes × State))
        (w : Invocation SRun) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = before ++ KBlk.call S CL w :: (between ++ KBlk.sub L inp ok V :: after) →
        w ∈ (before ++ KBlk.call S CL w :: between).flatMap KBlk.vis ∧
        Round163Core.indexedValue (saltsN tape w.history)
          (baseN w.history.replies.length) H 18 0 ∈
          (Round47.drawn w.publicInput w.history w.call).roots
```

The arguments to `vagree_subRun` and `vagree_gameNK` include table agreement as an induction invariant and continuation agreement in the former. `genNK_visit_agree` requires only membership of an actual visit. `genNK_visit_root_drawn` additionally identifies its public input and call record. `prefix_call_root_drawn` uses a block equality to select a call preceding a submission; the `GoodK` invariant and visit membership follow from `genNK_blocks`. These selections do not restrict submitted inputs or queries. All other arguments are ordinary parameters.

Stopped in item 1 before the selected-prefix `honest_read_forged_binding_vis` port. The five-case `first_read_paid_or_reused` remains open; round 226's `repeat_second_pass_first_read_verifier` supplies the existing counterexample to the four-case form. Item 2 (`ProverFirstPaid` and FreshKS linked to `kScore_le` and `genNK_once_blocks`) and item 3 (the sep campaign bound and its requested comparisons) are not delivered. No campaign bound is available to evaluate. No earlier theorem or premise was changed.

The X20 compiles and axiom audits are in `RR-LEAN-ROUND231-RECEIPTS.json`; the ordered path list is `RR-LEAN-ROUND231-LEAN-PATH.txt`. Imports were reused. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
