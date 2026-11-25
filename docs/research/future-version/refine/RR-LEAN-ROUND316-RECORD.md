Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; the terminal-arm target is not proved. The interleaved honest-read route mass through `NodeInert` / `mu_ev` has not been bounded, so its size and comparison with 0.152 per submission remain unestablished.

All results are model-level theorems, not source refinements. No hypothesis restricts submissions or queries. Except for the displayed premises, variables are universally quantified.

`lean/refine/AspisRR316Exhausted.lean:14`:

```lean
theorem originSegment_exhausted {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = none) :
    originEval H (originSegment sample code nc pc D C j h (i+1)) =
      originEval H (originSegment sample code nc pc D C j h i)
```

If a segment has no submission, moving the index forward preserves its evaluated marked trace and result. The premise is an evaluated result, not an adversary restriction.

`lean/refine/AspisRR316FirstCount.lean:16`:

```lean
theorem askCount_honest (xs : List (Bytes × State)) :
    askCount (xs.map (fun x => (false,x))) = 0
```

Honest-tagged reads contribute zero to the ask count.

`lean/refine/AspisRR316FirstCount.lean:22`:

```lean
theorem originSegment_first_ask_le {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    askCount (originEval H (originSegment sample code nc pc D C j h 0)).1 ≤
      askReads sample code nc pc D H C j h
```

The first marked segment has at most the total structural adversary read count.

`lean/refine/AspisRR316One.lean:16`:

```lean
theorem segmentAsks_one_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOrigins D (originProdNK tape C D fallback) 1 [] [])).2.2 ≤
      askReads (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D H C 0 Round168.Fixed.initial
```

For one split-campaign iteration, the segment ask count is at most the structural adversary read count, even when the underlying campaign has further submissions or post-submission reads.

`lean/refine/AspisRR316OneBudget.lean:11`:

```lean
theorem segmentAsks_one_budget {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK C D Q_H) (t : Fin n → State) (ht : Function.Injective t)
    (H : Bytes → State) :
    segmentAsks (AspisV8R19.MemoizedProgramLaw.eval H
      (campOrigins D (originProdNK (Round196.extTape t) C D fallback) 1 [] [])).2.2 ≤ Q_H
```

For one split-campaign iteration, the read-count budget bounds the segment ask count. The injectivity premise is part of the existing AdvBudgetNK quantification; budget constrains the number of adversary-origin reads.

The first budget attempt failed on a missing namespace import; the corrected source compiled. Compile receipts and axiom audits are in `RR-LEAN-ROUND276-RECEIPTS.json`. The fetched campaign branch supplies `AspisRRKSC5Final.single_pass_final`; this round does not compose it with the end theorem.

Remaining: telescope the count over every submission and account for the post-final suffix; derive the general budget bound; transport and bound the honest route; establish per-submission and summed freshness comparisons; compose `RR_end_NK` with the separated-node campaign theorem. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
