Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target for a campaign of submissions is not proved. The single-submission model bound remains established by round 224.

## Round 229

Item 1 is partial: the accepted forged rows are chained on the prefix ending at each selected submission pass. The theorem is `AspisRR.Round229.genNK_forged_rows_chained_PL` in `lean/refine/AspisRR229Prefix.lean:17`. It is a model theorem, not a source refinement. The selected block equality identifies a submission in the block decomposition; acceptance is the `true` verdict in that block. It does not constrain submissions or queries. Full statement:

```lean
theorem genNK_forged_rows_chained_PL {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L : List (Bytes × State)) (inp : Input)
        (V : List (Bytes × State)),
        bs = pre ++ KBlk.sub L inp true V :: post →
        let before := pre.flatMap KBlk.log ++ L
        let rows := (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
          ⟨inp.statement, []⟩)).1
        ∃ (root : State) (T : List (Bytes × State)),
          V = rows ++ T ∧
          LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
          (∀ i, i < 40 → ∀ m,
            LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof i) = .payload m →
            PL D inp.stored H inp.statement inp.proof i = m.val) ∧
          ∀ i a u, i < rows.length → (before ++ V)[before.length + i]? = some (a,u) →
            RowRead inp.statement (before ++ V) root (PL D inp.stored H inp.statement inp.proof)
              (before.length + i) a u
```

The theorem preserves the root, payload and row-read clauses of the earlier result on `before ++ V`, where `before` includes all earlier blocks and the current submitted program's reads. It does not classify honest reads or establish reuse, first-read charging, a probability bound, or the real-program attachment.

Stopped immediately before the port of `honest_read_forged_binding_vis`. The five-case `first_read_paid_or_reused` remains open; the earlier-verifier case is required by the compiled round 226 `repeat_second_pass_first_read_verifier`. Item 2 (`ProverFirstPaid`, FreshKS, and its connection to `kScore_le` and `genNK_once_blocks`) and item 3 (the sep campaign bound and its requested figures) are not delivered. No campaign bound is available from this theorem.

The only hypotheses are the theorem's ordinary parameters and the selected accepted block equality; the latter selects the case being analyzed and is not a campaign restriction. No extra limit was raised. The focused X20 compile and its axiom audit are recorded in `RR-LEAN-ROUND229-RECEIPTS.json`, with the ordered path list in `RR-LEAN-ROUND229-LEAN-PATH.txt`. Imported evidence is reused.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
