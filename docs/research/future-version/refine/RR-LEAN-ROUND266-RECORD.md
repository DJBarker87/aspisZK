Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round266.selected_block_table_bank` (`lean/refine/AspisRR266Selected.lean:25`) is a pointwise model theorem. Its full statement is:

```lean
theorem selected_block_table_bank {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧ GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      let P := AspisRR.Round263.replay before inp
      ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (before.length+1111)
        ((before ++ V) ++ post.flatMap KBlk.log, ()) →
      failureMass (eval H (expE D P)) ≤
        indicator (GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
          (eval H (expE D P)).2.1.1 [] (rounds40 D P H (eval H (expE D P)))) + 1/(2:ℚ)^126 ∧
      (GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
          (eval H (expE D P)).2.1.1 [] (rounds40 D P H (eval H (expE D P))) →
       ∃ a, AspisRR.Round219.ForgedStartData D P H a ∧
        (∃ (j : Nat), (eval H (rowsR33 (pr D) inp.stored inp.proof 40 0
          ⟨inp.statement, []⟩)).1[j]? = some (a,H a)) ∧
        ∃ T : Table Bytes State, (∀ b z, T b = some z → (b,z) ∈ before ++ V) ∧
          AspisRows40.FinalStarts.decFinal a T ≠ none)
```

The theorem attaches an accepted canonical genNK block to its observed replay and gives the classifier row and decoder-table witness and the per-submission bank allowance. The parameters are an arbitrary campaign, tape, decoder and oracle. Its only conditional hypotheses are the selected block equality and collision exclusion shown above. It does not restrict adversary submissions or queries. The replay depends on the observed run and does not transport probability laws. This is not a source refinement or campaign probability bound.

The X20 attempts and axiom audits are in `RR-LEAN-ROUND266-RECEIPTS.json`; ordered search paths are in `RR-LEAN-ROUND266-LEAN-PATH.txt` and `RR-LEAN-ROUND266-LEAN-PATH-INITIAL.txt`. The successful audit lists propext, Classical.choice and Quot.sound. Imported results are reused. Landing check exits 0.

Item 1 remains partial: compose this canonical selected-block result with `forged_row_answer_union`, establish the required answer-hit predicate from the forged-start data, and then include the campaign win and excluded events. Item 2 remains open: prove the origin-weighted first-hit mass bound directly on genNK's lazy law and aggregate the excluded-event masses and symbolic route mass. Item 3 remains open because the campaign bound is unavailable. The real program and any bit figure are out of scope.

Status: target not yet established.
