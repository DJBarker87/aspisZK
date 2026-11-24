Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 257 establishes the following pointwise model theorem in `lean/refine/AspisRR257RowUnion.lean:19`. It connects every eligible forged row answer in the chosen block decomposition to the union of paid first-reader addresses. It does not derive the forged row from an accepted redirect, establish a probability bound, or refine the real program. Full statement:

```lean
theorem forged_row_answer_union {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (hit : Bytes → State → Prop) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (a : Bytes) (T : Table Bytes State),
      (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u) →
      ¬ Round243.ReusedK bs (pre.filter KBlk.isSub).length →
      ¬ BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) →
      ¬ AspisRR.Round220.DomainPrefixAnswer (before ++ V) →
      indicator (hit a u) ≤
        ∑ x ∈ (Round255.paidAddresses ((run H (genNK tape C D)).1.zip
          (run H (genNK tape C D)).2.2.1)).toFinset, indicator (hit x (H x))
```

The quantifiers and premises describe an accepted submission block and a particular forged row witness: the table is supported in the selected log, decoding succeeds, the prefix is node-inert and within the first-read budget, and the reuse, collision and domain-prefix events are excluded. The hit predicate is arbitrary. These premises are witness and excluded-event conditions, not assumptions limiting the adversary's submissions or queries. The collision parameter is the existing initialization vector and the first-read limit is the existing query budget. The theorem applies the round 251 classification and round 256 union; consistent oracle answers identify the selected row answer with the first reader's answer. The `0` weights used internally only invoke nonnegativity for classification; the theorem does not bound `kScore` or a probability.

Item 1 remains partial: the accepted redirect to forged-row hit inclusion and extractor bank-abort allowance are still required. Next, connect the round 219 forged-start data and accepted checks on a selected `genNK` prefix to this row union, then derive the pointwise FreshKS bound. Item 2 remains open: the adaptive first-hit mass law and verifier-pass aggregation are not proved. Item 3 remains open because the mass bound is unavailable. The real program and any bit figure are out of scope.

The END missing-label target retains both the stored-window and terminal-preimage arms. The salt pre-sampling law does not by itself establish the general adaptive transport or stored-arm routing. Focused X20 receipts are in `RR-LEAN-ROUND257-RECEIPTS.json`; the ordered path is in `RR-LEAN-ROUND257-LEAN-PATH.txt`. The dependency objects were absent and were built from their committed source. The second failed row-union attempt repeated the same source after an ineffective edit. Landing check exits 0.

Status: target not yet established.
