Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved.

## Round 251

Item 1: `AspisRR.Round251.forged_start_charged_once` in `lean/refine/AspisRR251Charge.lean:17` combines the paid prefix and selected-pass fresh cases for one block witness, and carries the accepted row's chained `RowRead` witness. The first occurrence in the aligned whole log is exhibited with its weight bounded by `kScore`, a count of one at the first entry and zero later. The prefix case retains the adversary/earlier-verifier classification and zero selected-block count. The selected-pass case has verifier origin and its weight in the score. The first-entry witness and the classified least reader are not explicitly equated in the new statement; round 249 proves least-index uniqueness and uses it for the prefix weight. The theorem does not establish a probability bound or a source refinement. Full statement:

```lean
theorem forged_start_charged_once {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (wA wV : ℚ) (hA : 0 ≤ wA) (hV : 0 ≤ wV) :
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
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      ¬ Round243.ReusedK bs (pre.filter KBlk.isSub).length →
      ¬ BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) →
      ¬ AspisRR.Round220.DomainPrefixAnswer (before ++ V) →
      ∃ root : State,
      LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
      RowRead inp.statement (before ++ V) root (PL D inp.stored H inp.statement inp.proof)
        (before.length + j) a u' ∧
      (∃ first e later, (run H (genNK tape C D)).1.zip
          (run H (genNK tape C D)).2.2.1 = first ++ e :: later ∧
        entAddr e = a ∧ a ∉ first.map entAddr ∧
        wK wA wV e ≤ kScore wA wV
          ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) ∧
        fcount entAddr a (first.reverse.map entAddr) [e] = 1 ∧
        fcount entAddr a ((first ++ [e]).reverse.map entAddr) later = 0) ∧
      ((∃ (i : Nat) (u : State) (o : VisitTrace.Origin),
        before[i]? = some (a,u) ∧
        (run H (genNK tape C D)).2.2.1[i]? = some o ∧
        (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
        (o = VisitTrace.Origin.adversary ∨
         (o = VisitTrace.Origin.verifier ∧
           ∃ (prior between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
             pre = prior ++ KBlk.sub L' inp' ok' V' :: between ∧
             plenK prior + L'.length ≤ i ∧ i < plenK prior + L'.length + V'.length ∧
             (V', ok') = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp') ∧
             a ∈ (pre.flatMap KBlk.log).map Prod.fst ∧
             fcount entAddr a (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
               (blockSeg (KBlk.sub L inp true V)) = 0)) ∧
        wK wA wV ((a,u),o) ≤ kScore wA wV
          ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1)) ∨
      (a ∉ before.map Prod.fst ∧ ∃ (i : Nat) (u : State),
        (before ++ V)[i]? = some (a,u) ∧
        (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier ∧
        (∀ j, j < i → ∀ v, (before ++ V)[j]? ≠ some (a,v)) ∧
        wV ≤ kScore wA wV ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1)))
```

The hypotheses are nonnegative weights; an accepted selected block; a table whose entries belong to the prefix plus verifier pass; decodability; `NodeInert`; a first-read budget; an actual row read; and exclusion of `ReusedK`, collision and domain-prefix events. These select an event and a case, not a restriction on submitted or queried inputs. The block equations and `GoodK` are conclusions. The row witness is derived from the accepted verifier on this same block witness, using the construction underlying round 229.

Item 2 is open. The inclusion of campaign win in an address-deduplicated hit event, integration over adaptive oracle answers, the `kScore_le` mass bound, and the requested four comparisons with symbolic route mass have not been proved. Round 250's repeated-address count is not a counterexample to the full probability inequality. The exact relation between the displayed first-entry witness and each classified reader should be made explicit before aggregation. `salt_log_law` pre-samples distinct salt-derivation addresses on END; it does not supply the full adaptive hidden-label transport, the all-eligible-answer coordinate attachment, or the stored-arm issued-input routing. Those remain open, as do the END and real-source attachments.

Focused X20 evidence: `RR-LEAN-ROUND251-RECEIPTS.json`, with ordered path list `RR-LEAN-ROUND212-LEAN-PATH.txt`. The round 250 object was emitted for the dependent import. Other imports and their earlier receipts are reused. The last two development attempts failed elaboration; the source was changed after each. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
