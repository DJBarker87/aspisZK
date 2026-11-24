Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm campaign target is not proved.

Round 244 delivers the same-witness GoodK exposure, the five-case first-read composition, and a prefix paid corollary. These are model results; no source refinement or probability bound is established. Item (a) reuses round 241: the selected pass has zero count for an earlier verifier read; `kScore_le` bounds the pass charges. Item (b) reuses round 243's `ReusedK` and bridge; integration into a campaign freshness predicate remains open. Item (c) is delivered below. The paid corollary is a prefix-level result, not the existing single-submission `Round219.ProverFirstPaid` interface; its adaptation to the campaign mass argument is open.

The first failed attempt exited 127 before Lean started; the successful attempt used the X20 toolchain. The focused compiles and axiom audits are in `RR-LEAN-ROUND244-RECEIPTS.json`, using the committed `RR-LEAN-ROUND241-LEAN-PATH.txt`. Earlier compiled dependencies were reused. Raised limits: none.

Hypotheses are exactly those in the statements below. Block equalities select the actual accepted submission; log equalities and GoodK describe its execution. Membership and row-read hypotheses select the address being classified; table inclusion and decodability identify a decodable read; NodeInert is the existing route event; firstReads is the existing query budget. The paid corollary excludes the already charged reuse, collision and domain events. None restricts adversarial submissions or queries.

`prefix_honest_forged_binding_good` (`lean/refine/AspisRR244Binding.lean:15`), model theorem. Full statement:

```lean
theorem prefix_honest_forged_binding_good {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∀ (bs : List KBlk),
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log →
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig →
      (run H (genNK tape C D)).2.2.2 = bs.flatMap KBlk.vis →
      GoodK tape D H bs 0 →
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
        bs = pre ++ KBlk.sub L inp true V :: post →
        let before := pre.flatMap KBlk.log ++ L
        ∀ (i : Nat) (a : Bytes) (u : State), i < before.length →
        before[i]? = some (a,u) →
        (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator →
        ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
        AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
        FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
        ∀ (j : Nat) (u' : State),
        (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
          ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
        ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
          ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
            root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
            BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
            AspisRR.Round220.DomainPrefixAnswer (before ++ V))
```

`prefix_read_classified_good` (`lean/refine/AspisRR244First.lean:17`), model theorem. Full statement:

```lean
theorem prefix_read_classified_good {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (i : Nat) (a : Bytes) (u : State) (o : VisitTrace.Origin), i < before.length →
      before[i]? = some (a,u) →
      (run H (genNK tape C D)).2.2.1[i]? = some o →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      o = VisitTrace.Origin.adversary ∨ o = VisitTrace.Origin.verifier ∨
      ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
        ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
          root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
          BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
          AspisRR.Round220.DomainPrefixAnswer (before ++ V))
```

`prefix_first_read_classified_good` (`lean/refine/AspisRR244First.lean:59`), model theorem. Full statement:

```lean
theorem prefix_first_read_classified_good {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (a : Bytes), a ∈ before.map Prod.fst →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      ∃ (i : Nat) (u : State) (o : VisitTrace.Origin),
        before[i]? = some (a,u) ∧
        (run H (genNK tape C D)).2.2.1[i]? = some o ∧
        (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
        (o = VisitTrace.Origin.adversary ∨ o = VisitTrace.Origin.verifier ∨
          ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
            ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
              root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
              BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
              AspisRR.Round220.DomainPrefixAnswer (before ++ V)))
```

`first_read_paid_or_reusedK` (`lean/refine/AspisRR244Cases.lean:19`), model theorem. Full statement:

```lean
theorem first_read_paid_or_reusedK {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (a : Bytes), a ∈ before.map Prod.fst →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      ∃ (i : Nat) (u : State) (o : VisitTrace.Origin),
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
             Round227.fcount entAddr a
               (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
               (blockSeg (KBlk.sub L inp true V)) = 0) ∨
         Round243.ReusedK bs (pre.filter KBlk.isSub).length ∨
         BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
         AspisRR.Round220.DomainPrefixAnswer (before ++ V))
```

`prover_first_paidK` (`lean/refine/AspisRR244Paid.lean:15`), model theorem. Full statement:

```lean
theorem prover_first_paidK {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (a : Bytes), a ∈ before.map Prod.fst →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      ¬ Round243.ReusedK bs (pre.filter KBlk.isSub).length →
      ¬ BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) →
      ¬ AspisRR.Round220.DomainPrefixAnswer (before ++ V) →
      ∃ (i : Nat) (u : State) (o : VisitTrace.Origin),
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
             Round227.fcount entAddr a
               (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
               (blockSeg (KBlk.sub L inp true V)) = 0))
```

The binding theorem applies the existing prefix argument to an explicitly supplied valid block witness. The two classification theorems expose that witness and GoodK. The five-case theorem adds the selected-pass zero charge and ReusedK conversion. The paid corollary eliminates the three excluded events and retains the adversary or earlier-verifier origin. None establishes FreshKS, a campaign mass bound, or a real-program refinement.

Next: connect the paid corollary to a campaign freshness predicate and the marked first-read score, then establish the FreshKS pointwise and mass bounds and the sep campaign bound. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
