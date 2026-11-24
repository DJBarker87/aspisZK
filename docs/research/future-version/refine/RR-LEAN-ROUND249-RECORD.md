Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved.

## Round 249

Item 1 is partial. The least-index identification is proved and the pre-pass case of `prover_first_paidK` is linked to the first-reader weight in `kScore`. These are model theorems, not source refinements. The full statements are:

`least_index_unique` (`lean/refine/AspisRR249First.lean:17`):

```lean
theorem least_index_unique {A E : Type} (addr : E → A) (xs : List E)
    (i j : Nat) (e f : E) (a : A)
    (hi : xs[i]? = some e) (hj : xs[j]? = some f)
    (ei : addr e = a) (fj : addr f = a)
    (mini : ∀ m, m < i → ∀ x, xs[m]? = some x → addr x ≠ a)
    (minj : ∀ m, m < j → ∀ x, xs[m]? = some x → addr x ≠ a) : i = j
```

`genNK_indexed_first_charge` (`lean/refine/AspisRR249First.lean:29`):

```lean
theorem genNK_indexed_first_charge {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (a : Bytes) (i : Nat) (e : Ent)
    (read : ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[i]? = some e)
    (address : entAddr e = a)
    (least : ∀ j, j < i → ∀ f,
      ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[j]? = some f → entAddr f ≠ a) :
    wK wA wV e ≤ kScore wA wV
      ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1)
```

`genNK_prefix_first_charge` (`lean/refine/AspisRR249First.lean:58`):

```lean
theorem genNK_prefix_first_charge {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (before rest : List (Bytes × State))
    (hprefix : (run H (genNK tape C D)).1 = before ++ rest)
    (a : Bytes) (i : Nat) (u : State) (o : VisitTrace.Origin)
    (read : before[i]? = some (a,u))
    (origin : (run H (genNK tape C D)).2.2.1[i]? = some o)
    (least : ∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) :
    wK wA wV ((a,u),o) ≤ kScore wA wV
      ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1)
```

`forged_start_prefix_charged` (`lean/refine/AspisRR249First.lean:88`):

```lean
theorem forged_start_prefix_charged {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (wA wV : ℚ) (hA : 0 ≤ wA) (hV : 0 ≤ wV) :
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
               (blockSeg (KBlk.sub L inp true V)) = 0)) ∧
        wK wA wV ((a,u),o) ≤ kScore wA wV
          ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1)
```

`least_index_unique` identifies two least indices of the same address. `genNK_indexed_first_charge` identifies the first entry from round 248 with an indexed first reader. `genNK_prefix_first_charge` transports a least read of a prefix to the aligned campaign score. `forged_start_prefix_charged` applies this to the same block witness and reader from `prover_first_paidK`, preserving the adversary or earlier-verifier alternative and the zero count in the selected block. The address must already occur before the selected pass; the case first read inside that pass is not covered. The last result bounds one reader's weight by the whole score; it does not by itself bound a sum of submission hits.

The hypotheses of `least_index_unique` are two reads with equal address and no earlier matching reads. The indexed and prefix theorems require nonnegative weights, an identified read and its least-index property; the prefix theorem also requires the stated log decomposition and aligned origin. The last theorem has the exact hypotheses displayed above: a selected accepted block, prefix membership, table containment and decodability, `NodeInert`, first-read budget, a row read, and exclusions of `ReusedK`, collision and domain-prefix answer. These select an event and do not constrain the adversary's submissions or queries. No new limit is raised.

Item 2 is not delivered. The required selected-pass fresh case and a pointwise submission-to-score aggregation remain unproved. In particular, several submissions can refer to one address, while `kScore` charges it once, so a sum of per-submission hit masses needs a justified ownership or deduplication argument. No counterexample to the requested campaign mass inequality was compiled, and no claim that it is false is made. The four requested comparisons and a bound with symbolic route mass are not derived. `FreshSaltInventory` and `salt_log_law` provide the salt presampling law on the END experiment; an adaptive terminal transport is still required.

The focused X20 compile and axiom audits, and emission of the missing round 248 dependency object, are in `RR-LEAN-ROUND249-RECEIPTS.json`; the ordered path is `RR-LEAN-ROUND212-LEAN-PATH.txt`. Earlier dependencies were reused. Failed development attempts were followed by source or missing-artifact changes. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
