Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved. The single-submission model bound remains the round 224 result.

# Round 230

Item 1 is partial. `genNK_entry_class_vis` extends the round 228 classification of the whole run by retaining the owning honest visit in the run's visit list, including its public input, history and call record. `prefix_call_visit` identifies the visit of a call block before a selected submission in the prefix visit list and gives its public input, call index and call record. Both are model theorems, not source refinements. Neither establishes binding, reuse, a first-read bound, or a probability bound. The full statements follow.

`AspisRR230Entry.lean:16`:

```lean
theorem genNK_entry_class_vis {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (a : Bytes) (u : State)
    (hl : (run H (genNK tape C D)).1[i]? = some (a, u)) :
    ∃ (bs : List KBlk),
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      (run H (genNK tape C D)).2.2.2 = bs.flatMap KBlk.vis ∧
      ((run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.adversary ∨
       ((run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier ∧
        ∃ (pre : List KBlk) (L : List (Bytes × State)) (inp : Input) (ok : Bool)
          (V : List (Bytes × State)) (post : List KBlk),
          bs = pre ++ KBlk.sub L inp ok V :: post ∧ plenK pre + L.length ≤ i ∧
          i < plenK pre + L.length + V.length ∧
          (V, ok) = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)) ∨
       ((run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler ∧ ¬ liveB a) ∨
       ((run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator ∧
        ∃ (w : Invocation SRun) (m : Nat), w ∈ (run H (genNK tape C D)).2.2.2 ∧
          w.publicInput = Round155.fixedPublic ∧ w.history.replies.length = m ∧
          w.call = callRecN tape H w.history m ∧ m < n ∧
          (LeafShape a ∨ NodeAddr (run H (genNK tape C D)).1 a ∨ ChalShape a ∨
           ∃ k', k' ≤ 71 ∧ Round77.ChainAt Round155.fixedPublic (run H (genNK tape C D)).1
             (Round163Core.indexedValue (saltsN tape w.history) (baseN m) H 18 0) Round87.payload k' i u)))
```

`AspisRR230PrefixVisit.lean:16`:

```lean
theorem prefix_call_visit (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (before between after : List KBlk)
    (S CL : List (Bytes × State)) (w : Invocation SRun)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (good : GoodK tape D H
      (before ++ KBlk.call S CL w :: (between ++ KBlk.sub L inp ok V :: after)) 0) :
    w ∈ (before ++ KBlk.call S CL w :: between).flatMap KBlk.vis ∧
    w.publicInput = Round155.fixedPublic ∧
    w.history.replies.length = (before.filter KBlk.isCall).length ∧
    w.call = callRecN tape H w.history (before.filter KBlk.isCall).length ∧
    CL = Round163Core.jointLog (saltsN tape w.history)
      (baseN (before.filter KBlk.isCall).length) 18 H Round155.fixedPublic
```

The entry hypothesis selects an existing log entry. The `GoodK` premise supplies the block invariant proved for `genNK` by `genNK_blocks`; the displayed decomposition selects a call before a submission. These hypotheses do not constrain the adversary's submitted values or queries. The other arguments are ordinary parameters.

Stopped in item 1 before proving table agreement for `genNK` visits and combining the selected-prefix visit, the selected forged rows and chain binding in `honest_read_forged_binding_vis`. The five-case `first_read_paid_or_reused` remains open, including the earlier-verifier charge. Item 2, `ProverFirstPaid` and FreshKS linked to `kScore_le` and `genNK_once_blocks`, is not delivered. Item 3, the sep campaign bound and its requested comparisons, is not delivered; no campaign bound is available to evaluate. Round 226's compiled `repeat_second_pass_first_read_verifier` is the existing counterexample to the four-case form; the corrected fifth case remains to be proved. No premise or earlier theorem was changed.

The focused X20 compiles and axiom audits are in `RR-LEAN-ROUND230-RECEIPTS.json`, with the ordered path list in `RR-LEAN-ROUND230-LEAN-PATH.txt`. Imported objects were reused. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
