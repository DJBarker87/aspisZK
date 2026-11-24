Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target for a campaign is not proved.

## Round 241: partial

`lean/refine/AspisRR241Verifier.lean:17` is a model theorem, not a source refinement. Full statement:

```lean
theorem verifier_first_read_charged (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (good : GoodK tape D H (pre ++ KBlk.sub L inp ok V :: post) 0)
    (i : Nat) (a : Bytes) (u : State)
    (hi : i < (pre.flatMap KBlk.log ++ L).length)
    (read : (pre.flatMap KBlk.log ++ L)[i]? = some (a,u))
    (origin : ((pre ++ [KBlk.sub L inp ok V]).flatMap KBlk.orig)[i]? =
      some VisitTrace.Origin.verifier) :
    ∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
      pre = before ++ KBlk.sub L' inp' ok' V' :: between ∧
      plenK before + L'.length ≤ i ∧ i < plenK before + L'.length + V'.length ∧
      (V', ok') = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp') ∧
      a ∈ (pre.flatMap KBlk.log).map Prod.fst ∧
      Round227.fcount entAddr a
        (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
        (blockSeg (KBlk.sub L inp ok V)) = 0
```

`lean/refine/AspisRR241Honest.lean:16` is a model theorem, not a source refinement. Full statement:

```lean
theorem selected_drawn_root_committed (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (good : GoodK tape D H (pre ++ KBlk.sub L inp true V :: post) 0)
    (root : State)
    (h0 : LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root)
    (w : Invocation SRun) (hw : w ∈ pre.flatMap KBlk.vis)
    (hr : root ∈ (Round47.drawn w.publicInput w.history w.call).roots) :
    (∃ p, AspisOneTx.parseSummed inp.stored = some p ∧
      OraclePortBatchDraft.committedRoot p 0 = root) ∧
      ∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
        root ∈ (Round47.drawn w.publicInput w.history w.call).roots
```

`verifier_first_read_charged` identifies the earlier verifier pass and shows zero first-read count for the selected block. Its name does not establish that the earlier pass has charge one: the least-read premise and the corresponding count are not yet incorporated. Its premises are the good block decomposition, the indexed read and verifier origin, and the index bound; these select the execution case and do not restrict adversary inputs.

`selected_drawn_root_committed` proves the parser half of reuse: a drawn root equal to the first root of the selected accepted submission is committed by its parsed bytes. Its premises are the good block decomposition, root equality, and an earlier visit drawing that root. They identify the selected execution case, not a global restriction on submissions. The theorem does not construct a selected-submission `RootSplit.Reused` run.

Stopped inside (a), before proving the earlier pass's count is one; (b) has only the committed-root half. The five-case composition (c), `ProverFirstPaid`, FreshKS, and the sep campaign bound remain open. No counterexample to the requested claims was established. Earlier model and experiment transport obligations remain open. No premise constrains adversary submissions or queries.

The focused X20 compiles, including two failed elaboration attempts, are recorded in `RR-LEAN-ROUND241-RECEIPTS.json`, with the ordered path in `RR-LEAN-ROUND241-LEAN-PATH.txt`. The score dependency was rebuilt from its committed source; other imports were reused. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
