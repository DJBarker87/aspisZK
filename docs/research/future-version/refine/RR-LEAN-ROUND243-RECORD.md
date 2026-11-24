Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`ReusedK` at `lean/refine/AspisRR243Honest.lean:14` is a model event indexed by the count of prior submission blocks. It parses the selected submission's stored bytes and asks whether any of its three committed roots is among roots drawn by a prior visit. It imposes no condition on submitted or queried bytes.

The model theorem at `lean/refine/AspisRR243Honest.lean:24` is:

```lean
theorem honest_first_read_reusedK
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (good : GoodK tape D H (pre ++ KBlk.sub L inp true V :: post) 0)
    (root : State)
    (h0 : LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root)
    (w : Invocation SRun) (hw : w ∈ pre.flatMap KBlk.vis)
    (hr : root ∈ (Round47.drawn w.publicInput w.history w.call).roots) :
    ReusedK (pre ++ KBlk.sub L inp true V :: post) (pre.filter KBlk.isSub).length
```

The hypotheses `good`, `h0`, `hw`, and `hr` are the existing selected accepted block, forged-root equation, prior visit, and drawn-root premises of round 241. The theorem converts them to `ReusedK`; it does not prove a probability bound, source refinement, or the freshness predicate.

Item (a) is reused from round 241: the selected pass has zero count for a verifier-origin earlier read; `kScore_le` supplies the bound. Item (b) is partial: the event and bridge compile, but its integration into a freshness predicate remains. Item (c) is open: `prefix_first_read_classified` returns a block witness without exposing `GoodK` for that same witness, while the reuse and verifier bridges require it. A proof must expose or reconstruct that fact without constraining the adversary; no counterexample has been established. `ProverFirstPaid`, `FreshKS` for genNK, the sep campaign bound and terminal-arm target remain open. The real program and any bit figure are out of scope.

The focused X20 attempts and axiom audit are in `RR-LEAN-ROUND243-RECEIPTS.json`; the first failed on a namespace typo and the changed source compiled on the second. Raised limits: none.

Landing check exits 0.

Status: target not yet established.
