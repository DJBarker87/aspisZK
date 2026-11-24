Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 242 establishes a conditional model bridge, not a source refinement. Its full statement, at `lean/refine/AspisRR242Honest.lean:15`, is:

```lean
theorem honest_first_read_reused_conditional
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (good : GoodK tape D H (pre ++ KBlk.sub L inp true V :: post) 0)
    (root : State)
    (h0 : LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root)
    (w : Invocation SRun) (hw : w ∈ pre.flatMap KBlk.vis)
    (hr : root ∈ (Round47.drawn w.publicInput w.history w.call).roots)
    (T : Trace SRun (Outcome × Bool))
    (stored : (eval H (erase T)).2.1.forgery.stored = inp.stored)
    (visit : w ∈ (run H T).2.2.2) :
    RootSplit.Reused (Round47.own T) (eval H (erase T))
```

The good decomposition, root equation and visit/drawn premises identify the selected case from round 241. `stored` and `visit` are explicit structural attachment premises for an independently supplied outcome-shaped trace `T`. They assert that its output carries the selected stored bytes and its run includes the identified visit. They do not constrain submissions or queries; their derivation for a selected `genNK` submission is open. `genNK` returns `OutcomeK`, while `Round47.own` requires a trace returning `Outcome × Bool`. The bridge does not establish an adapter preserving the selected output and visits, and therefore does not discharge item (b). No counterexample to (b) was established.

Item (a) is the round-241 selected-count-zero result, reused with `kScore_le`; it does not assert that the earlier pass has count one. Stopped at (b): the conditional attachment is compiled, but the selected-campaign attachment is missing. The five-case composition (c), `ProverFirstPaid`, `FreshKS`, the sep campaign bound and the terminal-arm target remain open. The real program and any bit figure are out of scope.

The X20 attempts are recorded in `RR-LEAN-ROUND242-RECEIPTS.json`; the first did not launch Lean because the executable was unavailable in its environment. The second failed elaboration; the third compiled after the namespace correction. The successful axiom audit is in the receipt. Raised limits: none.

Landing check exits 0.

Status: target not yet established.
