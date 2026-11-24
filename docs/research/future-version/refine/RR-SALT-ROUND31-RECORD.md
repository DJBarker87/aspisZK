# RR-SALT round 31

Proved: on `genR3S'`, every invocation lacks a completed-tree marker, and both arms of `MissingLabelSHA2` are empty for every tape, oracle, campaign, and decoder. The requested joint terminal-arm satisfier is impossible on every retry and pre-touch branch. The quantitative terminal bound, hidden-label bound, endpoint and size table remain open as non-vacuous results. This is a model finding; it does not establish a property of the real program.

Obligation note: this advances RR obligation 15 by identifying a missing model attachment needed before the real-shaped endpoint can be connected. It does not close that obligation or obligations 13 or 14.

The terminal arm requires `Round56.Semantic`, whose `Instance` requires a `treeBuilt` event. The stage instrumentation `stageSaves` produces only `commit` events; `chain_events` shows these are the entire private event list of a call. The campaign theorem carries that fact through all visits, including exhausted calls, all stopping attempts and arbitrary prior queries. Neither the adversary's queries nor its submission is restricted.

The requested satisfier is false on the present model. A corrected construction must instrument each completed stage with its actual `treeBuilt` marker and the event linkage needed by `LeafRead`, preserve the public execution and replay, and then prove the original terminal event is inhabited. Merely assuming a marker, or changing the terminal event, would not establish this. A bound using the current empty event would be vacuous. The next deliverable is the marker-bearing instrumented run and its joint satisfier; the stopped-cache transport, quantitative arm, hidden-label bound and four-point table follow only after that.

## Statements

All are model theorems in `lean/refine/AspisRRSalt31NoMarker.lean`. Their complete statements are:

```lean
theorem stage_no_marker (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (s : RoundSalt26.Stage) (id : CommitmentId) (t : Tree) (height e : Nat) (root : State) :
    SEvent.treeBuilt id t height e root ∉ RoundSalt26.saves D tape h m s

theorem chain_no_marker (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (k : Nat) (y : Yc) (id : CommitmentId) (t : Tree)
    (height e : Nat) (root : State) :
    SEvent.treeBuilt id t height e root ∉
      (eval K (RoundSalt28.chain D tape x h k y [])).2.privateRun.events

theorem campaign_no_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : Invocation SRun)
    (mem : v ∈ (run H (RoundSalt28.genR3S' D tape C dec)).2.2.2)
    (id : CommitmentId) (t : Tree) (height e : Nat) (root : State) :
    SEvent.treeBuilt id t height e root ∉ v.call.privateRun.events

theorem missing_absent {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ¬ Round64.MissingLabelSHA2 dec (run H (RoundSalt28.genR3S' D tape C dec))

```


`stage_no_marker` (line 16) covers an arbitrary stage. `chain_no_marker` (line 22) covers an initially empty instrumented call chain. `campaign_no_marker` (line 33) requires only membership of the invocation in the actual run; its remaining parameters are arbitrary. `missing_absent` (line 56) has no propositional hypotheses and excludes both the stored and terminal semantic arms. None is a source-to-model refinement or probability bound. No adversary restriction is assumed.

The focused X20 compile receipt is `RR-SALT-ROUND31-RECEIPTS.json`: exit 0, 0:01.86 wall, 4,791,992 KiB peak RSS, swap 0, cap 8 GiB, source revision and hash as recorded there. Each theorem's `#print axioms` reports `propext`, `Classical.choice`, and `Quot.sound`. Prior compiled dependencies were reused. The earlier unsuccessful focused attempts were replaced by the corrected source, not rerun unchanged.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
