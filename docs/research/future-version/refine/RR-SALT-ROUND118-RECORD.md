# RR-SALT round 118: adaptive first-read window kernel

Proved a generic adaptive first-read window bound. The one-call unrouted-event mass, its attachment, hidden-label-query mass, terminal bound, RR_end_R3 and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model kernel advances RR obligation 15 toward obligation 13; neither is closed.

`AspisRR.RoundSalt118.window_density` (AspisRRSalt118Adaptive.lean:28) has the full statement:

```lean
(choose : Bytes → Table Bytes State → Bytes)
(address : Bytes) (table : Table Bytes State) :
  mean (fun answer : State => indicator (WindowBad choose address table answer)) ≤
    (((choose address table).length - 31 : Nat) : ℚ) / (2 : ℚ)^256
```

There are no hypotheses. `WindowBad choose address table answer` means the chosen string supplies the answer as a label. This is a counting lemma for a fixed address and table.

`AspisRR.RoundSalt118.adaptive_first_read_windows` (AspisRRSalt118Adaptive.lean:46) has the full statement:

```lean
{O : Type} (Q W : Nat)
(p : Program Bytes State O) (choose : Bytes → Table Bytes State → Bytes)
(budget : ∀ H : Bytes → State, firstReads emptyTable (eval H p).1 ≤ Q)
(width : ∀ a t, (choose a t).length - 31 ≤ W) :
  lazyMean p emptyTable
    (fun v => indicator (hitsBad (WindowBad choose) emptyTable v.1)) ≤
      (Q : ℚ) * W / (2 : ℚ)^256
```

The first-read budget counts queries; the width condition bounds candidate windows. The candidate can depend on the next address and the complete prior table. The theorem does not constrain submitted or queried values. It applies to first-read answers that match a candidate selected before that answer, and is a model theorem, not a source refinement. Neither the actual stored output's availability at that point nor inclusion of `Unrouted` in this hit event is proved. Stored bytes may depend on later oracle answers; pre-sampling alone does not establish the necessary causal transport. No new game premise is claimed to hold on the one-call game.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. Distinct-seed collisions still require their birthday charge. The round 107 kernel-memory failure was not rerun; round 108's outer-campaign characteristic equality is the replacement.

Stopped at the actual-game causal attachment: identify a candidate available before each relevant first read or charge an appropriate prior-address exposure, prove the inclusion without restricting the adversary, and verify every new structural premise on the one-call game. Then bound hidden-label queries and terminal mass, charge seed collisions, and assemble the endpoint and size table. The focused clean X20 compile and axioms audit are in RR-SALT-ROUND118-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
