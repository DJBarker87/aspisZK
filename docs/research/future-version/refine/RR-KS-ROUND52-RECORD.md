# RR-KS round 52

Proved the explicit nodeC trace of the comparison path constructed from an indexed cut. Open: showing the cut is the actual commitment cut, that its leaf and node inputs occur in the terminal log, applying terminal_auth to recover the committed values, word alignment, the failure-or-collision transport, and campaign_D4 and its figures. This model lemma advances the D4 campaign theorem obligation; it does not establish recovery or the campaign bound.

`AspisRR.RoundKS52.cutPath_trace`, `lean/refine/AspisRRKS52Trace.lean:19`, states, for every oracle H, height n, indexed layer and index i:

```lean
AspisRR.RoundKS23.trace (cutPath H n layer i) (layer i) H = cutInputs H n layer i
```

The right side enumerates the nodeC inputs obtained by recursively hashing adjacent cut states into parent layers. There are no hypotheses. This is a model theorem, not a source refinement or security theorem. The compile receipt, source hash, search path and axioms audit are in `RR-KS-ROUND52-RECEIPTS.json`; the earlier round 51 path construction is reused.

The comparison is scoped to the item-29 emission from source `c88da9f6fbd`, extraction `6e52deafce8`, and lexical call-graph check `c00a8de6d66`. The emission uses the 66-byte nodeC layout; the four-child node hash is absent from the emitted module. The call-graph check is not a Lean proof. Fixtures and the devnet deployment remain owed, so this is not a pin of record. The measured P is 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. The deployed-verifier refinement is paused until the campaign theorem is complete.

Next: connect the actual cut to the indexed layer and prove its inputs recorded, then apply round 40 terminal_auth. The own-read/total-read split remains required for campaign_D4: capMax applies only to adversary reads, with total reads in collision terms.

landing check exits 0

Status: target not yet established.
