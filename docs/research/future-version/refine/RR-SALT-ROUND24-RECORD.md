# RR-SALT round 24: conditional provenance vacuity

Proved that, on an observation whose invocations all have empty private event lists, neither arm of `MissingLabelSHA2` can occur, including `TerminalArm`. The requested unconditional vacuity decision for genR3 remains open: the campaign-wide propagation from round 23's call-chain result has not compiled. These model lemmas advance RR obligation 15; they do not establish a source refinement or endpoint.

`AspisRR.RoundSalt24.missing_absent` (lean/refine/AspisRRSalt24Vacuity.lean:12):

```lean
theorem missing_absent (dec : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (empty : ∀ v ∈ z.2.2.2, v.call.privateRun.events = []) :
    ¬ Round64.MissingLabelSHA2 dec z
```

The only hypothesis is the displayed structural property of the observation's private events. It is not a restriction on adversary submissions or queries. Both arms require a `LeafRead` of a selected invocation, and an empty event list cannot supply one. This does not establish that genR3 satisfies the hypothesis.

`AspisRR.RoundSalt24.terminal_absent` (lean/refine/AspisRRSalt24Vacuity.lean:23):

```lean
theorem terminal_absent (dec : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (empty : ∀ v ∈ z.2.2.2, v.call.privateRun.events = []) :
    ¬ Round164.TerminalArm dec z
```

The hypothesis is the same structural property. This directly identifies a sufficient condition for the round 20 terminal event to be vacuous; its genR3 instance is not proved.

Stopped in item (1). The attempted campaign-wide bridge exhausted the elaborator heartbeat budget; it is not evidence of a counterexample. The next step is a symbolic bridge from `chain_private_events` through the campaign invocation decomposition, avoiding reduction of the concrete chain. No `genR3S`, observation equivalence, joint satisfier, new terminal bound, inventory, endpoint, or size table is established. No claim is made that the requested unconditional event is satisfiable or unsatisfiable.

The focused compile's revision, source hash, resource figures, axioms and ordered search path are in `RR-SALT-ROUND24-RECEIPTS.json`; unchanged dependency objects were reused. Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
