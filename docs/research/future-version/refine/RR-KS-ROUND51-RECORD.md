# RR-KS round 51

Proved a model lemma constructing a nodeC path from a complete indexed layer and
showing its fold reaches the root computed by successive parent layers. The
connection to the actual transcript cut, inclusion in the terminal log, and
recovery of committed values remain open. The terminal arm of the failure-or-
collision transport and the campaign theorem remain open.

Obligation: this is a partial construction toward the D4 campaign theorem.

`AspisRR.RoundKS51.cutPath_root` at
`docs/research/future-version/lean/refine/AspisRRKS51Cut.lean:25` states:

```lean
(H : Bytes → State) (n : Nat) (layer : Nat → State) (i : Nat) :
  fold (cutPath H n layer i) (layer i) H = cutRoot H n layer i
```

There are no hypotheses. The layer is an arbitrary mathematical function; no
relation to the campaign cut is asserted. This is a model theorem, not a
source-to-model refinement or a recovery theorem. The path has the requested
binary slots and uses the nodeC grammar. No adversary submission or query is
constrained.

Next prove the actual cut's nodeC layer and its parent preimages are recorded
in the full terminal log, then identify its root with the commitment and apply
round 40's `terminal_auth`. The recovered values must then be aligned with
words and transported to the single-pass failure-or-collision statement, with
separate masses, before the campaign theorem. In that theorem only adversary
reads Z are charged at capMax; total reads Q enter collision terms. The campaign
figure remains unproved. The deployed-verifier refinement is paused. The real
program and any bit figure are out of scope.

The relevant candidate is the node-tag emission at extraction commit
`6e52deafce8`, from source `c88da9f6fbd`; its node4 call-graph check at
`c00a8de6d66` is lexical, not a Lean theorem. Fixtures and devnet deployment
remain owed for this emission as a pin of record. Measured P is 1520 for
transfer and 1524 for withdrawal.

The successful focused compile and its axioms output are recorded in
`RR-KS-ROUND51-RECEIPTS.json`; dependency objects were reused. Landing check
exits 0.
