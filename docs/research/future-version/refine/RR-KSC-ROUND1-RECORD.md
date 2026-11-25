# RR-KSC round 1: chronological read split

Proved: a model-level trace-weight split and its first-hit mass lift. Open: the actual campaign's origin tagging, the route mass bound, the single-pass nodeC statement, its campaign transport, D4, and the requested numerical figure. Obligation advanced: the D4 campaign theorem, specifically separation of adversary ask reads from routed reads. These results do not establish the contract figure.

`AspisRR.RoundKSC1.split_weight` (`lean/refine/AspisRRKSC1Split.lean:29`) has the full statement:

```lean
theorem split_weight (T : Table Bytes State) (xs : List Tagged) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T (xs.map Prod.snd) ≤
      (askCount xs : ℚ) * capMax + routeWeight T xs
```

The Boolean tags are arbitrary and the table updates follow the original read order. `routeWeight` is the exact decoded first-read weight of all positions tagged false. This is a mathematical accounting result; it does not establish which reads are adversary asks, honest calls, or verifier reads. There are no hypotheses beyond its universally quantified inputs.

`AspisRR.RoundKSC1.hit_mass_split` (`lean/refine/AspisRRKSC1Mass.lean:21`) has the full statement:

```lean
theorem hit_mass_split (q : Program Bytes State (List Tagged × Bool)) (tags : TraceTags q) :
    lazyMean q emptyTable (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
      (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      lazyMean q emptyTable (fun v => (askCount v.2.1 : ℚ) * capMax) +
      lazyMean q emptyTable (fun v => routeWeight emptyTable v.2.1)
```

The only hypothesis `TraceTags q` requires, for every oracle, that the recorded tagged list projects to the actual complete trace. It is an execution correspondence condition, not a bound on queries or submissions. It does not certify the origin of any tag. The theorem is a general first-hit mass result, not the requested campaign theorem or a source refinement. A campaign construction and origin proof are still needed to identify true tags with ask positions, bound the false-tag contribution by verifier charge plus honest-read route mass, and add the separate collision terms. In particular, choosing all tags true would recover all-read charging, not the required interface.

Compared with round 9's `0.03 Q + 0.152 k + 0.1`, the required bound has an honest-read route mass and round 85's separate nodeC target-collision mass. Their sizes and combination with the existing collision term have not been derived here. Consequently no numerical size table or D4 conclusion is claimed. The requested figure remains conditional on lane (c)'s single-pass failure-or-collision result and on completion of this lane's split and transport. The lane (c) remote branch was not present when fetched after the first compile; no alignment is claimed.

The item-29 emission is the node-tag extraction at `6e52deafce8`, based on `c88da9f6fbd`; the lexical call-graph check is `c00a8de6d66`. Its explicit binary-node layout is `0x12 || left || 0xFF || right`; the call-graph observation is not a Lean proof. The measured public lengths are 1520 for transfer and 1524 for withdrawal. Fixtures and devnet deployment remain owed; this emission is not a pin of record. The real program and any bit figure are out of scope.

Focused compile receipts are in `RR-KSC-ROUND1-RECEIPTS.json`. The earlier overlays and their objects were reused. The first split attempt failed during elaboration; the source was corrected before the successful focused compile. No unchanged compile was repeated. The landing check exits 0.

Next: construct an origin-preserving campaign recording and prove its projection and ask-count properties, then bind the routed portion using the honest-read route and `nodeC_expected`. Align the exact `SinglePassNodeC` with lane (c), transport it through the generic campaign, and derive and audit the figure. The deployed-verifier refinement is paused. Status: target not yet established.
