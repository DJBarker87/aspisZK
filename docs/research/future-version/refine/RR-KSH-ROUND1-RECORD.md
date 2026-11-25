Interim, hash-work form, NOT the contract (D4) figure: proved a nodeC classifier-hit mass bound. The nodeC verifier-read count, single-pass failure-or-collision theorem, campaign success bound, collision accounting and requested figures remain open. This advances the D4 campaign theorem; it does not establish that obligation.

Interim, hash-work form, NOT the contract (D4) figure: `AspisRR.RoundKSH1.nodeC_hit_work` in `lean/refine/AspisRRKSH1Hit.lean:18` is a model theorem. For every decoder `D`, adversary `A`, and natural numbers `k`, `Q`, if for every oracle `H`, `advReads D (decision separatedNode) A H k [] [] ≤ Q`, then

```
lazyMean (camp D (decision separatedNode) A k [] []) emptyTable
  (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
    (classifier40 AspisOneTx.decodePairS) emptyTable v.1))
  ≤ (Q : ℚ) / 2^100 + (k : ℚ) * verifierCharge40
```

Interim, hash-work form, NOT the contract (D4) figure: the sole hypothesis is the permitted query-count budget. `advReads` can include reads other than adversary ASK positions; this result does not supply the required ASK/honest-read split. The proof combines `AspisRR.RoundKS16.nodeC_hit_mass` with `AspisNumeric.capMax_le_tight`. It bounds the classifier-hit event, not campaign success, and does not establish an attack-work ratio.

Interim, hash-work form, NOT the contract (D4) figure: the old-decision theorem `AspisRec40.CallBudgetAspis.verifier_issued` gives 1111 issued reads, comprising 136 transcript reads and 975 terminal reads; the corresponding bound for `decision separatedNode` has not been established here. The requested `SinglePassNodeC` statement was unavailable in the parallel lane at this revision; no replacement hypothesis is asserted. Lane RR-KSP must supply that exact statement and proof before campaign composition. Existing campaign accounting includes a collision term and per-submission scan term; neither is discharged by this hit-mass result.

Interim, hash-work form, NOT the contract (D4) figure: results concern the node-tag emission at `6e52deafce8`, based on `c88da9f6fbd`; the lexical call-graph check at `c00a8de6d66` reports the 66-byte node layout and no emitted four-child node hash. It is not a Lean proof. Public-input lengths are 1520 for transfer and 1524 for withdrawal. Fixtures and devnet deployment remain outstanding; this emission is not yet a pin of record. The real program and any bit figure are out of scope.

Interim, hash-work form, NOT the contract (D4) figure: the successful X20 compile, source hash, path-list hash, resource limits and axiom audit are in `RR-KSH-ROUND1-RECEIPTS.json`. Landing check exits 0. Next: prove the all-input 1111 bound for the parameterised nodeC decision, then compose the exact RR-KSP single-pass statement and collision/scan bounds into the campaign result and figures. Target not yet established.
