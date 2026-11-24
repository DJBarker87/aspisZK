Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target for the campaign is not proved.

Round 246 delivers two generic model lemmas toward item 1. They do not establish the selected-submission FreshKS bound, a campaign bound, or a source refinement. No counterexample to the requested bounds is established. The real program and any bit figure are out of scope.

`AspisRR.Round246.earlier_segment_owns_charge` (`lean/refine/AspisRR246Count.lean:10`):

```lean
theorem earlier_segment_owns_charge {A E : Type} [DecidableEq A]
    (addr : E → A) (a : A) (pre earlier between current : List E)
    (fresh : a ∉ pre.map addr) (present : a ∈ earlier.map addr) :
    fcount addr a (pre.reverse.map addr) earlier = 1 ∧
    fcount addr a ((pre ++ earlier ++ between).reverse.map addr) current = 0
```

The hypotheses identify a first occurrence in the earlier segment. The lemma assigns that occurrence a count of one and the later segment a count of zero. It does not identify the segment as a verifier pass or establish a FreshKS inequality.

`AspisRR.Round246.fscore_ge_weight_of_mem` (`lean/refine/AspisRR246Count.lean:24`):

```lean
theorem fscore_ge_weight_of_mem {A E : Type} [DecidableEq A]
    (addr : E → A) (w : E → ℚ) (a : A) (c : ℚ)
    (hw : ∀ e, 0 ≤ w e) (L : List E) :
    ∀ seen : List A, a ∉ seen → a ∈ L.map addr →
      (∀ e ∈ L, addr e = a → c ≤ w e) → c ≤ fscore addr w seen L
```

The nonnegative weights and the lower bound for entries at the address are generic score conditions. The unseen and membership conditions identify the first occurrence in the segment. The lemma does not by itself sum charges across distinct starts or associate the result with `kScore`. Neither theorem restricts adversary submissions or queries.

Item 1 stops at instantiating these lemmas for the earlier verifier pass returned by `prover_first_paidK`, and connecting the decoded-start weight to `kScore` without charging a shared address twice. In particular, that theorem permits an earlier verifier first reader, so the earlier-pass accounting must be explicit. Item 2 was not attempted: the route-parametric campaign mass bound and its four requested comparisons remain open. The adaptive terminal transport and remaining END attachments also remain open. The route predicate and its mass have not been instantiated.

Focused X20 compile evidence and axiom audits are in `RR-LEAN-ROUND246-RECEIPTS.json`; the path list is `RR-LEAN-ROUND212-LEAN-PATH.txt`. The first attempt did not launch Lean because the executable was not found; the executable environment was corrected for the second attempt. Subsequent attempts used changed source. Imported evidence was reused. Raised limits: none.

Landing check exits 0.

Status: target not yet established.
