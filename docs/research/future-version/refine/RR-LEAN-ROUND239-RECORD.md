Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved.

## Round 239

Item 1 is partial. `AspisRR.Round239.first_read_with_origin` in `lean/refine/AspisRR239First.lean:13` is a generic model lemma. Its full statement is:

```lean
theorem first_read_with_origin {A S O : Type} (log : List (A × S)) (orig : List O)
    (hlen : log.length = orig.length) (a : A) (hmem : a ∈ log.map Prod.fst) :
    ∃ (i : Nat) (u : S) (o : O),
      log[i]? = some (a, u) ∧ orig[i]? = some o ∧
      ∀ j, j < i → ∀ v, log[j]? ≠ some (a, v)
```

The only hypotheses are equal log and origin lengths and membership of the address in the log. The former ensures the origin exists at the read index; the latter identifies an address to extract. Neither restricts an adversary. The theorem gives the least index and its origin for any aligned finite log. It does not connect the extracted index to a selected `genNK` prefix or prove a charge, reuse, probability bound, or source refinement.

Stopped within item 1: instantiate the extraction on `before ++ V` and connect the witness to `prefix_read_classified`, the earlier verifier pass and its first-read charge, and the honest-root witness and `Reused`. Then compose the five-case theorem. Item 2, `ProverFirstPaid` and FreshKS bounded by `kScore`, and item 3, the campaign bound with symbolic route mass, remain open. The terminal-arm adaptive transport and other END attachments remain open. No proposition restricting adversary submissions or queries was added.

The X20 compile attempts and axiom audits are in `RR-LEAN-ROUND239-RECEIPTS.json`; the ordered path is `RR-LEAN-ROUND239-LEAN-PATH.txt`. Earlier dependencies were reused. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
