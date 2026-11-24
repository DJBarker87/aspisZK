Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

## Round 252

Item 1: `AspisRR.Round252.classified_reader_eq_first` in `lean/refine/AspisRR252Link.lean:15` identifies the aligned log's first-entry witness with a classified least reader, both at the index and at the entry. The prefix can be either the pre-pass prefix or that prefix followed by the selected verifier pass. Combined with the respective branches of `Round251.forged_start_charged_once`, this identifies the score witness with the classified reader. This is a model lemma, not source refinement or a probability bound. Full statement:

```lean
theorem classified_reader_eq_first {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (before rest : List (Bytes × State))
    (hp : (run H (genNK tape C D)).1 = before ++ rest)
    (a : Bytes) (i : Nat) (u : State) (o : VisitTrace.Origin)
    (read : before[i]? = some (a,u))
    (origin : (run H (genNK tape C D)).2.2.1[i]? = some o)
    (least : ∀ j, j < i → ∀ v, before[j]? ≠ some (a,v))
    (first later : List Ent) (e : Ent)
    (split : (run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1 =
      first ++ e :: later)
    (address : entAddr e = a) (fresh : a ∉ first.map entAddr) :
    i = first.length ∧ e = ((a,u),o)
```

Its hypotheses assert the run's prefix decomposition, the reader and its origin at the same index, absence of the address at earlier prefix positions, and the first-entry decomposition and freshness. These are witness properties supplied by the prior results, not restrictions on submissions or queries. The theorem is a reusable link; it does not itself restate the full Round 251 theorem.

Item 2: `AspisRR.Round252.repeated_hit_sum_exceeds_address_charge` in `lean/refine/AspisRR252Link.lean` proves the following abstract counting counterexample:

```lean
theorem repeated_hit_sum_exceeds_address_charge :
    ([1, 1] : List ℚ).sum > fscore (fun x : Nat => x) (fun _ => (1 : ℚ)) [] [0, 0]
```

It has no hypotheses. Two submission-indexed unit hit contributions for the same address exceed its one first-address charge. This illustrates the multiplicity obstruction; it is not a constructed counterexample to the complete genNK probability inequality. The corrected route is an address-deduplicated campaign union, followed by a justified adaptive hit bound. The actual event inclusion, adaptive integration, numerical campaign inequality and four requested comparisons remain open. A deterministic score bound alone does not establish the conditional hit probabilities.

`Round160.salt_log_law` pre-samples distinct fixed salt addresses on END. It does not establish the adaptive hidden-label coordinate attachment, the stored-arm routing, or the terminal-arm transport. MissingTarget and AverageMissingTarget remain unproved here. Outstanding obligations 1–8, 10–12 and 14–15 remain as previously recorded; for 9 and 13, address-level event inclusion, FreshKS mass integration and the campaign bound remain. The real program and any bit figure are out of scope.

Focused X20 compiles are recorded in `RR-LEAN-ROUND252-RECEIPTS.json`; prior dependencies and their evidence are reused. Raised limits: none.

Landing check exits 0.

Status: target not yet established.
