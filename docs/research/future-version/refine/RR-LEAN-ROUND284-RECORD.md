# Round 284

Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round284.cached_result` (lean/refine/AspisRR284Cache.lean:17) is the model theorem
`∀ (T : I → Option A) (H : I → A), (∀ i a, T i = some a → H i = a) →
∀ p : Program I A O, (eval H (cached T p)).2 = (eval H p).2`.
The consistency hypothesis says cached answers equal the oracle; it is a structural replay premise,
not a restriction on submissions or queries. The result preserves the output, not the read log.

`AspisRR.Round284.address_cache_loses_repeated_read` (lean/refine/AspisRR284Cache.lean:32)
states `(eval (fun _ : Bool => true) (cached (fun _ : Bool => some true)
(.ask false (fun _ => .done ())))).1 ≠ (eval (fun _ : Bool => true)
(.ask false (fun _ => .done ()))).1`. It has no hypotheses. This model counterexample
shows that suppressing every query whose address occurs in the prior cache does not preserve
query multiplicity, even when answers are consistent. A corrected replay must consume the
previously recorded query occurrences in order and issue subsequent reads, including repeats.
This counterexample does not disprove an occurrence-aware replay or the requested prodNK.

The focused successful compile and both unsuccessful environment attempts are in
`RR-LEAN-ROUND276-RECEIPTS.json`. The first launch could not find Lean; the second used an
incompatible toolchain. The third used X20 and exits 0 with both axioms audits empty.

Item (2') remains the existing `selectedFreshScore_cut`. Item (3) is incomplete: the generic
answer equality is proved, but occurrence-aware replay, prodNK, and its campaign log,
submission and verdict correspondence are open. Item (4), the pointwise bound and split
campaign premise, is open. No source-to-model refinement is claimed. The real program and
any bit figure are out of scope. Landing check exits 0. Status: target not yet established.
