Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. The original chronological program is
identified with explicit phases for every suffix and complete-view score.
The two trees have an exact in-place product law with their chronological
partial-fresh indicators. The clean-branch insertion of those indicators
and the independent public-reference factorization remain open.
The every-adversary terminal mass bound and its substitution into
`RR_end_collision_partition` are not claimed.

This is one partial transport deliverable. All results are authored model
theorems, not emitted-code refinements. Earlier theorem statements, premises,
events and files are unchanged, apart from the requested running-record
append. Complete statements and individual source lines are in
[RR-LEAN-ROUND179-STATEMENTS.md](RR-LEAN-ROUND179-STATEMENTS.md).

## Established

1. **Retained-table transport.** In AspisRR179Cached.lean,
   `cached_program_eval` reconstructs the full original view at every
   completion of an initially installed table. `cached_program_law_at`
   and `cached_program_law` prove its lazy law, preserving subsequent
   repeated reads. `cached_eval_transport` derives equality of lazy
   expectations from complete-view equality at every completion. The
   address carrier is Bytes; no finite address-domain premise is added.

2. **Original phase order, with an arbitrary suffix.** In
   AspisRR179Phases.lean, `actual_pair_phased_eval` identifies the original
   two-call program's complete log and output with the sampler 0, tree 0,
   semantic phase 0, openings 0, sampler 1, tree 1, semantic phase 1,
   openings 1, suffix sequence. `staged_tree_eval` and
   `staged_openings_eval` identify the fixed salt-stage addresses with
   the actual addresses. `staged_phase_eval` proves equality with
   `Round174.twoCallProgram`, and `staged_phase_law` transports every
   full-view score at the staged table.

   The quantifier is
   `post : Reply → Reply → Program Bytes State O`, for every O.
   There is no condition on submitted bytes, issued addresses, responses,
   or outputs. The suffix can contain the probe and terminal verifier.
   Both public empty-address sampler occurrences and all semantic and
   opening reads remain in the log. The score may retain any original
   good-event indicator; no mass is normalized.

3. **Sequential product law at the actual chronological caches.**
   In AspisRR179Interleave.lean, `extends_reads` proves that a consistent
   public read phase preserves installed cells; `extends_partial` proves
   the analogous fact on the renewed-tree branch. `tree_at_cache`
   replaces a tree at its current cache. `interleaved_tree_product`
   allows an arbitrary oracle program between the two trees and an
   arbitrary terminal program. `prefix_interleaved_tree_product`
   additionally retains the preceding sampler.

   AspisRR179Product.lean specializes this to the concrete samplers,
   semantic programs and opening replays:
   `staged_interleaved_product` proves
   `chronologicalMean coins salt labels post score =
   productMean coins salt labels post score`.
   The middle block is semantic 0, openings 0, sampler 1; the final block
   is semantic 1, openings 1, the suffix. Every intervening table is
   reconstructed by chronological cache writes. Only the tree draws
   become explicit finite product coordinates. Both partial-fresh
   indicators remain on both sides.

## Exact stopping point

The preceding equality still has an oracle computation between the two
finite tree means. Its public/background cache has not been projected to a
reference independent of the hidden salts, eligible labels and child
coordinates. Round178's isolated pair-tree freshness theorem does not alone
insert the two guards at the caches containing the intervening public phases.

AspisRR179Obstacle.lean compiles two explicit **open target definitions**:

- `CleanPhaseJoin O iv Q`: under the original first-read budget, for every
  suffix, the full-log Collision-excluded suffix-window score equals the
  chronological mean with both in-place partial-fresh indicators.
- `InterleavedKernelTarget O iv W Q`: for every suffix and its named
  first-read and distinct-window budgets, the original staged, coin-averaged,
  Collision-excluded suffix-window score is bounded by
  `W*524284/2^256 + Q*2/2^256 + Q*1048574/2^256`.
  The noninjective salt branch contributes zero.

These definitions are statements to prove, not theorem hypotheses.
No theorem assumes or consumes them. They compile as Props, without a proof
of either proposition. Their score retains the original full-log Collision
exclusion and tests the captured suffix's actual issued log. The nonnegative
score lemma is proved; it establishes no transport or probability bound.

Consequently item (1), interpreted as the complete original off-Collision
transport to an independent reference, is **not complete**. The terminal arm
of item (2) and the END substitution are also not complete. This round does
not infer the missing independence from equality of views or from root
regrouping. No counterexample to the requested terminal bound is claimed.

The next deliverable is to prove the concrete chronological clean join,
erase the private cache outside the seed/touch/window stopping set while
factoring the two public semantic caches, and attach the resulting reference
ledgers to `Round178.guarded_first_three_term`. Then transfer the original
chargedTerminal event and instantiate `RR_end_collision_partition`.

Accounting retained: B=524284, S=2 and G=1048574 from the accepted earlier
censuses. Seed and touch guesses remain separate linear terms; neither is
asserted inside Collision. No fourth terminal term, birthday allowance,
adversary restriction or new END premise has been introduced.

## Hypotheses and scope

| Family | Hypotheses and justification |
| --- | --- |
| Retained-table congruence | Ordinary installed/current/remainder tables, extension and agreement outside initially installed cells. The final transport takes pointwise equality at every completion; its phase instance is proved by staged_phase_eval. |
| Generic sequential products | Finite State answers, installed-table extension and absence of installed parent addresses. These describe honest cache data. Current extensions are propagated through actual read logs. The staged no-parent instance is Round178.staged_no_parents. |
| Partial-fresh branches | Event indicators retained on both sides of the identities. Their insertion from the original Collision exclusion is explicitly open. They are not a premise restricting a suffix. |
| Concrete staged views | Injective salt vector, exactly the existing eligible pre-sampling branch. Tree and opening address identifications use the accepted staged-table lemmas. No oracle answer independence is assumed. |
| Suffix and score | Arbitrary public suffix program, arbitrary output type and complete-view score. No submitted-byte, query-address or result proposition. |
| Open targets | Named quantitative first-read and window budgets. No theorem in the round assumes either open target or uses it to obtain an END result. |

## Validation

Evidence:
[RR-LEAN-ROUND179-RECEIPTS.json](RR-LEAN-ROUND179-RECEIPTS.json),
[RR-LEAN-ROUND179-LEAN-PATH.txt](RR-LEAN-ROUND179-LEAN-PATH.txt).
Each receipt records the exact source hash and revision, attempt, exit,
wall time, peak RSS, swap, cap, axiom output and ordered path list.

| Final module | Successful attempt | Exit |
| --- | --- | --- |
| AspisRR179Interleave.lean | rr-r179-interleave-3 | 0 |
| AspisRR179Cached.lean | rr-r179-cached-2 | 0 |
| AspisRR179Phases.lean | rr-r179-phases-13 | 0 |
| AspisRR179Product.lean | rr-r179-product-1 | 0 |
| AspisRR179Obstacle.lean | rr-r179-obstacle-1 | 0 |
| AspisRR179Audit.lean | rr-r179-audit-1 | 0 |

The focused files preceded the dependent product and obstacle. The final
23-declaration audit exits 0. Every successful final-source compile uses X20,
an 8 GiB cap and zero swap. The axiom outputs contain only propext,
Classical.choice and Quot.sound, or subsets. Successful final compiles take
1.52–1.70 seconds and remain below 4.3 GiB peak RSS. Earlier compiled
dependency objects and their accepted evidence are reused. No successful
unchanged compile or package-wide replay was run.

Failed attempts have their own hashes and receipts. Initial failures were
name resolution, typeclass arguments and a rewrite selecting the wrong side.
The concrete phase congruence then reached kernel recursion limits.
Two unsuccessful versions used declaration-local recursion allowances for
the phase-view congruence; they reached Lean's process memory limit.
The replacement is `phase_view_join`, a symbolic list/view theorem applied
to separately proved evaluation equalities, with named symbolic tree-value
conversion. This compiles at the default limits. No larger memory cap was
used. Raised limits in the final sources: none.

The required reviews and consumer interfaces were read. The lead branch was
merged before compilation. Every commit, including the merge, was preceded
by a free-space check above 5 GiB.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
