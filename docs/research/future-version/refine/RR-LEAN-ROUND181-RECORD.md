Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. Partial deliverable under the requested
fallback: (1) the original first-read and distinct-window budgets transported
to the product submeasure, and the terminal-boundary part of (2), including
the staged cache and the concrete full-guard reference certificate.
`Round179.InterleavedKernelTarget`, its numerical terminal consequence and
the END substitution remain open.

# Round 181

## Established claims

All new results are model theorems, not source-to-model refinements.
The complete statement, source location, scope and limits of every new
theorem and definition are in `RR-LEAN-ROUND181-STATEMENTS.md`.

1. **Product budgets.** `product_budgets`,
   `lean/refine/AspisRR181Budgets.lean:87`, transports the original total
   first-read Q budget and captured-suffix distinct-window W budget through
   `staged_phase_eval`, `blocks_eval`, `blocks_indicator_law` and
   `staged_interleaved_product`. Both chronological PartialFresh indicators
   remain in `productMean`. `product_budget_no_overshoot`, :105, proves
   that each overshoot has product submass exactly zero.
2. **Suffix budgets.** `product_suffix_budgets`,
   `lean/refine/AspisRR181SuffixBudgets.lean:55`, transports the suffix's
   first-read count from emptyTable as well as its distinct windows.
   `product_suffix_no_overshoot`, :72, gives zero product submass for either
   suffix-budget overshoot. An input installed by pre-sampling or read by
   the honest prefix is still counted once when the suffix tests it.
   Every verifier-origin read is included. The Q comparison is proved by
   finite address-support inclusion, without an issued-query budget.
3. **Concrete public background.** `terminal_background_agreement`,
   `lean/refine/AspisRR181Background.lean:157`, projects the actual complete
   two-call retained cache to the empty public cell and both complete
   semantic transcripts, outside the full guard. `publicBackground` has
   only the oracle and the two fixed roots as parameters. The classification
   is proved for both samplers, both complete trees and both opening pairs.
4. **Pre-sampled boundary.** `staged_safe_empty`,
   `lean/refine/AspisRR181Staged.lean:31`, proves that all initially
   installed salt and eligible-leaf cells are guarded. The derivation
   cells use the two seed tests; each installed leaf uses its actual
   salt-coordinate touch, with symbolic leaf membership. Consequently
   `staged_terminal_background_agreement`, :84, proves the same public
   projection with the original staged table and every honest read retained.
5. **Terminal reference.** `staged_terminal_reference_coverage`,
   `lean/refine/AspisRR181Terminal.lean:17`, constructs Round132's actual
   StoppedCoverage certificate from that concrete agreement for **every
   suffix program**. `staged_terminal_first_bad`, :35, gives the exact
   first-bad law at this boundary. `staged_terminal_clean_reference`, :62,
   dominates the original clean-window suffix score by the full-guard event
   on the public-background suffix. `clean_terminal_score_capture`, :90,
   identifies that score literally with Round179's cleanSuffixScore after
   capture. The Collision test is still on the complete prefix-plus-suffix
   log; the good-branch mass is never normalized.

The product inequalities in (1) and (2) are inequalities for the original
marked product submeasure. The zero-overshoot results concern that same
submeasure. They are not pointwise budget assertions for an independent
reference after removing the tree indicators.

The full guard is the union of eligible-label windows, the two per-call seed
tests, and salt/left-child touches in either honest tree. No seed or touch
event is put inside Collision. No extra numerical terminal term is added.
The original B=524284, S=2 and G=1048574 inventories are retained.

## Hypotheses and their discharge

| Theorem family | Hypotheses and justification |
| --- | --- |
| Phase and product budget instances | Injective salt vector, the original universal Q first-read budget, and the original universal W captured-suffix distinct-window budget. These are exactly the named InterleavedKernelTarget branch and budgets, with no strengthened premise. |
| Generic product ledger helpers | A pointwise ledger bound on the staged phase evaluation. The concrete phase-budget theorems discharge this helper premise from the original twoCallProgram budgets. |
| Concrete unstaged background and write classification | No hypotheses. Seeds, labels and the prefix oracle are arbitrary parameters. Root values are the actual evaluated values at that fixed prefix. |
| Staged background and terminal-reference theorems | Only injectivity of the salt vector, the same staged branch used by the target. No new law, independence assertion, reference budget or coverage assumption is a premise. |
| Generic cache_lookup and project_consistent_cache | Log consistency, public-log inclusion and the honest-write classification. The concrete application discharges these with eval_consistent, public_entries_in_pair and pair_write_classification. |
| Generic cache_safe_congr | Safe agreement of the initial tables. Its concrete application is staged_safe_empty; the honest write list is unchanged on both sides. |
| Generic leaf and address-support helpers | Membership in the symbolic tree's leaves, or inclusion of finite input supports. These are discharged by perfect_leaf_mem and List.map_append in the concrete uses. |
| Clean-score identity | No hypotheses. This is equality of the existing score at the captured view. |

No new proposition restricts submitted bytes or query addresses. Output
types and suffix programs are universally quantified. No earlier premise,
theorem, event definition or target Prop was changed. No counterexample to
InterleavedKernelTarget is claimed. No new external contract or trust axiom
is used.

## Exact stopping point

The terminal-boundary projection is proved at a **fixed evaluated prefix**.
In that statement K is still the completion of the staged table and the
roots are actualRoots seeds K. The public-background definition has no
private-coordinate parameter once K and the roots are fixed; their JOINT
LAW has not been factored independently of the sampled seeds, salts,
eligible labels and child coordinates.

What remains is an integrated equality or domination taking the averaged
`productMean` expression to an independent public-background/reference
experiment, retaining the original good indicator. It must carry the
product budget inequalities or zero-overshoot results to that reference.
Only then can `Round178.reference_first_three_term` or
`guarded_first_three_term` be applied with B=524284, S=2 and G=1048574.
No theorem here assumes that missing integrated transport.

Accordingly this round does not establish

```text
mass(chargedTerminal) <= W*524284/2^256 + Q*2/2^256 + Q*1048574/2^256.
```

It also does not substitute that inequality into
`Round170.RR_end_collision_partition`. Round180's terminal product
domination is reused as an existing result, not promoted to a numerical
bound. The next deliverable is the joint product-to-independent-reference
transport and its reference budgets, followed by the three-term kernel,
the every-suffix terminal estimate and the END substitution with only
`eps_outside` left.

## Validation and receipts

The initial source merge was `66d4670bcd7b3a204ccdc1846f18a9e6f795b07b`.
The later lead update was merged at
`f1effb1470628cc0f81e1ff5c8c4f4d7251aa179` before the final audit.
It changes no RR dependency used by this round.

`RR-LEAN-ROUND181-RECEIPTS.json` records all 15 focused attempts with exact
compile-time revisions and source hashes. The ordered search path is
`RR-LEAN-ROUND181-LEAN-PATH.txt`; SHA256
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.

| Module | Final attempt | exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `lean/refine/AspisRR181Budgets.lean` | `rr-r181-budgets-2` | 0 | 0:01.59 | 4498696 | 0 |
| `lean/refine/AspisRR181Background.lean` | `rr-r181-background-3` | 0 | 0:01.69 | 4506920 | 0 |
| `lean/refine/AspisRR181Staged.lean` | `rr-r181-staged-3` | 0 | 0:01.56 | 4494096 | 0 |
| `lean/refine/AspisRR181Terminal.lean` | `rr-r181-terminal-3` | 0 | 0:01.64 | 4499460 | 0 |
| `lean/refine/AspisRR181SuffixBudgets.lean` | `rr-r181-suffixbudgets-3` | 0 | 0:01.55 | 4493264 | 0 |
| `lean/refine/AspisRR181Audit.lean` | `rr-r181-audit-1` | 0 | 0:01.45 | 4481344 | 0 |

Each attempt used X20 with MemoryHigh 6442450944, MemoryMax 8589934592 and
MemorySwapMax 0, one capped scope at a time. HOLD was checked before every
launch. Raised limits: none. No attempt was killed by memory pressure.
The concrete suffix-inclusion elaboration reached the recursion limit; it
was replaced by the generic first_reads_append_right lemma, without raising
the limit. Other unsuccessful attempts were ordinary elaboration errors;
all attempts are retained in the receipts.

The final audit prints the axioms of all 27 new theorems. Every final result
uses only subsets of propext, Classical.choice and Quot.sound. Existing X20
objects and prior accepted receipts were reused; only changed modules and
one new final audit were compiled. No successful unchanged compile or full
regression was repeated. Disk space was checked before every commit,
including both merge commits, and every check exceeded 5 GiB.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
