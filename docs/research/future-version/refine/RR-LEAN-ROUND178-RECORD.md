Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. Item (1) and the terminal-continuation
tree portion of item (2) are proved. Item (3), the complete original-campaign
public/background factorization, stops item (4). No every-adversary terminal
mass bound or new one-eps `RR_end_collision_partition` instance is claimed.

This is one partial composition deliverable. Earlier sources, theorem
statements, premises, events and the consumer are unchanged. All new results
are authored model theorems, not emitted-code refinements or a release result.
Full statements and individual source lines are in
[RR-LEAN-ROUND178-STATEMENTS.md](RR-LEAN-ROUND178-STATEMENTS.md).

1. **First-read kernels.** `distinct_test` preserves any address-based hit
   after retaining one test per distinct issued address. `distinct_length`
   identifies its length with `firstReads emptyTable log`. Consequently
   `fixed_first_touch` and `reference_first_touch` prove the seed and touch
   kernels with that count. `fixed_first_windows` and
   `reference_first_windows` use the weighted window count of distinct
   inputs. `distinctW_le_issuedW` proves that the existing work ledger still
   bounds this smaller count; `distinctW_first_read_cap` additionally gives
   `firstReads emptyTable log * (L-31)` under the stated input-width bound.
   `reference_first_three_term` and `guarded_first_three_term` combine the
   kernels into `W*B/2^256 + Q*S/2^256 + Q*G/2^256`, retaining the good
   indicator on the actual side. The selectors may overlap. No independence
   between inventories and no issued-query budget is required.

   Before: round177's kernel assumes the issued log length is at most Q.
   After: the new theorem assumes its first-read count from the original
   empty table is at most Q. It bounds exactly the same hit event and uses
   the same alphabet, arbitrary program and complete-view score.
   `suffix_relative_count_counterexample` records the distinction from a
   miss count started at the suffix's already populated table: a cached
   address still tests a candidate once. END's original empty-table count
   includes it. No requested END statement is refuted by this diagnostic.

2. **Partially installed trees.** `partial_fresh_law` retains initially
   installed answers and draws independently at the other syntactic reads,
   with the partial-fresh indicator on both sides, without normalization.
   `PartialTree.product_law` and `two_tree_law` specialize this to exact tree
   logs and roots. An installed leaf's sample carrier is Unit, so no new
   answer is drawn there; an uninstalled leaf and each internal cell have
   a State coordinate. The indicator excludes aliases at the remaining
   writes, including between the trees.

   `staged_no_parents` discharges the honest table's no-installed-parent
   condition using the 138/514/65 frame widths. `campaign_pair_nodup`
   derives distinctness of BOTH original height-18 tree logs together from
   END's original Collision exclusion. `staged_pair_partial_fresh` proves
   the corrected indicator at the actual eligible-label table, resolving
   round177's all-reads-fresh mismatch.

   `staged_leaf_address`, `staged_fixed_leaf`, `staged_fixed_program` and
   `staged_pair_eval` identify all actual leaf addresses and the complete
   two-tree log with one fixed program after salt sampling, on the injective
   salt branch. This includes the four opened leaves, which remain in the
   lazy remainder, as well as the installed eligible leaves.
   `fixed_pair_product` is the partially pre-sampled two-tree law at these
   fixed addresses. `fixed_pair_clean` derives its indicator from the
   original END clean branch. `fixed_pair_terminal_product` carries the
   law through an arbitrary terminal continuation, preserving the honest
   cache, roots and complete issued logs in its score. It supplies no
   premise about the continuation's submitted bytes, addresses or outputs.

   The salt first stage and eligible-label second stage remain the exact
   adaptive pre-sampling law of round174, whose noninjective salt branch is
   zero for chargedTerminal. No new birthday allowance is introduced.
   The new tree law describes the isolated two-tree block and a continuation;
   its application to the original interleaved phases is the gap below.

3. **Root regrouping and deduplication; background still open.**
   `RootFactor.roots_first` explicitly permutes the two public-root
   coordinates ahead of all non-root tree samples. The score, including
   any good indicator, is preserved. It is not a uniform posterior law
   conditioned on no Collision.

   `deduplicated_G` proves **G = 1,048,574 distinct tree addresses** off
   Collision. Replayed openings add no address. There are **524,288
   distinct salt-derivation addresses**, proved by
   `deduplicated_derivations`; repeated occurrences are not extra entries.
   `seedIndex_surjective`, `deduplicated_S` and `seed_tests_grouped`
   identify their seed tests with **S = 2 per-call seed coordinates**.
   S counts grouped candidate tests, not derivation addresses or distinct
   numerical seed values. Each query supplies the same decoded candidate
   to all positions of a call. The earlier B = 524,284 eligible-label
   census remains unchanged.

   **Exact stopping point:** the original law runs sampler 0, tree 0,
   semantic/opening phases 0, sampler 1, tree 1, semantic/opening phases 1,
   then the continuation. The compiled terminal product runs the two tree
   blocks together. There is no new equality or domination here joining the
   former sequence to the latter while retaining the public empty cell,
   both semantic caches, opening hits, the original chargedTerminal
   predicate, and the reference's first-read/window budgets. In particular,
   the reference base and continuation have not been proved independent
   of the salt, eligible-label and child coordinates for that whole
   experiment. Root-coordinate permutation and first-read deduplication do
   not prove this missing phase/cache transport. No theorem hypothesis is
   introduced to assume it.

4. **Not reached.** The every-adversary terminal bound on END and its
   substitution into `RR_end_collision_partition` remain open because of
   item (3). The next concrete deliverable is that unnormalized background
   and retained-cache phase transport, followed by applying
   `guarded_first_three_term` with the existing END ledgers. Outside remains
   the one intended external eps only after this substitution is proved.

Hypotheses and their justification:

| Family | Hypotheses retained or discharged |
| --- | --- |
| Fixed first-read estimates | Ordinary log, finite State vector, selectors and decoders; no behavior premise. |
| Reference and guarded kernels | A fixed reference program/base, the named quantitative first-read and window budgets; the guarded version classifies honest retained write addresses and keeps an arbitrary good predicate in the score. These budgets and reference independence are not asserted attached to the original campaign. |
| Window ledger comparison | No additional premise; the optional Q-times-width comparison uses the explicitly stated input-width bound. |
| Generic partial law | Finite nonempty answers, decidable address equality, and current table extending installed table. PartialFresh is a retained event indicator, not an assumed distribution. |
| Generic tree law | Installed table has no parent address. The staged instance proves this; no new campaign premise is added. |
| Cache and tree separation helpers | Honest ReadLog, key distinctness, initial misses, frame widths, leaf separation and local hash injectivity as stated. The campaign proves the needed instances from its original execution and Collision exclusion. |
| Actual staged address/program identities | Injective salt vector, precisely the existing pre-sampling good branch. The salts remain oracle answers at the derivation addresses, not a supplied uniformity hypothesis. |
| Campaign clean and G census | Original END Collision exclusion with its original Q and budget; no adversary restriction. |
| S census and seed grouping | Finite per-call seed coordinates and the original fixed seed decoder; no injectivity of seed values is assumed. |
| Terminal continuation and root permutation | Arbitrary continuation and score, preserving all caches/indicators. No probability bound, terminal transport certificate or submission/query shape is assumed. |

Validation evidence is in
[RR-LEAN-ROUND178-RECEIPTS.json](RR-LEAN-ROUND178-RECEIPTS.json), with the
committed ordered path list
[RR-LEAN-ROUND178-LEAN-PATH.txt](RR-LEAN-ROUND178-LEAN-PATH.txt).
The successful focused attempts on the final sources are:

| Module | Attempt |
| --- | --- |
| AspisRR178Campaign.lean | rr-r178-campaign-5 |
| AspisRR178Census.lean | rr-r178-census-2 |
| AspisRR178Clean.lean | rr-r178-clean-1 |
| AspisRR178FirstBound.lean | rr-r178-bound-1 |
| AspisRR178FirstReads.lean | rr-r178-first-1 |
| AspisRR178FixedTrees.lean | rr-r178-fixed-1 |
| AspisRR178Partial.lean | rr-r178-partial-3 |
| AspisRR178TerminalProduct.lean | rr-r178-terminal-4 |
| AspisRR178Trees.lean | rr-r178-trees-8 |
The frozen 41-declaration audit, AspisRR178Audit.lean, exits 0 in attempt
rr-r178-audit-1. All ten final-source modules have clean X20 receipts.
Each focused successful compile
uses X20, an 8 GiB cap, zero swap and the accepted three axioms or subsets.
Failed attempts retain their separate source hashes, exits and axiom outputs.
The unsuccessful dependent tree attempt preceded completion of the newly
produced partial-law object; that dependency was then built. Three attempts
reached the default heartbeat limit while elaborating concrete tree terms;
they were replaced by symbolic opacity and named identities. Raised limits:
none. No successful source compile was rerun unchanged and no package-wide
replay was used. Unchanged dependency objects and earlier evidence are reused.

The required lead reviews and consumer interfaces were read. The lead branch
was already current at the initial merge. Every commit was preceded by a
free-space check above 5 GiB. All historical files are retained, with only the
requested append to the running obligation record.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
