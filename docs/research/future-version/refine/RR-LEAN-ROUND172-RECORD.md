Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
**The terminal-arm target for every END adversary is NOT proved.**

Partial delivery: (1) is proved for the restated cache-aware frontier class. For (2), every actual campaign reread is a cache hit, the honest tree satisfies the salt/internal-child guard grammar, and the two opening replays create no logical writes. Complete terminal-arm campaign membership is still open. The eligible unshown-leaf census in (3) and the terminal-event domination and END substitution in (4) are not established. The terminal-arm part of (2) is therefore only a fragment, not a completed fallback target.

All new results are MODEL theorems. No earlier Lean file, theorem, event, adversary or premise is changed. Full statements, module context and source lines for every theorem appear in [RR-LEAN-ROUND172-STATEMENTS.md](RR-LEAN-ROUND172-STATEMENTS.md). This round makes no claim about the emitted implementation.

## Logical cells and the exact transport

`logicalReads t p` transforms any finite adaptive query program. On a hit it uses the existing answer and reconstructs that read in its output; it creates no oracle node. On a miss it asks once, installs the answer, and continues. Its output is the COMPLETE original view, including every repeated issued input and the final output. The transform does not change the original experiment or delete queries from its observation.

`logical_reads_law` proves, for every complete-view score,

```text
lazyMean p t score
  = renewalMean (logicalReads t p) (fun r => score r.2).
```

Thus independent draws occur only at logical first writes. `logical_reads_fresh` proves freshness of the transformed program's oracle log. `ReadLog` is the chronological hit discipline on the original log: a read is either uncached or returns the existing answer. `eval_read_log` derives it for EVERY program evaluated against the completed initial table. It is not an assumption on adversarial queries.

`logicalWrites` retains first writes and skips hits. `logical_writes_cache` proves exact equality of the final caches, `logical_writes_fresh` proves freshness of this retained list, and `logical_writes_nodup` proves distinctness of its keys. `put_hit` supplies the table identity used in these proofs. These results replace the use of FreshLog on the uncompressed original trace; legitimate repeated reads no longer zero out that trace's branch.

`logical_reads_unnormalized` keeps any good-branch indicator through the exact law, then drops it only for a nonnegative score. There is no division by the good branch's mass. In particular this law can retain Collision exclusion in the score; it does not assert posterior uniformity of hidden labels.

## The cache-aware publication class and bound

The new `PublicationFrontier` restates round171's finite frontier with chronological honest cache reads. Its first clause remains the parent-encoder grammar. Its second clause is `GuardedReads` starting from the actual frontier cache. At each step:

- a hit must return the earlier cached answer and needs no additional guard;
- a miss must be fresh and its address must satisfy the existing hidden-label-window or secret-seed boundary predicate.

The cache order is explicit: frontier writes first, then chronological honest reads. The class has no suffix, adversary, event-mass or transport field. `guarded_reads_valid` derives ReadLog, `guarded_reads_safe` proves preservation of every safe cache cell, and `guarded_logical_writes` shows that only the retained new writes require guards. `guarded_of_read_log` is the structural conversion used for honest tree code.

`read_frontier_entries` identifies the actual address/answer pairing even when addresses repeat. `publication_cache_safe` derives safe-cell agreement from the new grammar. `publication_frontier_first_bad_law` and `publication_frontier_stopped_law` then establish respectively the first-bad law and the full joint stopped-observable law, with publication and retained hits preserved.

`publication_frontier_bound` re-proves the integrated, unnormalized estimate for EVERY suffix program:

```text
first-bad submass <= W*B/2^256 + Q*S/2^256.
```

The injective-frontier indicator remains in the left score; the excluded branch contributes zero there. `frontier_work_bound` substitutes `W = 64*(C_H + k*C_V)` and obtains exactly round171's `terminalEps B C_H k Q S`. No extra collision or birthday term is introduced. These are bounds for the restated frontier experiment, not yet for the campaign's TerminalArm.

`parent_frontier_membership` proves the empty-read parent instance. `one_parent_replay_membership` additionally proves a nonempty one-parent instance followed by a genuine reread of that parent, for every root list. The hit clause is therefore exercised by a proved class member.

## What is attached to round168

`round168_call_logical_law` applies the exact logical-cell law to the actual modeled honest call, including its semantic reads and publication packing, for every history and public input. `round168_call_read_log` validates its hit discipline on the whole input domain.

`round168_END_logical_law` proves the same exact complete-observation law for the ORIGINAL instrumented END experiment with round168's honest code and EVERY adversary. `round168_END_repeat_hit` proves that any repeated address in its actual prefix has the earlier answer in the cache. `round168_END_logical_cells` proves that the complete execution has a distinct logical-cell list with exactly the original final cache. None of these theorems assumes that the adversary submits or queries specified bytes. The law preserves the observation; it does not prove that this observation is independent of an eligible hidden vector.

`earlier_read_cached` is the prefix-cache helper. `opening_replays_hit` proves, on the actual joint-code log shape, that both opening reads hit the earlier tree writes even after all transcript reads and the challenge. `cached_pair_no_writes` proves that such a pair contributes no logical write and leaves the cache unchanged. `opening_replay_guarded` places these reads in the hit clause for ANY guard predicate.

`round168_tree_guarded` proves the relaxed grammar for every actual honest tree component at arbitrary height, subtree, private tape and initial cache, including accidental repeated addresses. Its guards are exactly the existing salt and internal-child windows of round170. It does NOT identify those guards with eligible unshown leaf labels. No concrete height-18 recurrence is normalized.

`round168_seed_coordinate_count` records `S = 2` for the two coordinates of round168's private SeedTape. No count of eligible unshown leaf labels is proved. In particular the saved-coordinate count N is not substituted for the requested B census.

## Hypotheses and scope

All full statements and their argument types are in the companion statements file. Their Prop premises, in full, are:

| Theorems | Premises and justification |
| --- | --- |
| logical_reads_law; logical_reads_fresh; eval_read_log; read_frontier_entries | None. Arbitrary programs, tables and scores remain quantified. |
| put_hit; cached_pair_no_writes; opening_replay_guarded | The displayed cached-answer equalities. These describe hits and are derived for actual openings by opening_replays_hit. |
| logical_writes_cache; logical_writes_fresh; logical_writes_nodup | ReadLog for deterministic read data, derived on executions by eval_read_log. |
| guarded_reads_valid; guarded_logical_writes | GuardedReads, the named honest hit/miss grammar. |
| guarded_reads_safe | GuardedReads and the tested cell being outside the guard set. This is the safe-prefix condition. |
| guarded_of_read_log | ReadLog and guard membership of the displayed honest log entries; tree_write_shape discharges the latter in round168_tree_guarded. |
| publication_cache_safe | The restated PublicationFrontier grammar and the tested cell being safe. |
| publication_frontier_first_bad_law; publication_frontier_stopped_law | The honest grammar and injectivity of the fixed frontier on that branch. The integrated bounds retain the injectivity indicator instead of assuming it globally. |
| publication_frontier_bound; frontier_work_bound | The honest grammar and the named query/window budgets, quantified over every reference root vector and oracle evaluation. No values of submitted inputs or queries are restricted. |
| parent_frontier_membership; one_parent_replay_membership | None. The chosen hidden coordinate in the latter is a parameter indexing the nonempty parent instance. |
| earlier_read_cached | Consistency of the earlier log with its oracle and membership of the earlier read. Actual-prefix consistency follows from eval_consistent. |
| opening_replays_hit; round168_tree_guarded | None. All tapes, histories, initial tables and oracle values remain quantified. |
| round168_call_logical_law; round168_call_read_log; round168_END_logical_law; round168_END_logical_cells; round168_seed_coordinate_count | None. END adversaries remain arbitrary. |
| round168_END_repeat_hit | A displayed split of the actual log and an earlier occurrence, both execution data. No adversary class is restricted. |
| logical_reads_unnormalized | Nonnegativity of the score. The good predicate is arbitrary and is not assumed true. |

The generic finite/nonempty answer carriers are the existing finite-sum model interface. On this campaign they are instantiated with State. No external contract or new trust assumption is added. No StoredRouting, ParsedLeafInventory, TerminalTransport or event-mass premise is introduced to close the campaign target.

## Exact stopping point and next deliverable

1. **Closed:** factor repeated reads through distinct logical cells while retaining the complete view and exact final cache; transport every complete observation without normalization.
2. **Closed for the stated frontier class:** chronological hit/miss grammar, full stopped publication law, and arbitrary-suffix terminalEps bound.
3. **Partial campaign membership:** all actual rereads are hits; tree writes have salt/internal-child guards; opening replays create no new writes. Complete terminal-arm membership still needs a factorization of the derivation, leaf, internal-node and public transcript phases with the correct independent hidden inventory.
4. **Open census:** B must count precisely the campaign's eligible UNSHOWN leaf labels under KnownLabel's complement. The salt/internal-child guard list is not that census. S is the two private seed coordinates.
5. **Open event join:** dominate the original campaign's chargedTerminal mass, with Collision exclusion retained, by the independent frontier first-bad experiment. An exact law for reconstructed END observations does not by itself discharge this domination.
6. **Open END conclusion:** no new every-adversary substitution into RR_end_collision_partition is claimed. Round171's existing single-adversary fixture result is unchanged and is not promoted here.

Next deliverable: the eligibility-preserving honest phase factorization and proved B census, then the unnormalized chargedTerminal inclusion/domination on the original END experiment and its substitution into RR_end_collision_partition. The current results remove the repeat-read obstruction but do not supply these missing steps.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

## Evidence

[RR-LEAN-ROUND172-RECEIPTS.json](RR-LEAN-ROUND172-RECEIPTS.json) contains the short per-compile receipts. [RR-LEAN-ROUND172-LEAN-PATH.txt](RR-LEAN-ROUND172-LEAN-PATH.txt) records the ordered X20 path; its sha256 is d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0.

All six final source files have clean focused X20 receipts. Fourteen changed-source attempts include eight successes and six failed intermediate versions. The final combined audit rr-r172-audit-1 exits 0, wall 0:01.42, peak RSS 4469600 KiB, swap 0. It audits every new theorem and uses only propext, Classical.choice and Quot.sound, with some declarations requiring fewer or no axioms. The highest peak RSS of any attempt is 4494668 KiB. Each compile used a separate HOLD-gated scope with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0; one scope ran at a time. Dependencies were reused by reference. The final audit ran once, with no package-wide replay.

The lead branch was merged before proof work; the later merge at 0f9c697df25 changes no files relative to its first parent. Free disk was checked before every commit, including the merge and its message amendment, and remained above 5 GiB. Earlier round files remain unchanged except for the requested Round 172 append to the lane obligation list.

landing check exits 0
