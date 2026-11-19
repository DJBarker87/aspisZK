Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
**The terminal-arm target for every END adversary is NOT proved.**

Partial delivery: the terminal-cut census is proved on round168's two-call campaign, with arbitrary submitted input and decoder, off the existing Collision event: **B = 524284**, comprising **262142** eligible unshown labels in each instance; **S = 2** private seed coordinates. The terminal arm is included pointwise in a verifier window of that exact eligible inventory. Complete eligibility-preserving membership and the independent first-bad domination on the original END experiment remain open. This does not complete the requested fallback, because item (1) remains partial.

All results are MODEL theorems. No earlier Lean file, event, theorem or premise is changed. No proposition constrains submitted bytes or query addresses. The concrete census and inclusion quantify over the arbitrary `f` and `D` of `Round168.Fixed.campaign`; they do not replace that campaign's adversary by an arbitrary one. Full theorem statements, namespace/import context and source lines are in [RR-LEAN-ROUND173-STATEMENTS.md](RR-LEAN-ROUND173-STATEMENTS.md).

## 1. Honest phases and corrected public background

The unfactored sampler cannot satisfy the existing guard grammar. `empty_safe` proves that `[]` has neither a hidden-label window nor a seed match under the campaign's seed decoder, for every label and seed vector. The actual sampler always reads `[]`. `guarded_safe_absent` and `sampler_not_guarded` therefore refute guarded membership from the empty cache. `sampler_not_publication_frontier` states the corresponding class obstruction for a sampler read list independent of the roots. This does not refute the requested possibility of a phase factorization.

The corrected form retains a public background cache. `BackgroundFrontier` has the same honest parent-encoder clause and chronological hit/miss grammar as round172, starting from the frontier writes installed over `base roots`. The argument type `base : List State → Table Bytes State` makes this background independent of the hidden labels and secret seeds after the root list is fixed. It has no adversary, event, transport or probability field. This is a new definition; the earlier class is unchanged.

`background_cache_safe` derives agreement with that background on every safe cell. `background_first_bad_law` proves the exact first-bad law for every suffix, retaining the public background on the independent-root side. Its displayed frontier injectivity premise is a branch condition, not an assumption that the actual campaign is globally injective. No conditional uniformity or normalization is asserted.

`sampler_write_classification` classifies every actual sampler input as a derivation protected by the existing seed decoder or the public empty cell. `guarded_public_cell` proves the chronological grammar with that public cell already cached, and `sampler_guarded_background` applies it to the actual sampler for every call index. Thus the second sampler has the same proved classification as the first.

`semanticPhase x root` is a program whose arguments are only the public input and fixed root. `semantic_phase_eval` identifies its complete read log; `semantic_phase_reads` counts 73 reads, including the challenge. `joint_phase_factorization` splits every honest call log, symbolically at arbitrary height, into the tree, this semantic phase, and the two opening replays. `campaign_call_phases` gives that split for both actual calls with their own histories, salts and roots. `joint_openings_no_writes` proves the two replays create no logical cell. `pack_no_reads` proves publication packing is a pure return. `public_phase_logical_law` retains the full public read view while factoring hits; `public_background_safe` records the safe-cell projection.

**Still missing in (1):** an equality of the original campaign law with a sequence of these phases in which the independent hidden coordinates are exactly the eligible unshown leaf labels. The existing tree grammar still uses salt and internal-child guards; those are not the leaf-label census. The new public-background law does not by itself prove that the actual background has the required independent representation. No complete campaign member of either frontier class is claimed.

## 2. Literal terminal census

`replay_visible` identifies visibility with the opening list when those openings have saves. `joint_visible` discharges the saves using the actual indexed tree and proves that only positions 0 and 1 are visible. `callAt_visible` specializes this to the two calls. `pair_known` proves that KnownLabel for either instance is exactly equality with one of that instance's two opening labels; the other instance's openings do not enter its union.

`known_members` and `known_cut_core` remove only the irrelevant after-logs from this predicate. `campaign_known_cut` identifies the resulting pair with the ORIGINAL END observation's complete pre-terminal invocation list. In particular the census is at the cut used by the terminal arm, not at an earlier per-call cut.

`eligible tape H a` filters all 262144 positions by the literal complement of KnownLabel at this cut. `eligible_exact` and `eligible_count` prove the complement-of-two-positions formula under label injectivity. That generic premise is discharged on the campaign: `indexed_leaf_saved_position`, `callAt_saved`, `campaign_coordinate_saved` and `campaign_coordinate_issued` establish every coordinate's save and actual issued read; `campaign_labels_injective` applies round170's already charged equal-label inclusion and FreshSaltInventory, deriving injectivity from Collision exclusion. `queryCap_eq` reuses the compiled campaign budget calculation rather than reducing its tree recurrence.

Consequently `campaign_eligible_count` gives 262142 for each instance and `campaign_B` gives 524284 jointly. `eligibleLabels` takes the image under the actual leaf-label map. `campaign_B_labels` gives the same joint count for DISTINCT eligible labels; the count is not merely a count of saved coordinates. `campaign_S` counts the two coordinates of `Round168.SeedTape`; round168's `coins_law` and `seed_uniform` remain the sampling evidence.

The numeric census is explicitly a clean-branch statement. `constant_oracle_no_eligible` compiles a counterexample to an unconditional fixed count: with a constant oracle every owning leaf label is already KnownLabel, so the eligible set is empty. Collision exclusion is already part of chargedTerminal and is retained as an unnormalized branch indicator. It is not an added adversary premise.

## 3. Terminal inclusion and exact stopping point

`indexed_saved_exact` and `joint_saved_exact` strengthen the earlier metadata inventory to the exact saved leaf, including its label. `campaign_saved_exact` identifies every actual honest save with a census coordinate.

`terminal_eligible_window` then proves, on the original campaign observation, that TerminalArm implies

```text
∃ a p input answer,
  p ∈ eligible tape H a ∧
  (input, answer) ∈ (Round64.terminal D original_observation).1 ∧
  Round56.SuppliedLabel input (leafAt tape H a p).label.
```

The verifier parent-window route is round132's `preimage_terminal_window`, with the original same-instance KnownLabel complement transported by `campaign_known_cut`. No stored-proof routing premise is used. `charged_terminal_census` pairs this inclusion with B = 524284 while retaining Collision exclusion.

This is an inclusion into an event whose labels are the ACTUAL oracle-dependent eligible labels. It is not domination by the independent frontier first-bad experiment. The latter still requires the eligibility-preserving independent phase law described in (1), including the salt and internal-node layers and the retained public background. Therefore no estimate with `terminalEps 524284 C_H k Q 2`, no every-adversary TerminalMissingTarget, and no new substitution into `RR_end_collision_partition` is claimed. The one-eps END conclusion requested in (3) is still open.

## Hypotheses

The statements companion lists every binder and complete proposition. The proof obligations fall into these groups:

| Results | Prop premises and justification |
| --- | --- |
| empty_safe; sampler_not_guarded; sampler_not_publication_frontier; sampler_write_classification; semantic_phase_eval; semantic_phase_reads; joint_phase_factorization; campaign_call_phases; pack_no_reads; sampler_guarded_background | None. Honest phase inputs, tapes, histories and oracle values are quantified. |
| guarded_safe_absent | The existing honest GuardedReads grammar, a safe cell and its absence from the initial cache. This is the structural obstruction lemma. |
| public_background_safe | GuardedReads and the tested cell being safe. |
| public_phase_logical_law | None; finite nonempty answer carriers are the existing model interface. |
| joint_openings_no_writes | None; both cached-answer facts are derived from the honest tree. |
| background_cache_safe | The new honest cache grammar and the tested cell being safe. |
| background_first_bad_law | The honest cache grammar and injectivity of the displayed frontier on that branch. Not instantiated as a complete campaign law. |
| guarded_public_cell | ReadLog, oracle consistency, the displayed public cache hit and the honest input classification. All are discharged for the actual sampler. |
| replay_visible | Saves for every displayed opening. Discharged in joint_visible. |
| joint_visible | TableAgrees for the initial honest cache. Discharged for both actual histories in callAt_visible. |
| callAt_visible; pair_known; known_members; known_cut_core; campaign_known_cut | None. |
| eligible_exact; eligible_count | Label injectivity. Derived from Collision exclusion in campaign_labels_injective. |
| indexed_leaf_saved_position | The displayed leaf position lies in its subtree. Actual Fin positions discharge it. |
| callAt_saved; campaign_coordinate_saved; campaign_coordinate_issued; queryCap_eq; campaign_S; constant_oracle_no_eligible | None. |
| campaign_labels_injective; campaign_eligible_count; campaign_B; campaign_B_labels | Only the existing Collision exclusion, on the original campaign observation. |
| indexed_saved_exact; joint_saved_exact; campaign_saved_exact | Membership in the actual honest commit/save inventory. Derived from the terminal event's owning read. |
| terminal_eligible_window | The unchanged TerminalArm event on the original campaign. This is an event inclusion, not a premise used to assert its mass bound. |
| charged_terminal_census | The unchanged chargedTerminal event, including its existing Collision exclusion. |

No external contract, trust axiom, adversary restriction, TerminalTransport, StoredRouting or event-mass hypothesis is introduced to close a target. The new structural background class is explicit and remains uninstantiated for the complete campaign.

## Validation and next deliverable

Evidence: [RR-LEAN-ROUND173-RECEIPTS.json](RR-LEAN-ROUND173-RECEIPTS.json), [RR-LEAN-ROUND173-LEAN-PATH.txt](RR-LEAN-ROUND173-LEAN-PATH.txt), and the statements companion. Each final source has a focused X20 receipt. The final audit imports the new dependency closure and audits every new theorem. Earlier accepted X20 objects and their round172 evidence are reused by reference; no unchanged successful compile or package replay is repeated. No generated concrete tree is normalized.

The final audit `rr-r173-audit-1` exits 0, wall 0:01.40, peak RSS 4471420 KiB, swap 0. It audits all 42 new theorems and prints only propext, Classical.choice and Quot.sound, with some declarations requiring fewer axioms. All six final source modules have clean X20 receipts. The 24 attempts include 6 successes and 18 failed intermediate attempts; two failed before their new dependency object was available. Peak RSS across all attempts is 6207556 KiB. Every compile used one HOLD-gated scope at a time, MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. No memory cap was raised. The ordered path-list sha256 is `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.

The lead branch was merged before proof work and again after its unrelated deposit additions arrived. Free disk was checked before every commit, including the merge, and remained above 5 GiB. Only new round173 files and the requested Round 173 append to the lane obligation list are changed by this round.

Next deliverable: prove the independent phase law with the literal eligible-label inventory and public background, then dominate chargedTerminal by its first-bad event without normalization, and substitute the resulting terminalEps into the collision partition for every adversary.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
