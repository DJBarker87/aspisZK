Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
**The terminal-arm target terminalEps 524284 C_H k Q 2 for every adversary is NOT proved.**

The requested pointwise reference invariance fails on the stated injective-salt branch: an actual retained hidden leaf answer can be read before either an eligible-label window or a seed match. The compiled witness uses the original round174 two-call honest prefix, an ordinary 514-byte leaf query, an injective salt vector and injective hidden-label vectors. The same public reply pair is published in the two witness executions. This is a counterexample to the pointwise stopped-run assertion; it is not a counterexample to the averaged terminal epsilon or a collision-free campaign witness.

The corrected structural form is compiled: agreement of honest cache tables outside a guard constructs Round132.StoppedCoverage for every suffix; the complete salt/child tree guard supplies this certificate. The narrower eligible-label/seed guard does not cover the witnessed retained leaf read. No proposition restricts adversarial queries or submissions. No numerical event estimate or new END corollary is claimed. OutsideTarget (11), FreshKS, the real program and any bit figure are out of scope.

## Required round174 correction

The sole earlier-source edits remove file-level maxRecDepth options from AspisRR174Eligible, AspisRR174Phases, AspisRR174Terminal and AspisRR174Continuation. All four compile with the default limit. No declaration needs an increased limit. Every earlier definition, theorem statement and premise is unchanged. The Round 175 obligation-list append is the other requested existing-record change.

Their receipts are rr-r175-eligible-1, rr-r175-phases-1, rr-r175-terminal-1 and rr-r175-continuation-1 in [RR-LEAN-ROUND175-RECEIPTS.json](RR-LEAN-ROUND175-RECEIPTS.json). Each exits 0 and prints the earlier module's theorem axioms. The final audit also prints all 21 theorem axiom sets from these four modules.

## Compiled retained-cache finding

Full theorem statements and source lines are in [RR-LEAN-ROUND175-STATEMENTS.md](RR-LEAN-ROUND175-STATEMENTS.md). The definitions are in [AspisRR175CacheFinding.lean](../lean/refine/AspisRR175CacheFinding.lean).

The fixed suffix asks query = [16, 0x71] followed by 512 zero bytes, then returns the answer. It has no tape, salt, hidden-label or reply argument. The salt vector encodes distinct finite indices, swapping the first unopened coordinate, first-call position 2, with index zero. Thus salts_injective and target_salt place this actual leaf input on the injective-salt branch.

Each labels tag vector encodes the hidden coordinate in its first three bytes, has tag in byte 3 and marker 255 in byte 31. labels_injective proves distinctness within each vector; labels_different separates tags 1 and 2. The query contains no marker 255, hence no_label_window excludes every offset of every installed label. The two private seeds are the supported coin value with both coordinates equal to constant-one State. The query's seed decoder is all zeros, so no_seed_match excludes both seed matches. query_safe combines these facts.

retained_target proves, for EVERY installed hidden vector and EVERY remaining complete oracle, that the actual two-call prefix's chronological retained cache contains this query with answer sample 0. The proof uses round170's symbolic leaf coverage and the actual phase log, not expansion of either height-18 tree. Consistency of all later writes preserves the cell through the second call. retained_safe_read then evaluates the stopped fixed suffix: the safe query is issued and its output is some (labels tag 0).

reference_transport_counterexample excludes a single label-independent stopped view matching all these executions. The additional public check is material: staged_parent_zero uses the parent/leaf/derivation length separation 65/514/138; staged_root_zero uses only the outermost parent equation. Under the fixed zero remainder, public_replies_equal proves that the entire honest reply pair is identical for every tag. public_reference_transport_counterexample in [AspisRR175Audit.lean](../lean/refine/AspisRR175Audit.lean) therefore also excludes selecting the reference view from the public reply pair.

Limits of this finding: the fixed zero remainder is not asserted to avoid Collision; injectivity of the salts and hidden labels alone does not establish that. The witness does not refute a different, integrated transport that retains a Collision indicator and changes the coupling of other samples. Nor does it prove positive terminal-arm mass or a failure of terminalEps. Its exact conclusion is that the requested pointwise address-only equality, over every installed vector on the injective-salt branch, cannot erase this cached leaf under only the stated label/seed stopping set.

## Corrected form and continuation after the finding

[AspisRR175Reference.lean](../lean/refine/AspisRR175Reference.lean) states the structural repair explicitly.

safe_oracle_agreement_iff proves that complete oracles agree at every safe input if and only if their stopped executions agree for EVERY suffix returning an oracle answer. Necessity is witnessed by a single-query suffix. guard_must_cover_target specializes the obstruction to the actual retained cache: any guard under which the two witness caches agree outside the guard must contain query.

safe_tables_coverage constructs Round132.StoppedCoverage from safe table agreement. Cached reads retain the same answer; fresh reads update both tables with that answer; the guard stops before its answer. This is a certificate construction, with no probability premise and no constraint on the suffix. guarded_cache_coverage derives it from the explicit honest-write structural premise that each private cache-write address lies in the guard.

tree_reference_coverage instantiates the construction with the actual symbolic indexedLog and round170's proved tree_write_shape. Its guard contains the salt occurrences and left-child occurrences of treeGuards. This is the corrected tree-level form for arbitrary suffixes, bases, heights and indices. It does not identify those guard values with the B eligible independent leaf coordinates, does not establish the whole campaign publication law, and does not assign them a probability allowance.

Exact stopping point: round174's charged_terminal_domination still has the ORIGINAL retained-cache score. Replacing it pointwise by a reference stopped only at eligible-label windows or seed matches is blocked by the compiled retained leaf read. A further law-level coupling or a proved bound that accounts for salt/child touches is needed before applying the window kernel. The existing round160 salt_log_law and round174 eligible_presampling are equalities of the original lazy law; neither removes the cached answer demonstrated by retained_target. No structural target is assumed to complete that step.

Consequently the terminal arm of item (2), and substitution into RR_end_collision_partition leaving only eps_outside, remain open. The requested partial fallback is not reached. The formula W = 64*(C_H + k*C_V), B = 524284 and S = 2 is retained, with no extra charge silently added or constant changed.

## Hypotheses

Every full statement is in the statements companion. All parameter carriers, including State, byte strings, finite hidden coordinates and the existing finite program type, are unchanged.

| Theorems | Prop premises and justification |
| --- | --- |
| salts_injective; target_salt; labels_injective; labels_different; target_address; no_label_window; no_seed_match; query_safe | None. These are concrete symbolic witnesses. |
| retained_target; retained_safe_read; reference_transport_counterexample | None. Installed samples and remaining complete oracles are unrestricted parameters. The displayed injective branch is proved, not assumed. |
| staged_parent_zero; staged_root_zero; public_replies_equal; public_reference_transport_counterexample | None. The zero remainder is an explicit witness, not an assumption on the campaign's law. |
| guard_must_cover_target | agree: equality of the two honest cache tables outside the candidate guard. This is the structural property whose necessary consequence is proved; it is not used as an END attachment. |
| safe_oracle_agreement_iff | None. Safe complete-oracle agreement is characterized by an equivalence. |
| safe_tables_coverage | identity: reflexivity of the syntactic input relation; agree: safe honest-table agreement. These are the explicit corrected structural form authorized by the ruling, not asserted for the requested campaign boundary. |
| guarded_cache_coverage | shape: every added honest cache-write address satisfies the guard. It is independent of adversarial programs and scores. |
| tree_reference_coverage | None. The honest-write shape premise is discharged by tree_write_shape for the full salt/child guard. |

No new axiom, contract, probability-law hypothesis, conditional-uniformity premise, adversarial routing premise or event-mass premise is introduced. These are model findings and certificate lemmas, not a source-to-model refinement.

## Validation and remaining obligations

[RR-LEAN-ROUND175-RECEIPTS.json](RR-LEAN-ROUND175-RECEIPTS.json) contains ten focused X20 attempts: seven exit 0 and three intermediate proofs exit 1. Each final committed Lean hash has its own clean receipt. The four required earlier-source corrections were compiled first, followed by the finding, the corrected reference module and the new-closure audit. Earlier accepted dependency objects were reused by reference. No unchanged successful compile or regression was repeated.

The final audit rr-r175-audit-1 exits 0, wall 0:01.47, peak RSS 4479396 KiB, swap 0. It prints all 20 new theorem axiom sets and all 21 sets from the corrected earlier modules. Each final set contains only propext, Classical.choice and Quot.sound. All launches were HOLD-gated, with one capped scope at a time: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. The maximum peak RSS across the ten attempts is 4505988 KiB. No memory-pressure kill or missing dependency object occurred.

The ordered search path is [RR-LEAN-ROUND175-LEAN-PATH.txt](RR-LEAN-ROUND175-LEAN-PATH.txt), sha256 d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0. The recorded entries are relative to the lane workspace. Source revisions, source hashes, statuses and per-target metrics appear in the receipts. The updated lead branch was merged before proof work and its subsequent unrelated landing was incorporated before this record. Mac free space was checked before every commit, including the merge, and remained above 5 GiB.

Obligations 8 and 12 remain at the honest-cache/reference transport and its work accounting; obligation 9 remains at the every-adversary estimate. Obligation 13 retains the existing conditional END composition, with no new numerical terminal substitution. The previous collision partition is unchanged.

Next deliverable: a law-level, unnormalized reference transport that handles this actual leaf-cache touch and the internal-child touches while preserving the collision partition, followed by a proved terminalEps estimate on the original END experiment. The pointwise eligible-label/seed-only erasure is not an available intermediate claim.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
