Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
**The terminal-arm target for every END adversary is NOT proved.**
Round 169 delivers a compiled publication finding and a corrected local theorem. Exact joint uniformity of hidden labels after root publication does not follow from secret seeds, salted leaves, root-only publication and the corrected query stopping rule. The finding is retained rather than made a premise of a class theorem. The requested general END class, its round168 membership and its terminal epsilon remain open.

All results are MODEL results. No earlier theorem, event or premise is changed. Full statements and source locations for all thirty new theorems are in [RR-LEAN-ROUND169-STATEMENTS.md](RR-LEAN-ROUND169-STATEMENTS.md). This is not a source refinement, a soundness counterexample, or a lower bound on TerminalArm.

## Publication finding

`publication_blindness_counterexample` in AspisRR169Publication.lean tests only equality of two published parent roots. With the same unopened left label and a common right label, both parents hash the same input, so root equality has probability 1. With different left labels and the same right label, the parent inputs differ, so root equality has probability 1/2^256. The roots alone therefore depend on the hidden label vector. This concerns JOINT uniformity; no claim that each individual coordinate marginal is biased is needed.

`publication_write_shape` proves that both honest parent writes satisfy the corrected label-bearing address classification. `empty_suffix_safe` proves that the empty suffix issues no stopping input. The dependence arises in publication before a suffix begins. Extending the stopping set to parent addresses does not by itself make that publication label independent.

AspisRR169Honest.lean embeds this calculation in fixed honest code: two private seed coordinates, the round168 derivation frame, oracle-derived salts, salted leaf answers and the two parent hashes. `honest_presampling` is round166's exact adaptive equality of laws on this code, including its noninjective salt branch. `honest_staged_publication` identifies its publication law on every injective salt branch. `secret_salted_publication_counterexample` gives the two unequal publication probabilities for EVERY seed tape and EVERY injective salt vector. Uniformly drawing the private seed tape cannot remove a distinction present for each tape. The public result contains only roots.

AspisRR169FourLeaves.lean removes the public-child simplification. `honestFour` reads four actual salt derivations and four actual salted leaves, then hashes two complete height-one parents and publishes only their roots. Its two per-call seeds are private tape coordinates. Derivation coordinates use the existing call and position slots. There is no secret-dependent control flow or root selection. `four_presampling` derives its exact two-stage law. `four_staged_publication` fixes two OTHER unopened leaf-answer coordinates to zero on their sampled branch; those children are not constants in the honest code. `four_leaf_publication_counterexample` proves the same distinction on an injective salt branch. Every leaf answer is an independently sampled coordinate in the displayed equality of laws. No adversary is restricted or given a tape argument.

The counterexample is an honest hashing subexperiment, not a complete instance of all END premises. It shows that the proposed qualitative honest-code conditions alone are insufficient for exact publication blindness. It does not prove that the requested three-term TerminalMissingTarget inequality is false. A nearby quantitative result may still use the consumer's collision charge, provided the relevant event inclusion and joint law are proved.

## Corrected local result and its limits

`fresh_roots_law` in AspisRR169FreshRoots.lean proves that, when the two honest parent inputs are distinct, their published answers have the independent product State law. The explicit premise is `right ≠ left` for the two honest left-child samples with their common right child. This is a good-branch condition on sampled honest values, not a structural class condition and not an assumption about an adversary.

`fresh_roots_boundary_blindness` continues this publication into ANY program selected from the published roots, including any terminal verifier. Its score retains the roots, the complete stopped suffix log, cached replies and output. The actual parent writes remain in the cache. Round167's honest-boundary theorem removes those writes only until a label-window input. The public independent-root law is proved by the fresh-parent calculation, not supplied as a field or a transport hypothesis. No premise constrains the suffix's inputs, submissions or output.

`honest_parent_alias_mass` computes the excluded branch under two independent State samples: exactly 1/2^256. `no_common_publication_law` proves that one label-independent publication law cannot cover both branches. AspisRR169AliasBudget.lean then proves `boundary_alias_bound` for every such suffix and every score in [0,1]: the averaged actual stopped boundary value is at most the averaged independent-root reference value plus 1/2^256. The alias allowance occurs once. The score-range premise is the ordinary range of an event indicator; it is not a restriction on the adversary.

This is the corrected local form required by the ruling. Its extra honest-parent alias allowance is explicit. It is not the requested END epsilon, and it is not silently identified with the noninjective-salt allowance. Equal LABEL answers at distinct salted addresses can occur when the SALT vector is injective.

## Check on round168's actual tree

AspisRR169CampaignAlias.lean uses round168's original staged oracle and `actual_leaf_address`. `campaign_zero_leaf` proves that an installed constant-zero leaf vector really gives zero at each actual saved leaf input on EVERY injective salt branch. `campaign_honest_parent_alias` then proves equality of the bottom-parent inputs at two distinct positions of the actual first height-18 tree. It uses leaves 2 through 5; round168's explicit openings are positions 0 and 1.

This proves that global pairwise freshness of all honest parent queries cannot simply be added as a structural premise and discharged for round168. It does not prove a new distributional statement about round168's published height-18 roots. The all-zero second-stage vector is a branch of the already proved exact law; no assumption of noninjective salts is used.

## Hypotheses and obligations

The frame, injectivity and separation helpers prove properties of the stated honest address functions. Their parameters are seeds, salts, honest positions and oracles. The injectivity helpers for leaves assume `Function.Injective salt`; that hypothesis applies only to the good branch, with the bad branch kept by both pre-sampling equalities. The staged-publication counterexamples have that same good-branch premise and no other Prop hypothesis. The frame and derivation injectivity statements have no extra hypothesis.

`publication_distinct` and `fresh_roots_law` use unequal honest child samples. The former is the nonalias case of the finding; the latter is the explicit premise of the corrected law. The arbitrary-suffix blindness theorem uses this same premise. `boundary_alias_bound` removes it by paying the independently computed alias mass, and assumes only the score's [0,1] range. The campaign leaf helper assumes the honest position is in its saved range; the campaign parent-alias theorem assumes only injective salts. The constant leaf vector is in its definition, not an adversary premise.

No structure or class is introduced that carries blindness, a probability bound, TerminalMissingTarget or a stopped transport certificate. No new unconditional END class membership or terminal-arm theorem is asserted.

Exact stopping point:

1. Exact publication blindness from the listed qualitative honest-code conditions has a compiled obstruction. A corrected fresh-parent boundary theorem and an explicit alias allowance are proved, including arbitrary suffixes.
2. A class with a proved collision/alias-aware publication factorization, a census for the KnownLabel eligible labels, all secret-dependent cached leaf inputs, and every interleaved END call is NOT constructed. Round168 membership in such a class is NOT proved.
3. The every-adversary terminal-arm bound with window, seed-guess and noninjective-salt terms is NOT derived. Consequently no new END substitution with that bound is claimed. Round168's existing one-adversary gate bound and END instance remain unchanged.

The next concrete deliverable is an honest-hash-DAG publication factorization with honest input aliases handled explicitly, followed by a same-experiment inclusion placing any excluded alias branches under the existing charged events where justified. The collision allowance must not be charged twice when composing END. The present proofs do not supply that inclusion or decide whether the original three-term terminal epsilon suffices without a new term.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.

## Evidence

[RR-LEAN-ROUND169-RECEIPTS.json](RR-LEAN-ROUND169-RECEIPTS.json) contains each focused X20 attempt and the final combined axiom audit. The ordered path artifact is [RR-LEAN-ROUND169-LEAN-PATH.txt](RR-LEAN-ROUND169-LEAN-PATH.txt). Final source hashes and exact revisions are in the receipts. Every final axiom set contains only propext, Classical.choice and Quot.sound.

The six new proof modules are compiled independently, followed by one combined import/axiom audit. Unchanged earlier modules are reused by reference on X20. No unchanged compile or package-wide regression is repeated. Failed attempts are preserved with their source hashes and axiom output. Replacements use symbolic score comparison, explicit namespace/type specialization, named frame lemmas and bounded coordinate arithmetic; no resource limit is raised.

There are 14 distinct attempts: seven final successful modules and seven failed changed-source attempts. The final audit rr-r169-audit-1 exits 0 in 1.47 seconds, peak RSS 4466172 KiB, swap 0. Maximum RSS across all attempts is 4572856 KiB; all swap measurements are zero. The path-list sha256 is d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0.

Every launch checks HOLD and uses one capped scope: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. origin/future-version was merged first at 64333a38acf. Free space was checked before every commit, including that merge, and remained above 5 GiB. Sources were committed before compilation.

landing check exits 0

Status: target not yet established.
