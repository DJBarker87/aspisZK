K2 actual-law bound unproved. Candidate [n*262145*Q + choose(n,2)]/2^256; requested sizes in units of 2^-100: 0, 206761363705/2^156, 529248906530110321459200/2^156. No new additive term admitted.

Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. FIXTURE SCOPE: one fixed EMPTY public input, a transcript fixture, not a spend.

Contract text, owner decision 34, 25 November 2026: “each honest spend the attacker observes counts as one unit of attacker work, alongside each hash query and each submitted proof.” Work remains t = Q_H + k + n. Out of scope: the five terminal consumers, a format check, the real program; any bit figure.

## Previous-format findings

Removed `retained_collision_left_order_obstruction` and its axiom audit from AspisRR333Routing. The module contained no other public declaration; its two private helpers served only that theorem, including the retired codec reference. The obsolete module was deleted. There were no Lean imports of it. The independent arbitrary_decision_parser_obstruction in AspisRR333Receipts is unchanged.

Last commit containing the removed finding: `eda98e99304`.

true at the previous node layout, false at the item-29 layout (compiled negation: AspisRR337Routing); retained here and at that commit

Full statement of the removed finding:

```lean
theorem retained_collision_left_order_obstruction :
    ∃ (H : Bytes → State) (iv left right value : State) (log : List (Bytes × State)),
      log = [([1],right),(nodeC 0xFF left right,value),([],left)] ∧
      (∀ av ∈ log, av.2 = H av.1) ∧ firstReads emptyTable log ≤ 3 ∧
      ¬ BinCombinedMerkleCollision.Coll iv 3 (log,()) ∧
      Read log [] ∧ Read log (nodeC 0xFF left right) ∧ H [] = left ∧
      ¬ Before log [] (nodeC 0xFF left right)
```

Round 334's cached_producer_tree_route can use noCollision alone at the item-29 layout; the extra noTarget exclusion is unnecessary for its tree-edge descent.

## Delivered and stopped obligations

K0 is complete. K1 has the corrected semantic event, exact sampler-interval exclusion, local freshness alternative, and exact actual-law seed/salt pre-sampling. The generic verifier-before-sampler result requires an actual verifier-origin receipt strictly before the invocation and the owning call-block split; no origin is relabelled. Its final composition with round 335's returned earlier-verifier branch is not claimed.

K2 is NOT closed: no actual-law bound on PrestartLeafRead is established and no new additive term is admitted into the residual bound. The candidate arithmetic and a prefix prediction kernel compile, but the source attachment to this campaign event remains open. K3 and K4 were not started, respecting the actual-law gate. The terminal-arm target remains unproved.

The requested first reads were the X22 environment record, round 337, round 335 and its statements, and the two AspisRR336 modules and AspisRR337Routing. No round-338 record existed. These proofs were used without redoing their sampler-boundary obstruction or compiled negation. Current origin/future-version at addd5a588f0 was merged before compilation; the format-switch revision 06c7f8c01ba remains included. The sole earlier Lean change is K0's explicitly requested retirement. No shared module was edited.

## Statements and scope

Full statements, definitions, locations and the failed full-target statement are in RR-LEAN-ROUND338-STATEMENTS.md. All new results are model theorems, not real-program refinements or a composed security theorem.

- AspisRR338Routing proves both child edges with the retained collision complement, using round 337's grammar equation and the existing child-before-node kernel. Its compile also audits the unchanged arbitrary_decision_parser_obstruction through its import.
- AspisRR338Prestart defines the event using the owning CALL block's strict prefix and its actual call ordinal. The prefix includes every origin. OwningLeafRead is reused from round 336. Position is explicitly bounded by N. sampler_interval_origin proves that the entire interval from that prefix to invocation contains only the owning sampler. verifier_before_sampler rules out a verifier read in that interval. Neither definition asserts entropy or probability.
- derivation_fresh_or_read reconstructs the sampler-start table from every prior read and proves that a derivation is absent unless its own address was read. owning_derivations_injective uses the existing positional injectivity, without distinct seeds for a single call. owning_salt_log_law derives the exact product law at an unread table via Round102.presample_distinct. Round336.salt_drawn_at_invocation supplies the previously compiled actual sampler-answer equation; it is reused, not recompiled.
- AspisRR338Blocks retains the source block boundaries as the output of an oracle Program. blockProgram_eval proves exact evaluation against blocksAt, and blockProgram_campaign_log proves the same ordered log as gameNKAt, generic in sampler, code, seed carrier and decision. prestartMass therefore evaluates a measurable block-output test under the actual lazy law. Its final definition item29PrestartMass specializes to sampleN and callCodeN item29Node; the fixed-input fact is not a premise of the generic results.
- AspisRR338Prediction proves prefix_prediction_bound for a product-uniform seed and N salts against a fixed query list, and prefix_program_prediction_bound for an adaptive lazy prefix Program independent of that product coordinate. The only multiplier is Q*(N+1): Q seed slices plus N*Q salt suffixes. This is a kernel, not a claim that the actual campaign prefix meets its coordinate-independence requirement.
- AspisRR338Law proves seed_salt_lazy_law for an arbitrary program family, specializes it to the actual event in item29_prestart_presampling, and keeps the bad-seed charge explicit in average_with_seed_collisions. The remaining noncolliding submass stays averaged over seeds. It is not bounded separately at each fixed seed.

Existing kernel audit: the hidden-label and missing-target kernels provide fresh hidden-coordinate guessing only after their source linkage and causal prefix requirements have been discharged. Round124.hidden_salt_guesses and Round123.campaign_seed_guess are fixed-list kernels, not posterior-independence theorems. FreshSaltInventory attaches saves to actual distinct derivation answers; salt_log_law provides exact pre-sampling on its original trace. Neither definition alone implies that the prefix before the owning sampler is independent of the installed salt coordinate. Round321.seed_collision_bound supplies the seed-averaged collision charge; Round321.average_of_injective cannot simply be used with a uniform small bound at every fixed tape. The new seed_salt_lazy_law reuses Round196's injective address map and tape/salt product equivalence, while retaining all actual earlier-verifier reads.

Hypothesis audit: the generic log/evaluation and seed/salt family laws have no security premises. The interval helpers take exact block splits, index intervals and origin receipts. The local freshness alternative takes log consistency; owning_salt_log_law takes absence at each reserved address of its input table. These are explicit local antecedents, not claimed top-level assumptions of a residual bound. The prediction kernels take only their query-length budget and a supplied Program independent of the separate product coordinate. average_with_seed_collisions takes the generic score cap f <= 1, discharged for the event by item29_prestart_mass_cap. The failed full K2 target has only C, D, Q_H and the existing AdvBudgetNK premise. No new adversary restriction, security-contract premise, entropy law, event beyond the requested PrestartLeafRead, or axiom is introduced.

## Size-first candidate, not an established event bound

Candidate: [n * 262145 * Q + choose(n,2)] / 2^256, with Q = Q_H + 786507*n + 1111*(k+1). The factor 262145 is one seed test plus 262144 salt-position tests. The all-origin read count is round 328's count. The candidate includes the existing seed-collision charge, rather than conditioning it away. This is the proposed bound whose source domination remains unproved.

In units of 2^-100, the compiled formula is [n * 262145 * Q + choose(n,2)] / 2^156.

| (Q_H, k, n) | Q | candidate units | t = Q_H + k + n |
| --- | ---: | --- | ---: |
| (0,1,0) | 2222 | 0 | 1 |
| (0,1,1) | 788729 | 206761363705 / 2^156 (approximately 2.26355e-36) | 2 |
| (2^40,2^20,2^20) | 1925388960855 | 529248906530110321459200 / 2^156 (approximately 5.79403e-24) | 1099513724928 |

candidate_size_gate proves strict comparison with the work line at all three points; at (0,1,1) the units are less than 1/2^100, and at the large point less than 1/2^70. These numerical results do not establish a probability bound. The candidate is not integrated or charged a second time as a new residual term.

## Three closure approaches and hand-back

1. Existing-collision routing, audited against the source statements. A leaf address in the prefix exposes its salt suffix, so a later fresh derivation answer matching it can be charged through a retained target. This does not cover a derivation already queried before that leaf address. The corrected cut removes the owning sampler's certain reads, but not a premature derivation query. Charging the entire event to the collision event therefore leaves the seed-prediction case. No counterexample to the requested seed-averaged bound is claimed, and this audit was not a host compile attempt.
2. Prefix prediction, implemented and compiled as the fixed-list and adaptive lazy Program kernels. Applying the kernel to the whole blockProgram does not identify the source event: that program includes the owning sampler and code, which read the owning coordinate. Applying it to the actual stopped prefix instead still requires a proof that oracle reversion and variation of the owning coordinate preserve that prefix. Earlier verifier and other honest-origin reads must remain in this transport. No prefix-independence premise was added. This approach produced kernels, not a failed or successful full-target compile.
3. Whole-campaign salt pre-sampling, implemented and compiled as seed_salt_lazy_law and item29_prestart_presampling. The full K2 statement was then attempted at cfbe0dda27f, attempt rr338-mass-global-1. The seed-collision split, actual-law identity, and Round195.lazyMean_family_bound reduce it to the complete-background-oracle mean stated in the STATEMENTS file. The final source implication to prefixPrediction remains unproved. Its failed source hash and exact revision are retained in the receipt; the failing AspisRR338Mass module is absent from the final tree. This is a failed proof attempt, not a compiled obstruction or a claim that the corrected freshness fact is false.

Hand-back after these three distinct routes. The exact next deliverable is the source-specific reversion and coordinate-independence argument for the prefix strictly before the owning sampler, followed by the pointwise background-oracle averaged domination of PrestartLeafRead. Only after that bound compiles may the new term enter K3's same-boundary H1 closure and K4's integration/scalar estimate. The real program and the five terminal consumers remain out of scope.

## Validation

15 focused X22 host compile attempts, within the 40-compile budget. Five surviving modules have matching current-source exit-0 receipts. The final dependent module AspisRR338Law imports the other new definitions and kernels; each theorem has its own #print axioms audit. Only propext, Classical.choice and Quot.sound appear in successful evidence. Failed attempts' axiom output is not accepted evidence.

Every receipt is appended to RR-LEAN-ROUND276-RECEIPTS.json with module, source_sha256, exact git revision, attempt, exit, wall time, peak RSS, swap, cgroup cap, axiom output, path-list SHA-256 and the ordered relative LEAN_PATH. The environment is exclusively RR-LEAN-X22-LEAN-PATH.txt, SHA-256 efed1446fe8a3cfd4048312df824aded7296270866774dfb6a4f055c86cffe81. No old-format overlay was used. The overlay precedes the fresh campaign closure and the pinned base roots in every receipt.

Every launch checked HOLD and used the capped launcher with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0 after reservation admission. Peak RSS was 4840344 KiB; measured swap was zero. Only one lane compile was active at a time. Two seed-split elaboration attempts hit the default heartbeat limit; explicit intermediate means and a typed additive composition replaced the ambiguous elaboration, without raising limits. Other failed local attempts were index, namespace, carrier and arithmetic elaboration repairs. The full K2 attempt ended at the source mean inequality, not a resource failure. No limit was raised.

Existing dependencies, round-336 sampler results and round-337 negation evidence were reused. No unchanged source compile, full manifest replay, dependency rebuild, format check or unrelated runtime/adversarial suite ran. All started jobs completed; no round-338 background job remains.

Status: target not yet established.

landing check exits 0.
