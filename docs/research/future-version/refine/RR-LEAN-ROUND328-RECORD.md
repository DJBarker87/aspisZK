Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. FORMAT CHECK: the item-29 terminal theorem is absent, so its statement closure cannot be certified. A1 is delivered; A2 is partial before earliest-selector availability and event integration. A3 and A4 remain open.

Round 327 (`29237ee47ca`) was read first; no round-328 record existed. Its accepted results are reused without replay. `origin/future-version` was fetched and merged before proof work; the branch was already up to date. Nine new `AspisRR328*.lean` modules are added. No earlier Lean file, shared module, earlier premise or theorem is changed. The node-parametric residual definitions remain unchanged for the salt lane.

LEAD READING: RR_end_NK bounds EXTRACTION FAILURE in the presence of honest calls. It is NOT yet the redirect-resistance statement: that is carried by the terminal consumers, which bound the semantic residual events (accepted residual, terminal preimage, duplicate save, outside, raw reuse of honest roots). Until those are ported, the lane has no redirect-resistance result at the item-29 format, and RR_end_NK must not be described as one.

Contract text, owner decision 34, 25 November 2026: “each honest spend the attacker observes counts as one unit of attacker work, alongside each hash query and each submitted proof.” The count remains t = Q_H + k + n. The real program and any bit figure are out of scope.

A1 delivered. `AspisRR328Coordinate.lean` proves exact issued-read widths and the commit receipt's chronological coordinate under the supplied node interpreter, including cached answers. `AspisRR328Read.lean` derives each canonical call block's exact suffix, then proves that a preceding call's complete shared log is a prefix of the selected submission's log. This equality retains all earlier verifier reads. `submission_leaf_read` constructs the existing node-parametric LeafRead from the actual commit and received-answer receipt.

`AspisRR328Authentication.lean`, `indexed_candidate_reads`, derives all 22 actual owning reads on the specific completed instance named by the candidate event. Acceptance supplies the parsed paths and query vector through the same prefix-prover replay; well-formedness supplies the actual build. Authentication is performed under the prefix oracle and prefix collision complement. The full-execution budget and collision complement imply those local facts. Each output includes the exact instance, root, checked position and leaf address. No LeafRead or those four equalities is a consumer premise. Receipt: `rr328-authentication-1`, exit 0.

`AspisRR328Positions.lean`, `indexed_residual_all_positions`, joins those constructed reads to round 327's historical recovery. Its item-29 instance discharges the node grammar assumptions. For every pos : Fin 22 it derives an actual preceding-call visible opening with the same instance and position index(q,kind,pos). Compared with round 327's consumer, the event/leaf witness, pos bound, LeafRead and owner/root/address premises are removed; candidate and its completed instance remain the semantic case being analysed. The collision event, residual definition, quantified node and selected experiment are unchanged. Receipt: `rr328-positions-1`, exit 0.

A2 partial. `AspisRR328Owner.lean`, `indexed_residual_owner_visibility`, proves that each recovered opening is visible in the candidate's own call. It uses actual cross-call instance allocation and structured-save recovery, rather than root equality as an instance-uniqueness premise. `AspisRR328Inventory.lean` defines openingInventory directly from that call's explicit source opening events, derives its 66-position cap from callN_sourceBudget, and proves rawChoice(q) is included in its raw pullback, whose cardinality is at most 264. Folded fibres and repeated checked parents are retained. Receipts: `rr328-owner-2` and `rr328-inventory-1`, both exit 0.

`AspisRR328Count.lean`, `gameNKAt_length`, counts the complete issued log structurally over all constructors and an arbitrary terminal decision with its local verifier-read budget. `item29_all_cut_count` instantiates the original structural ASK budget and derives the total number of chronological read cuts <= Q, where

    Q = Q_H + 786507*n + 1111*(k+1).

This is the existing totalReadBound, not a redefinition of work. The count includes simulator and sampler reads, all verifier passes, duplicate reads and cache hits. No origin is silently excluded and there is no additional multiplication by k or by the number of eligible starts. Receipt: `rr328-count-2`, exit 0.

SIZE PREFLIGHT, before event integration. Define

    p = choose(264,22) / choose(262144,22),
    c = 2^100 * p,
    scannerCountCharge = Q * p = (Q*c) / 2^100.

`AspisRR328Size.lean` proves 0 < c < 2^-120 and Q*c < t for every positive t. Both binomials are evaluated through fixed-length falling products of length 22, not a recurrence in 262144. This sizes the conservative all-origin count envelope; no residual-mass bound is inferred from it. Receipt: `rr328-size-1`, exit 0. The exact compiled table in units of 2^-100 is:

| (Q_H,k,n) | Q | Scanner count envelope in units | t |
|---|---:|---:|---:|
| (0,1,0) | 2222 | 2222*c < 2222/2^120 | 1 |
| (0,1,1) | 788729 | 788729*c < 788729/2^120 | 2 |
| (2^40,2^20,2^20) | 1925388960855 | 1925388960855*c < 1925388960855/2^120 | 1099513724928 |

For orientation, c is approximately 6.0259473733e-37; the three unit values are approximately 1.3389655063e-33, 4.7528394458e-31 and 1.1602292551e-24. Both requested size-rule points are below the work line, even counting the verifier's and honest prover's own reads. These are sizes of the proposed count charge, not an established terminal or residual probability estimate.

`AspisRR328Scanner.lean`, `indexed_residual_call_scanner` and its item-29 instance, discharge round 327's rawChoice-coverage implication and derive ChainInside at every displayed actual challenge-read occurrence, with inventory cardinality <=264. This applies to an occurrence in an earlier verifier pass as well. The inventory is that of the completed owning call. The theorem does not show that this call is already complete before the earliest such read, identify that inventory with the earliest-read selector's chosen inventory, or apply a predictable-prefix probability law. Receipt: `rr328-scanner-1`, exit 0.

Stopped in A2 at precisely that chronological availability/selection obligation. The all-cut count and its size are proved, but the origin-aware earliest-read event inclusion and its integration are not. No inventory-availability hypothesis was added to a security consumer. The T/coins observable selector from the stable residual also remains explicit, without an unproved identification with each entry's root union.

A3 not delivered: no scalar terminal-only residual estimate at item 29 is established. The count-envelope table above is not substituted for it.

A4 not delivered, in the required order: reused_inclusion, reused_mass_composition, residual_bound_one, RR_end_one_collision_charged, RR_end_one_collision_duplicate_reuse remain absent as complete item-29 terminal consumers. Round 326's indexed helpers are reused, not renamed as complete ports. There is no budget-only final terminal statement, every-term terminal size expansion, three-row terminal size table or terminal comparison with t. Round 325's extraction-failure table is not substituted.

The intended terminal theorem concerns arbitrary adaptive CampNK n k adversaries, their direct reads and submissions, interleaved with n honest published model calls on one shared memoized oracle, with the stated honest-seed average. Its semantic arms must establish the historical-information coverage condition for accepted honest-root reuse. This round constructs that coverage at the selected submission boundary and concentrates it in one owning call, but leaves the earliest-read/probability join open. It does not establish redirect resistance or connect the theorem to the real program.

Hypotheses. Every full statement and source line is in `RR-LEAN-ROUND328-STATEMENTS.md`. Generic coordinate/shared-prefix/count helpers retain an arbitrary node and decision where their computation permits. Accepted authentication and residual consumers use decision(childrenNode node), because an arbitrary accepting decision need not authenticate a Merkle path; the item-29 instances select separatedNode. Width 66, head 18 and children-function injectivity are node grammar conditions discharged at item 29. The complete-execution first-read bound is an allowed query-count premise. Its clean-log complement selects the collision event already charged by the indexed composition. A displayed accepted block, Candidate and Instance select a local semantic case, not a constraint on all adversary submissions. The local commit/received antecedents in submission_leaf_read are derived by indexed_candidate_reads. Actual source opening budgets, structured saving and instance allocation are proved from genNK's code before use. The all-cut endpoint retains only the original structural AdvBudgetNK and injective-seed case; it does not charge all reads as structural ASK work. scanner_count_work's positivity is a numerical count-domain condition, not an adversary-content restriction. T and coins remain the existing observable parameters. No probability, entropy, transport, provider target, root uniqueness or chosen-inventory coverage premise is added.

Validation. 19 focused capped X20 attempts are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`, including 10 failures and their source-changing replacements. All nine current-source modules have matching exit-0 receipts. Each source was committed before compilation; no unchanged source was recompiled. Maximum peak RSS was 4836520 KiB; every attempt reports zero swap. Every scope used MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0, at most one lane scope at a time. The build host reservation was inspected and the lane footprint remained below 3 GB. Each receipt contains module path/source sha256, exact source revision, unique attempt, exit, wall time, peak RSS, swap, cap, axiom output, ordered relative LEAN_PATH and sha256 of committed `RR-LEAN-ROUND328-LEAN-PATH.txt`. All successful current-source #print axioms outputs use only propext, Classical.choice and Quot.sound. No limit was raised or memory kill occurred. Accepted predecessor evidence was reused, with no dependency rebuild, package-wide replay or unrelated regression. All started jobs completed; no background job remains.

A5 was performed last, compile-free, in `RR-LEAN-ROUND328-SCOPE.md`. Its first line records the missing terminal theorem. The delivered node-parametric/item-29 frontier is audited separately; no previous-format-free statement-closure certificate is claimed for an absent theorem, and no previous-format-free import-cone claim is made.

landing check exits 0.

Status: target not yet established.
