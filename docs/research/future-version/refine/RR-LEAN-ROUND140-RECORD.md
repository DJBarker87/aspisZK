# Round 140 — STOP at fresh-view erasure

Status: target not yet established. Item 7 and obligation 12 remain OPEN.
The address-only principle in (1), with the invariances suggested in the
brief, does NOT imply (2) for Round139.removed. This round records a compiled
counterexample, not a fresh Hit-bound theorem. No actual-game probability,
client refinement, epsilon12, or endpoint is claimed.

## Scope and provenance

Read /Users/dominic/ZK/AGENTS.md in full (including security sections 1–8),
the complete Round139 lead review at the end of RR-LEAN-ROUND21.md,
RR-LEAN-ROUND139-RECORD.md including its hop table and eight STOP items,
AspisRR139FreshTape.lean, AspisGenericAdaptiveGuessing.lean and
AspisGenericGuessingView.lean in full. Read the privacy lead's
RR-FRESHTAPE-NOTES.txt outside the repository, read-only; it is not committed.
Its distinction between same-baseline removal and programming the public
values is material here. No Round139 compile was repeated.

Initial branch aspis/rr-lean-20261116, HEAD e650f98170b. Fetched origin and
merged origin/future-version before work: exit 0, already up to date,
origin/future-version 4e35ab815d4a8e50b404150937cc92f025e9da54.
Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e
(client-side prover change, owner-approved). No emission or external axiom
was used. All Lean changes are in one NEW file, plus new records and the
explicitly requested Round 140 master append.

## The structural condition and the failed implication

AspisRR140FreshTapeObstruction.lean:37 defines AddressOnly. The label is the
answer at tape position 1. For every pair of tapes equal off that position,
the program has identical publication, number of asks, shared/non-shared
classification sequence, and logged answers with that one position erased.
This is a structural execution noninterference condition, containing no
probability, suffix, Hit, cache projection or assumed conclusion. The
label's OWN logged answer must be excluded explicitly; requiring that answer
also to be invariant would forbid changing the label at all.

honest:22 has a fixed five-ask schedule and no branch on the hidden label:

1. source address 10 returns label0 = u[0];
2. source address 11 returns label1 = u[1];
3. salted leaf address label0.val returns a = u[2];
4. salted leaf address label1.val returns b = u[3];
5. parent address 20 + 4*a.val + b.val returns root = u[4].

The leaf addresses encode their salt values in this small finite model.
The parent address encodes BOTH leaf answers. Publish (label0,a,root): a
root plus the opening of leaf zero. det publishes just address label0.val
with value a, so det is nonempty. Hidden label1 occurs only in an address.
The remaining answers are their own fresh tape coordinates, including when
the leaf addresses coincide. honest_address_only proves ALL of the stated
structural invariances together. hidden_leaf_example proves that the
second leaf is genuinely Hidden on the distinct-label tape. This is a
real-shaped counterexample with a computed parent and published root, not
a program that publishes the hidden label.

Take the same baseline H=0, and fix u[0]=0, u[2]=0, u[3]=1, u[4]=0.
Compare only u[1]=0 versus u[1]=1. Both publications are (0,0,0), both
parent addresses are 21, and every nonlabel answer is identical. In the
first run the two salted leaf addresses coincide at 0; the last-write
honest cache at 0 is 1. In the second run the cache at 0 is 0.

Round139.removed DOES NOT simply use det's published value. Its definition
is `if (det pi i).isSome then complete c H i else H i`. Consequently it
returns 1 versus 0 at address 0 on these two tapes. That address is
DETERMINED, so querying it is NOT Hit. suffix_no_hit proves this for every
tape, and no_blind_factorization proves that this suffix answer cannot be
a function constant on equal-rest tapes. The SAME H is retained throughout.
Round139.hop23_point remains true: the completed and removed oracles agree
on this suffix. Neither oracle is blind to the hidden label.

There is also a distributional obstruction on the actual causal freshMean,
without postulating a finite-tape sampling law. Under its five independent
uniform Fin 4 answers, define E to mean publication.label0=0 and the
suffix's non-Hit answer differs from the published opening. The compiled
causal_joint_masses are

- Pr[label1=0 AND E] = 3/64;
- Pr[label1=1 AND E] = 0.

Each label value has the same uniform prior mass. An independent complete
view would give equal joint masses for these two values. The inequality is
compiled separately as unequal_joint_masses. The fixed-rest version has
non-Hit leakage mass 1/4 (erased_answer_mass).

This falsifies step (2) as a consequence of the proposed address-only
invariances. It does NOT establish that every strengthened, code-checkable
structural condition is impossible. In particular stable last writes at
determined addresses might repair this implication. No such fact is assumed
here, nor is `removed` changed to `programmed`, nor is Alias excluded or
conditioned away. The reference's determined-coordinate coverage conditions
would exclude the differing-answer overwrite; those remain STOP item 6,
not a discharged premise of this round. A future repair must prove its
additional structural requirement and its joint satisfier.

## Rereads, diagnostics and numerical units

All asks are renew-only under the unchanged Round139 interpreter. There is
no intentional cache-mode reread. Equal salts cause a collision between two
separately issued renew asks. renew_alias_witness proves Alias on tape 0
and no Alias on tape 1. Restricting merely to renew mode does not remove this
case. No Alias charge is derived in this round.

The structural condition does not force Hit to be zero: positive_hit_mass
proves that the fixed suffix guess of leaf address 1 has Hit mass 1/4 on the
same fixed-rest family. Thus the counterexample is not based on an empty
hidden set or a structure that makes every guess fail.

The program publishesLabel violates publication invariance, with its proof
compiled. It issues a label-address leaf read and publishes that label.
published_hit_mass computes its actual fresh Hit mass as 1 for a suffix
that reads the published leaf address. published_label_masses separately
computes label-naming mass 1, independent fixed-guess mass 1/4, and the
strict failure 1 > W*B/(|A|-W) = 1/3 at B=W=1, |A|=4, W<4.
branchesOnLabel violates the fixed schedule condition by making an extra
ask depend on the label. branching_violates_structure compiles that witness.

No final Hit-bound theorem or JOINT satisfier of all its premises is cited.
The required STOP occurs at step (2), before the address-to-windows map or
its event inclusion can be established. The real-shaped witness above
satisfies the entire AddressOnly condition and contradicts erasure; it is
not represented as satisfying an unproved final premise conjunction.
The source label-generation addresses would also need attention in any
whole-Hidden window map; no map for them is assumed here.

Rounds133/138 remain the sources for the windows-over-ALL-suffix-asks units,
including verifier-origin and submitted-proof windows:
W = 64*(C_H + k*2276439) + k*55815, B = 16*S_h*3*2^18,
|State|=2^256, with the explicit range W<2^256. Those constants are not
re-derived, and the false erasure implication is not replaced by a blind-
view independence hypothesis to apply fresh_block_guessing. No finite-tape
law is needed for the STOP: causal_joint_masses evaluates freshMean itself.
A general bounded-program finite-tape law remains unproved here.

## Statements, hypotheses and limits

RR-LEAN-ROUND140-STATEMENTS.md contains the full line-numbered definitions
and EVERY theorem statement. All theorems are finite MODEL diagnostics,
not source-helper refinements, composed security theorems or pin attachments.
The only carriers are Nat addresses, Fin 4 answers and their finite products.
Every quantified operand is data. There are no externally retained Prop
hypotheses; SameRest is explicitly defined and AddressOnly universally
quantifies its equal-rest premise. The existential factorization being
refuted is visible in no_blind_factorization, not hidden in a structure.

| Theorem in AspisRR140FreshTapeObstruction.lean | Line | Exact role / limitation |
| --- | ---: | --- |
| run_formula | 46 | Full five-ask fresh log/output, every tape; no cache-law claim. |
| honest_address_only | 51 | Entire AddressOnly conjunction for the real-shaped program. |
| cache_opened | 70 | Final opened-address cache = b on equal labels, otherwise a. |
| removed_opened | 78 | Same conditional answer in the removed oracle. |
| suffix_no_hit | 82 | The publication-selected opened-address read never is Hit. |
| suffix_answer | 87 | That non-Hit suffix sees the conditional cache answer. |
| tapes_same_rest | 96 | Two diagnostic tapes differ only at hidden position 1. |
| hidden_leaf_example | 102 | Joint nonempty det and genuinely Hidden second leaf. |
| renew_alias_witness | 109 | Collision/no-collision on the two diagnostic tapes. |
| no_blind_factorization | 115 | Refutes factorization constant on the hidden-label fibres. |
| erased_answer_mass | 126 | Fixed-rest non-Hit leakage mass 1/4. |
| positive_hit_mass | 135 | Fixed guessing suffix has positive Hit mass 1/4. |
| causal_joint_masses | 151 | Exact freshMean joint masses 3/64 and 0. |
| unequal_joint_masses | 159 | Those two actual causal-law masses differ. |
| publishing_violates_structure | 170 | Own-label publication violates AddressOnly. |
| published_hit_mass | 183 | Publication violator's actual fresh Hit mass 1; 1>1/3. |
| published_label_masses | 191 | Naming masses 1 and 1/4, formula's RHS 1/3. |
| branching_violates_structure | 212 | Label-dependent control flow violates AddressOnly. |

None proves the general fresh Hit bound. Nothing about the actual memoised
game is transferred. No successful full-premise satisfier or theorem is
asserted after the STOP.

## Validation and remaining work

All attempts and exact commands, source revisions/hashes, expanded X20
LEAN_PATH, exit, wall/RSS/swaps, limits/admission/HOLD-related script, stdout
and axiom output are in RR-LEAN-ROUND140-RECEIPTS.json. Source was committed
before each host compile, staged by write-new/rename under W/p0/rr only.
HOLD was checked immediately before EVERY launch, and by rr50-compile.sh.
One FV_CAP_G=8 fv_slot.sh scope at a time, MemoryHigh=6GiB,
MemoryMax=8GiB, MemorySwapMax=0; lean -j1 -M7000 -DElab.async=false.
Existing objs-x20 dependencies are reused by reference. No retired overlay,
package-wide build, manifest replay, external emission, Rust, Aeneas or SBF
job. Tiny finite enumeration is at most 4^5 causal answer tuples, with the
symbolic log/cache formulas proved first. No limit was raised.

Attempts 1/2 failed on local simplification/import/proof errors. Attempt 3
proved the real-shaped obstruction and fresh causal masses but left the
fixed-rest mass simplification unfinished. Attempt 4 compiled; attempt 5
adds the specifically requested positive-Hit and actual publication-violator
mass evidence. No unchanged compile was rerun; no memory failure occurred.
Attempt 5 proved the actual publication-violator Hit mass but failed on a
four-value filter cardinality in positive_hit_mass; attempt 6 closes that
tiny count with ordinary kernel-checked decide. No unchanged source was
recompiled.

Before each commit `df -h /Users/dominic` was checked: every reading exceeded
5GiB, with at least 84GiB available during the source commits. Nothing was
deleted. Host disk was confirmed at 98%, 48GiB free; footprint is a small
source, object and receipts, below 3GB. No keys or accounts were touched.

Out of scope: hop01 prefix form, hop12 and general hop34; STOP items 1–6 and
8; Alias and PreAny charges; attaching to the actual memoised game; the
concrete client program; obligations 11 and 13; joins; the endpoint. Item 7
is OPEN with the compiled obstruction above. Next deliverable: repair the
structural interface for determined last writes and prove its genuine joint
satisfier, before claiming blind-view factorization and the adaptive Hit
bound. Status: target not yet established.


Final compile: rr-r140-obstruction-6, target
AspisRR140FreshTapeObstruction.lean, source revision
3a3f26ecd3f3b652ad8fe6ff4233e9576fbf6c85, SHA256
90d22d2ca04b7ab7d45c517e580923f1c9df7680e64ea25f2d03286293696d24.
Exit 0; wall 20.04s; peak RSS 2013016KiB; swaps 0. All 18 #print axioms
outputs contain only propext, Classical.choice, Quot.sound (tapes_same_rest
uses only propext). Limits and admission receipts show no OOM or memory
pressure. No warning or failed declaration in the final compile. Reused
Round139 and Round137 evidence is explicitly separate from these new runs.
Landing review is recorded in RR-LEAN-ROUND140-LANDING.json, after committing
this evidence. Status: target not yet established.


Round 140 landing review: `review_landing.py HEAD origin/future-version`,
reviewed 8103296fa4f against a5fad8bfc0d, exit 0,
wall 0.538s. Exact output: RR-LEAN-ROUND140-LANDING.json.
Trial merge has no conflicts, no out-of-scope path, no unsound constructs,
no raised limits, no co-author line, one of one committed Lean files with
a clean exact-source X20 compile, and no exit-0 entry on that source showing
sorryAx. The sole non-additive path is the authorised master append. Failed
attempt axiom outputs are retained and are not counted as accepted proof
results. No X21/Pool credit is sought. No source changed after its final
compile. Status: target not yet established.
