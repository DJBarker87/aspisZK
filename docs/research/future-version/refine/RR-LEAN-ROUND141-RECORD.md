# Round 141 — first touch against programmed; fresh experiment only

Status: target not yet established. Obligation 12 stays OPEN. This round
establishes a fresh-experiment model result, not a probability in the actual
memoised game, source refinement, epsilon12, or endpoint.

## Provenance and scope

Initial HEAD 1643787ca41564132aad0b63d96cc8f2bdd9b31a on
aspis/rr-lean-20261116. Fetched origin, then merged origin/future-version
8ad61896d77a92be7e43678387c0e5090cd853e6 before compiling. Merge commit
46de474607f193847ab562277a7f887328a242d1 exited 0.
Read /Users/dominic/ZK/AGENTS.md completely, the complete required Lean files,
Round140 record and final lead review, and the privacy lead's external notes
read-only. The external notes are not committed. Client pin remains
aee17fea8c4c1a015fe04de70cef1a283be2519e (client-side prover change,
owner-approved). No client, Rust, emission or external contract is used.

All Lean files are NEW. The only existing record changed is the expressly
requested Round 141 append to RR-LEAN-20261116.md. Historical definitions in
Rounds139/140 are untouched. Round141.first_touch_hit_alias supersedes the
removed-oracle proposal for this comparison; Round141.AddressOnly supersedes
the single-label condition when more than one answer/coin is a carrier.
The old removed counterexample remains true and is not relabelled as false.

## Claims and exact premises

RR-LEAN-ROUND141-STATEMENTS.md preserves the FULL line-numbered source of
every new definition and theorem, including all quantifiers and hypotheses.
Every result here is a mathematical/model theorem. None is a source-helper
refinement or a theorem attached to the release artifacts.

AspisRR141Programmed.lean:

- first_touch: for arbitrary honest view r and arbitrary adaptive suffix,
  completed-cache and programmed runs are equal, including their FULL logs,
  unless the PROGRAMMED run touches Hidden or Mismatch. Mismatch means
  det(pi,i)=some a but cache(i) is not some a; in particular, a missing cache
  entry counts. Only Prop premise: the stated no-touch branch. No coverage,
  cache correctness, suffix blindness or sampling assumption is used.
- Coverage is structural on the honest fresh run/program and det. Every
  det(pi,i)=some a has a non-shared actual read (i,a) in that run's log.
  Consequently determined/shared domains are disjoint. Its isSome iff
  witnessed-determined-read clause records domain coverage both ways.
  There is no second independent determination mask: the reverse direction
  from a witnessed det value to its domain is immediate. It does NOT say
  that every renew answer at a determined address equals det's value.
- cache_of_read: a witnessed non-shared read fixes that address's final
  cache value on a log with no Alias. Premises: actual read, non-shared,
  and no Alias; proof uses nodup of non-shared address occurrences.
- mismatch_alias: under Coverage, a determined mismatch implies Alias.
  Uses ONLY the forward det-to-actual-read direction of Coverage and its
  non-shared clause. This proof does not need the reverse domain clause.
- first_touch_hit_alias: for every tape and full adaptive suffix, equality
  of the two runs OR Hit-against-programmed OR Alias. Only retained Prop
  premise is Coverage. Alias is a separate disjunct. The logical case split
  in the proof is not conditioning any probability distribution on no-Alias.
- AddressOnly allows a SET of prover-coin coordinates and a SET of tape
  positions. SameRest fixes all other coordinates. It requires identical
  publication, ask count, shared-classification sequence and noncarrier
  logged answers. It permits addresses to change, excludes carriers' own
  tape answers from the last invariance, and mentions no suffix, bad event,
  cache or probability.
- programmed_blind: under AddressOnly and SameRest, the suffix's whole
  programmed run (log AND result) is identical. The baseline H is held in
  rest; the suffix can depend on the publication and independent retained
  state/coins. Uses publication invariance, not a hypothesised blind view.
  No coverage direction is needed for blindness.

AspisRR141WindowGuessing.lean and AspisRR141FreshHit.lean:

- window_hit includes membership of a value in the complete window list in
  the generic hits event. window_list_bound derives the bound from
  adaptive_guessing. Repeated windows consume budget, and no coordinate is
  resampled. Premises: list length <= W, W < |A|; finite nonempty alphabet.
- hidden_window_bound combines a structural per-address carrier map with
  this bound. Its independent-view data and normalized nonnegative weights
  are explicit; it is an intermediate model lemma, not an attachment.
- touched_log proves that touched is exactly existence of a bad address in
  the full eval log, for arbitrary adaptive Program.
- fresh_hit_bound is the FINAL bound: normalized nonnegative rest weights,
  one uniform independent block Fin B -> A, explicit coin/tape placement
  functions respecting SameRest, AddressOnly for every baseline/rest, the
  structural Hidden-to-carrier-window map, a W-window budget for the whole
  programmed suffix and W < |A| imply Hit mass <= W*B/(|A|-W).
  The full statement in STATEMENTS lists every parameter. These are the
  named preconditions of the brief, not an assumed independence or event
  probability conclusion. Publication/whole-suffix blindness is DERIVED
  with programmed_blind inside the proof. H and suffix state may vary with
  rest, never with the independent block. Coverage is not needed for this
  numerical Hit theorem; it is used in the separate first-touch/Alias hop.

AspisRR141FiniteTape.lean:

- Bounded n p is a structural worst-case ask bound, including shared asks.
- finite_tape_law: uniformly sample Fin n -> A once, extend by any default,
  then run fresh; for every rational test the expectation equals freshMean
  if Bounded n p. Shared asks use the SAME H and discard their dummy tape
  coordinate, early termination discards the unused tail. Premises: the
  structural bound and finite nonempty answer alphabet. No infinite uniform
  tape law, posterior uniformity or independence of H is assumed.

AspisRR141TwoKinds.lean:

- two_kind_window_bound: for two independent blocks of alphabets A and K,
  a blind full suffix run whose Hidden/bad addresses have a window of either
  kind has bound W1*B1/(|A|-W1) + W2*B2/(|K|-W2), with separate budgets and
  range conditions. This is pointwise in independent rest; normalized rest
  averaging preserves it. No encoding between types or equality of sizes.
  It uses window_list_bound per kind and adds the two masses. The fixture
  below uses coins and answers of literally the same Fin 8 type, so the
  single combined-block final theorem applies directly without an encoding.

W counts windows over ALL suffix asks, including repeats and hypothetical
asks after first Hit in the programmed simulation. B counts independent
carrier coordinates, not honest addresses or oracle reads. The concrete
work conversion and RR units are reused from Rounds133/138, NOT re-derived:
W_total=64*(C_H+k*2276439)+k*55815, B=16*S_h*3*2^18, |State|=2^256,
with W_total<2^256. This round does not attach those actual-client constants
to its finite fixture or to the actual memoised game.

## Joint satisfier, collisions and diagnostics

AspisRR141Seeded.lean keeps Round140's five-ask shape: two label sources,
two salted leaves, a parent addressed by both leaf answers, a published root
and opening of leaf zero. Source addresses now contain a seed coin and a
source tag. Leaf/parent/source constructors have disjoint tags. The alphabet
is Fin 8 instead of Fin 4 so B=3,W=1 yields a non-vacuous 3/7 bound.
Publication is (label0,opened,root), independently of the seed/hidden block;
seed dependence occurs only in addresses. det publishes leaf(label0)=opened.

The hidden independent block is seed, tape[1], tape[3]. Rest is tape[0],
tape[2], tape[4], with H fixed. Carrier slots {1,3} are PRIVATE/nonpublished
TAPE POSITIONS; they are not a redefinition of Round139.Hidden addresses.
In particular tape[3] remains a private independent renew answer even when
its address aliases the determined opened leaf. No Alias-conditioned law is
used. The full run formula proves chronology: source addresses have the
coin window; a Hidden leaf has tape[1]'s label window, read at position 1
before that leaf at position 3; the parent has tape[3]'s answer window, read
at position 3 before that parent at position 4. The opened leaf is determined.
This covers BOTH sources, every hidden leaf and the parent together.

address_only, coverage, rest_product and window_map prove these structural
premises universally, including colliding tapes. blind is the whole-log
programmed-blindness instance. source_hidden checks the source explicitly.
collision_is_alias checks Round140's colliding values label1=label0=0,
opened=0, other leaf answer=1 in the seeded program, for EVERY seed.
programmed_opening and repaired_joint_masses show the programmed opening is
always det's published value, including that collision. The historical
causal_joint_masses concerned removed and does not contradict this result.

AspisRR141JointEvidence.lean supplies the whole-premise witness:

- honest_bounded: all seeds/all answer branches use five asks.
- joint_sampling_law: for EVERY rational test, independent rest/block
  averaging equals uniform seed followed by the actual causal freshMean.
  Its packing equivalence is just a permutation of six coordinates;
  finite_tape_law then identifies the five answer coordinates with freshMean.
- source_guess_hit: the one-window suffix guessing source(tag0,seed0)
  touches Hidden exactly when seed=0, for EVERY answer tape.
- positive_hit_mass: that actual causal fresh Hit mass is 1/8 > 0.
- seeded_bound: instantiates fresh_hit_bound, with all hypotheses proved,
  and computes the bound as 3/7. The proof uses the final theorem, not the
  already computed 1/8 mass to establish the requested bound.
- causal_programmed_joint_masses: both replacement joint leakage masses
  (hidden label 0 and hidden label 1) are ZERO under uniform seed and the
  actual causal law, instead of the removed-oracle masses 3/64 versus 0.
- suffix_window_budget and joint_satisfier explicitly conjoin coverage,
  AddressOnly, product-coordinate placement, the whole-Hidden window map,
  W=1 budget/range, five-ask bound, final 3/7 bound and exact 1/8 mass.

AspisRR141Violators.lean compiles all three diagnostics with masses:

- unread_breaks_coverage / unread_diagnostic / unread_difference_mass:
  det names address 1 although the prover makes no read. Coverage fails;
  there is no Alias and no Hidden address, but programming changes the suffix
  answer with fresh mass 1. Mismatch includes the missing cache, so the
  unconditional first_touch theorem itself remains valid.
- publishing_breaks_address_only / publishing_masses: Round140.publishesLabel
  fails the SET-valued AddressOnly publication conjunct. Its actual causal
  Hit mass remains 1 > 1/3 at B=W=1, |A|=4. The unchanged historical mass
  theorem is reused by application; its original compile was not rerun.
- public_source_breaks_map / public_source_masses: a public constant source
  fails the whole-Hidden carrier map, with actual fresh Hit mass 1 > 1/7 at
  B=W=1, |A|=8. It is not a counterexample to the map-conditional theorem.

No step (1)-(4) was found false under the stated structural premises. The
violators fail the indicated premise; none is hidden by a no-Alias condition.

## Validation and remaining obligations

Exact commands, SHA256, matching committed source revision, exit, wall time,
peak RSS, swaps, full expanded X20 LEAN_PATH, limits/admission/reservation,
and every #print axioms output are preserved in RR-LEAN-ROUND141-RECEIPTS.json.
RR-LEAN-ROUND141-COLLECT.py is read-only receipt collection, never a compiler.
Some command revision labels were accidentally descriptive/non-revision
strings (notably programmed-3's 165000); these are preserved verbatim. The
collector independently matches the printed SHA256 to committed git blobs
and records the exact source revision. No evidence is based on those labels.

Every host launch checked HOLD immediately before fv_slot.sh and again in
rr50-compile.sh; one capped scope at a time, FV_CAP_G=8, MemoryHigh=6GiB,
MemoryMax=8GiB, MemorySwapMax=0; lean -j1 -M7000 -DElab.async=false. X20 overlay
W/p0/rr/objs-x20 precedes the exact rebuild-x20 path. Dependencies were reused
by reference. No retired overlay, package-wide replay, raised cap, memory
failure, Rust/Aeneas/SBF job, emission import or raw kernel reduction of a
large generated term. Proof attempts changed source after each failure;
no unchanged compile or successful target was rerun.

Mac disk checks before source/record commits all exceeded 5GiB free
(168GiB during source work, 163GiB before the landing-record commit);
no file was deleted. The initial merge was performed before the first disk
reading; subsequent readings establish ample remaining capacity. Host disk
was 98%, 48GiB free; the entire lane directory was about 105MiB. No keys,
accounts, funds or authorities were touched.

Out of scope: hop01 prefix form; hop12 and the Alias and PreAny bounds;
intentional cache-mode rereads; attaching to the actual memoised game;
the concrete client program; obligations 11 and 13; joins; the endpoint.
No probability in the actual game is claimed. Obligation 12 remains OPEN.
Next deliverable: the next lead-assigned fresh-chain attachment, with Alias
and PreAny kept as separate charged terms and no endpoint claim.
Status: target not yet established.

## Final focused validation receipts

All eight final targets exited 0 in X20. All 37 public theorem audits use
only propext, Classical.choice, Quot.sound or subsets. There are 21 attempts
in total: 13 local elaboration/proof-API failures, eight successful final
exact-source compiles. Each (target,source hash) was compiled once. Failed
axiom outputs are retained and are not credited. No source changed after
its final successful compile. Warnings in three final modules are unused
tactic/simp-argument warnings only. All swaps are zero.

| Target / final attempt | Source revision | Wall s | Peak RSS KiB | Swap |
| --- | --- | ---: | ---: | ---: |
| AspisRR141FiniteTape.lean / rr-r141-finite-3 | 1c0f3a4223eb | 0:01.18 | 1907592 | 0 |
| AspisRR141FreshHit.lean / rr-r141-hit-3 | 46da626d5f32 | 0:01.21 | 1909460 | 0 |
| AspisRR141JointEvidence.lean / rr-r141-joint-3 | b23f8c3f893b | 0:01.52 | 1923948 | 0 |
| AspisRR141Programmed.lean / rr-r141-programmed-3 | c79b3d22cafa | 0:01.29 | 1906284 | 0 |
| AspisRR141Seeded.lean / rr-r141-seeded-3 | 472fd55adf01 | 0:01.73 | 1916260 | 0 |
| AspisRR141TwoKinds.lean / rr-r141-two-kinds-2 | a4fe036cd2cb | 0:01.23 | 1911528 | 0 |
| AspisRR141Violators.lean / rr-r141-violators-1 | d4679e6e4ff6 | 0:01.35 | 1912524 | 0 |
| AspisRR141WindowGuessing.lean / rr-r141-windows-3 | 40855c874553 | 0:01.34 | 1915064 | 0 |

Exact full source revisions and hashes are in RECEIPTS and STATEMENTS.
Final JointEvidence SHA256:
768a1a1250aa269b22fad17c71504fb9af50c47771c11bc6d3fb0da1bf057c58.
Landing review is recorded separately after committing these artifacts.
Status: target not yet established.


Round 141 landing review: `review_landing.py HEAD origin/future-version`,
reviewed 2895220441a2c1f739eb96e8840994077ce638dd against
257374334c34fd228dc5e15a906ec3c98808421a, exit 0, wall 0.867s.
Exact output: RR-LEAN-ROUND141-LANDING.json. It reports eight of eight
exact-source clean X20 compiles, no unsound source constructs, raised limits,
out-of-scope paths, missing source hashes, co-author lines or exit-0 entries
on committed source containing sorryAx. The sole non-additive path is the
authorized master append. X21/Pool credit is not sought.

The shared origin/future-version tracking ref advanced during this run;
review used the then-current target above. The four required imported source
files and the X20 environment directory have no diff between HEAD and that
target. The initial merged revision is recorded above from the merge's exact
second parent. No imported proof source changed and no unchanged compile was
rerun. The final commit after this review adds only its receipt and record.
Status: target not yet established.
