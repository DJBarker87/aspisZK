# Round 143 — retained-prefix sampling law (hop01)

The ONE deliverable is established at the MODEL level: the exact law between
plain SAME-oracle evaluation of prefix/honest/suffix and round142's cached
interpreter with the FULL prefix answer cache and an independent uniform
honest tape. All three logs and all three outputs are retained. The event
corollary composes the accepted round142 coupling with ONE Alias-or-PreAny
mass. This is not a concrete client refinement or an epsilon12 bound.
Obligation12 remains OPEN. Status: target not yet established.

## Provenance, reading and reuse

Started from 2b18289a69adb986251de70d91523c5f46999023 on
aspis/rr-lean-20261116. Fetched and merged origin/future-version FIRST,
before proof work: merge5a9a70b4bca40339a6be9ef04e5467d0ea8284ac, target
80bfb5ebc9dd94374ea96a27100d1c7fc2ff57c6, exit0. The shared tracking ref
advanced during work. Merged its round142 landing target
20002cedac4daa640521f06939dba813ae9d1084 at
9738a8c2206b6eef240e2ecc0e17461b3dbb3572, exit0; this added four unrelated
lead records and changed NO Lean source or environment. No unchanged compile
was repeated for that merge.

Read /Users/dominic/ZK/AGENTS.md completely (including security1–8), the
round142 lead review at the end of RR-LEAN-ROUND21.md with its limits and
(i)–(iv), round142 record and all five Lean files, round139's hop01 and hop
table, MemoizedProgramLaw and OracleResampling in full, OracleFiniteSupport,
round128's cache-aware HiddenHistoryTransport, round137's vector transport,
adaptive guessing and view law, and round141's Bounded/extend/finite_tape_law.
Read the privacy lead's RR-FRESHTAPE-NOTES.txt READ ONLY: full D1 cache,
arbitrary retained state, exact repeats, same H after publication, and
observer weights summing to1 for a normalized additive error.

Reference ported, NEVER imported: 24861b0d583:lean/PrivacyGame5.lean,
cached_expectation and prefix_expectation, including cached_congr,
eager_complete/congr and pipeline_congr. The local library has the
whole-program empty_oracle_law/exact_oracle_law, but NOT this independently
sampled honest-tape representation retaining the final completed oracle.
Round139.hop01 explicitly records that gap. Therefore the new theorem adds
the retained-final-oracle representation; it does not re-prove finite uniform
oracle resampling. The proof applies existing resample_cell, complete_resample,
complete_put_at, mean_comm, mean_const, and the round137 mean_vector_succ.
Round142.hop12_point and suffix_oracle are reused BY APPLICATION in off_bad;
no second coupling or suffix-oracle proof is made. Round141's finite-tape
pattern is applied with exactly its existing structural Bounded and extend.

Client pin aee17fea8c4c1a015fe04de70cef1a283be2519e unchanged
(client-side prover change, owner-approved). No Rust, emission, Aeneas,
external contract, client attachment, Pool/X21 or endpoint claim.
External privacy notes were not copied into the repository.

## Exact experiments and statements

RR-LEAN-ROUND143-STATEMENTS.md contains the FULL source, definitions, theorem
statements and binders, with file:line references and source SHA256. Every
result below is a mathematical MODEL theorem, not a source-helper theorem,
source-to-model refinement or release security theorem. Table/function/program
parameters are data, not hidden law certificates.

CompleteView is
  View I A R × View I A (Option O) × View I A Z.
The Option tag allows the existing round142 interpreter's abort to be visible.
For valid honest programs the actual publication is always some output.
Neither prefix state R, honest output O nor suffix result Z is required finite.
The suffix is an arbitrary adaptive Program selected by publication and R.
The rational test may inspect all three complete logs and outputs.

AspisRR143Bridge.lean:68 actual performs:
- r = eval H pre;
- h = eval H p (all asks are ordinary oracle reads, with NO modes);
- eval H (post (some h.output) r.output).
Prefix and honest share H; the suffix shares that SAME H too.

AspisRR143Bridge.lean:74 cachedGame performs:
- the very same prefix r = eval H pre;
- D1 = Round139.cache r.log, the FULL ordered answer cache;
- h = Round142.cached m S H D1 u p emptyOwn 0;
- suffix against complete (Round142.replay D1 h.log) H.
No prefix answer is dropped, no independent suffix oracle is introduced.
Shared RENEWs are answered by H. A prefix-hit honest RENEW in actual simply
reads H i. In cachedGame it reuses D1 i = some (H i), including repeats.
An intentional CACHE requires an earlier honest RENEW; a D1-only hit does
not make an invalid CACHE valid. This is exactly round142's semantics.

AspisRR143Bridge.lean:84 hop01 states, for EVERY rational complete-view test,
  mean_H test(actual H pre p post)
    = mean_H mean_u test(cachedGame m S H (extend default u) pre p post),
where H : I→A and u : Fin n→A are independently uniform. It has only these
Prop premises: Round141.Bounded n p and Valid m p (fun _ => False) 0.
Typeclasses: DecidableEq I, Fintype I, Fintype A, Nonempty A. S is arbitrary
fixed shared classification and m is the existing fixed-code schedule.
There is NO Alias, PreAny, no-repeat, disjointness, coverage, prefix-state
restriction, event inclusion or assumed sampling-law premise.

AspisRR143Transfer.lean:13 freshGame retains r, runs Round142.fresh from its
usual empty honest own table, then evaluates the suffix against
  i ↦ if D1 i = none then complete (freshCache S freshLog) H i
      else (D1 i).getD (H i).
It is exactly the oracle of round142.suffix_oracle, including D1's domain.
Bad (:23) is ONE disjunction of the existing Round142 Alias and PreAny,
evaluated on this fresh run. Shared RENEWs remain conservatively included.

AspisRR143Transfer.lean:54 event_transfer states for EVERY complete-view
predicate E, with EVERY hop01 premise visible:
  Pr_actual[E] ≤ Pr_fresh[E read on freshGame] + Pr_fresh[Alias ∨ PreAny].
Only one union mass occurs, so Alias is charged once. The theorem uses no
observer-coin law. It is the pointwise off_bad criterion followed by averaging,
not a hypothesis about event masses. A certain Bad mass makes this a valid
but vacuous bound; in particular a prefix-hit shared RENEW is still charged
by the inherited conservative event. Removing shared reads from that event
and obtaining useful charged bounds are NOT claimed here.

## CACHE bridge and complete hypothesis audit

AspisRR143Sampling.lean:28 Valid is the promised structural sufficient
condition. It traverses every answer branch. A RENEW adds its input to seen;
a CACHE requires its input in seen and validates every continuation with the
same seen. Starting seen is empty. It imposes no noncollision/freshness law.
It can be checked over the finite answer alphabet and finite program tree.

AspisRR143Validity.lean:12 valid_success proves that this condition forbids
CACHE misses in BOTH round142 interpreters for ALL H,D,u, with arbitrary memo
flag. Its generalized induction premise dom says every prior seen address is
in the current honest own table; empty seen/own discharge it immediately.
No answer-consistency premise is needed for success on arbitrary tapes.

AspisRR143Sampling.lean:36 plain_modes equates the whole log/output of plain
eval H p (with a some tag) to realModes, which returns an earlier own answer
at CACHE and reads H at every RENEW. Its generalized premises are Valid,
dom as above, and consistent: every earlier own answer equals H at its input.
The latter two are inductive invariants, discharged by empty seen/own in
hop01. This is a deterministic execution equality, not a distributional
assumption. realModes is the intermediate used by cached_expectation.

Other public statements / hypotheses (full binders in STATEMENTS):
- Sampling:102 sample_congr: sole premise complete D H = complete D K,
  a local extensionality criterion for the auxiliary sampler, proved by
  induction, not assumed in hop01. Applied on a coordinate already cached.
- Sampling:136 cached_expectation: Bounded n p only; arbitrary fixed D,
  earlier honest own, index j and rational test on log/output × final oracle.
  This holds even on invalid-CACHE abort paths (both sides use realModes).
- Prefix:23 eager_complete: no Prop premise, the baseline prefix cache
  completes back to its initial completed oracle.
- Prefix:29 eager_eval: no Prop premise, eager returns exactly ordinary eval.
- Prefix:35 eager_replay: no Prop premise, FULL log reconstructs its table.
- Prefix:70 prefix_expectation: Bounded n p only, arbitrary prefix with
  arbitrary R retained, arbitrary initial D and rational joint test.
  No prefix budget is required: pre itself is an inductive terminating Program.
- Bridge:19 sample_cached: sole premise says earlier shared entries in
  own-or-D agree with H. It identifies the auxiliary sampler, including its
  final table, with the EXACT round142 cached interpreter and replay of the
  full log. In hop01 this invariant follows from eager_complete, not a new
  assumption about the observer or the honest distribution.
- Transfer:28 off_bad: sole premise ¬Bad, precisely the excluded-event
  branch of the requested event transfer. Uses accepted round142 theorems.
- Evidence: valid, bounded, joint_satisfier, transfer_masses,
  transfer_instance and the three violators have no Prop premises.
  actual_point and bad_point have only arbitrary baseline/tape data.
No emission trust facts, product-law certificates, contracts, axioms or
structures carrying the requested conclusion were introduced.

## Joint satisfier and compiled masses

AspisRR143Evidence uses the LITERAL round142 seeded honest program and mode
schedule, with the original eight-element alphabet, sources, salted leaves,
parent and CACHE reread. honest seed=0; the CACHE is slot4, after both leaves.
Prefix pre first asks source0(seed0), then adaptively asks leaf(first answer),
and retains BOTH answers as state. Its full log has length2. The suffix asks
source0(seed0), retains its answer, and has log length1. The honest log has
length6. This is one common instance of the WHOLE premise conjunction:
Valid, Bounded6, finite/nonempty alphabet and addresses, adaptive prefix,
CACHE reread and nonempty suffix. No theorem is justified by separate
incompatible fixtures.

The test is score E, where E inspects all three log lengths, the prefix's
last logged address/answer against BOTH retained prefix values, the honest
publication's source label against prefix state, the suffix result against
that state, and the suffix's logged address/answer against its result.
It is a rational complete-view test, not just a publication marginal.
The proof computes actual pointwise and obtains the independently sampled
cached mass by the general ALL-TESTS law, avoiding enormous table enumeration.
Fresh mass is computed symbolically by one uniform tape atom, 1/8; the unused
coordinates sum to1 by mean_vector_succ/mean_const.

Compiled joint_satisfier (:40): actual mass1 and cached mass1, so both sides
of (3) agree exactly. transfer_masses (:72) and transfer_instance (:90) use
that SAME fixture/event: actual1, fresh1/8, Bad1, hence (4) is 1≤9/8.
PreAny is certain because the honest first source was asked by the prefix.
This deliberately tests the D1 correlation rather than assuming no PreAny.

Compiled diagnostics, with exact masses:
- independent_suffix_violator (:101), the one-bit SAME-baseline shape of
  exact_hop_34_false: baseline read=true followed by same read=false has
  mass0; independently replacing the suffix oracle gives mass1/4.
- dropped_prefix_violator (:123): prefix asks the honest address. Actual
  agreement mass1; round142 cached started EMPTY instead of D1 has agreement
  mass1/2. The example directly evaluates round142.cached, not a surrogate
  claimed uniformity premise.
- observer_weight_violator (:143): total prefix coin weight2, weighted event
  mass2, weighted comparison mass0; retaining normalized additive error1
  falsely asks for2≤1. Our event_transfer has NO observer coins, so no missing
  normalization premise occurs there. A fully homogeneous weighted version
  with ALL three masses scaled would remain valid without normalization;
  normalization is needed when importing an unscaled additive error bound.
Neither requested (2), (3) nor (4) is false under the stated experiments.
No failed statement was replaced by an extra hypothesis.

## Finite addresses and Bytes

The displayed complete-table means in (3) DO require Fintype I. They do not
postulate a uniform measure on all functions Bytes→State, or a Fintype Bytes.
For the actual Bytes-domain oracle, use the EXISTING
AspisV8R19.OracleFiniteSupport (read-only ported source), specifically
support (:13), restrict (:25), eval_restrict (:49),
finite_support_oracle_law (:58) and
finite_support_law_independent_of_fallback (:72).
Finite answer alphabet and a terminating adaptive Program give finite
potential query support over ALL answer branches. For this game take the
support of the whole composed prefix/honest/suffix program, retaining logs
and prefix state in its output; include every reachable honest publication
and prefix state in choosing suffix continuations. Restrict to that finite
subtype, apply hop01 there, and read the original addresses back through
mapView Subtype.val. eval_restrict gives the exact original-address execution;
finite_support_oracle_law identifies that same lazy law and proves fallback
independence. All honest/fresh/prefix paths must be included, not only one
realized trace. This is the existing reduction, not a new measure assumption.
Attaching the concrete client Program, its complete support and real
Bytes/State encoding is still the explicitly out-of-scope client obligation.

## Validation, resources and receipts

RR-LEAN-ROUND143-RECEIPTS.json retains EVERY capped attempt, command, source
hash, source git revision, exact X20 LEAN_PATH, exit, wall time, peak RSS,
swaps, admission/reservation, limits, memory events and complete axiom output.
The collector only reads existing receipts and source history; it never
launches a compiler. Every revision field is a real git revision. Complete
final source statements and SHA256 are in STATEMENTS.

Each launch checked p0/HOLD immediately before fv_slot.sh and inside the
compile script. No HOLD was encountered. One capped scope at a time,
FV_CAP_G=8, MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0. Command in each
receipt: lean -j1 -M7000 -DElab.async=false, rr/objs-x20 FIRST, followed by
the exact rebuild-x20/final/lean_path_verifier_bind.txt path. The existing
rr50-compile.sh stages each olean as .new before rename. Source staging also
writes .new before rename. All host task writes are within W/p0/rr except
the mandatory fv_slot.sh receipts at its fixed W/receipts location.
No missing object was encountered; nothing was rebuilt to fill one.
No object tree was copied, no retired overlay used, no package replay,
Aeneas/Rust/SBF gate or uncapped local Lean build was run.

All six final sources have clean exact-source X20 compiles. The 22 public
axiom audits use only propext, Classical.choice, Quot.sound or subsets.
Failed attempts remain visible (no axiom output from them is credited):
local elaboration/rewriting, disambiguation of the seeded honest/run names,
finite tape tail simplification and two tiny indicator normal forms.
Evidence5 adds the missing bad_point audit after Evidence4's successful
compile; it is a source/evidence change, not an unchanged regression.
There was no resource kill, cap increase, changed mathematical conclusion,
large arithmetic normalization, or full unchanged regression.

Final target receipts and metrics are tabulated below from the retained
receipts. Swap0 on every attempt; no cgroup OOM or maximum event.

| Target / final attempt | Source git revision | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| AspisRR143Bridge.lean / rr-r143-bridge-3 | e3f449c237f54f07f12bbfe7c3d3ee5a5dc335ce | 0 | 0:01.05 | 1934216 | 0 |
| AspisRR143Evidence.lean / rr-r143-evidence-5 | 58162c11f566a376c5afdb72643389ef1bc17028 | 0 | 0:02.24 | 1932728 | 0 |
| AspisRR143Prefix.lean / rr-r143-prefix-2 | ef94f5a8d2a28912d231816720738657efb87ea8 | 0 | 0:01.03 | 1935652 | 0 |
| AspisRR143Sampling.lean / rr-r143-sampling-4 | 7aa21483238e2c45ddce751a32b84ee2fccb063e | 0 | 0:02.24 | 1924256 | 0 |
| AspisRR143Transfer.lean / rr-r143-transfer-2 | ee35238965e938f11280f85588a41c8261d91a68 | 0 | 0:01.02 | 1934284 | 0 |
| AspisRR143Validity.lean / rr-r143-validity-1 | d4d8024ad98ba6651947fdf8e8be68766f809c4c | 0 | 0:01.83 | 1923728 | 0 |

Host disk read at evidence2:89% used,194GiB free after the other session’s cleanup; lane footprint108MiB. Mac checks before source commits showed164GiB free. The first merge preceded the first Mac disk check; this procedural miss is recorded. Every subsequent source/record/merge commit has its prior df check. No files, keys, wallets, accounts, funds or authorities were deleted.

Only new Lean and round143 record/evidence files, plus the expressly requested append to RR-LEAN-20261116.md. No older proof source is edited.

Out of scope: lifting Round141 Hit and first-touch to moded programs (owed, next); bounds and routing of Alias/PreAny; concrete client/program/constants attachment; obligations11 and13; joins; endpoint; ideal-publication hop (not needed for obligation12, as settled in round142).

Remaining item12 blocker: the moded Hit/first-touch lift, useful same-space Alias/PreAny bounds and routing, and actual event/window/B/W/client attachment. Next deliverable: the moded Hit/first-touch lift. Obligation12 stays OPEN. Status: target not yet established.

## Landing review

Ran review_landing.py HEAD origin/future-version on
6b82cff074d89e3d7e737ce54a5493e622fbcf2c against
b86412097971e829cd171f9f24262bfb29ba0b5c, exit0, wall0.777617s.
The tracking target had advanced again; its changes since the second merge
are unrelated borrow/stack/amount fixture sources and records. No existing
RR dependency or X20 path changed. The trial merge is conflict-free.
Exact output is RR-LEAN-ROUND143-LANDING.json. It reports six of six clean
exact-source X20 compiles, no unsound constructs, raised limits, missing
source hashes, co-author lines or exit0 entries on committed sources showing
sorryAx. The only non-additive path is the authorized master record append;
no out-of-scope path is brought by the trial landing. X21/Pool credit is not
sought. All 17 attempts are retained; six final targets are green, with
22 public theorem audits. Failed-attempt sorryAx output is historical error
evidence only and has no clean-success credit. The final record/receipt-only
commit changes no validated Lean source and requires no new compile.
Final Mac disk check:164GiB available. Status: target not yet established.
