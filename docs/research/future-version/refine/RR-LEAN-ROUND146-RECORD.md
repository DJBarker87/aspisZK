# Round 146 — final transcript-dependent modes and MEMO chain

The one deliverable is complete at the MODEL level. Round146.Code carries
RENEW, CACHE or MEMO at each ask node; continuations may select later modes
from earlier answers. The final interfaces prove complete-log/output coupling
off non-shared Alias or PreAny, the SharedAgree suffix formula, structural
Valid and plain evaluation, exact retained-prefix sampling for every rational
complete-view test, and event_transfer with ONE Alias-or-PreAny union mass.
No probability bound on any event, source refinement, client attachment or
security endpoint is established. Obligation 12 stays OPEN.
Status: target not yet established.

## Provenance and supersession

Initial HEAD4106835567ad1c00990580e5d307e704eb2a9a8f, branch
aspis/rr-lean-20261116. Fetched origin/future-version and merged FIRST:
42ebd955cea0b752f4a453c0af6a08284e5dae6b, target
90021d1f55407943c47bcc593163013aa258c603, exit0. The Mac df check immediately
before the merge showed164GiB available; each subsequent commit also had its
prior df check, always164GiB. The tracking ref advanced during this work;
landing review below uses its recorded exact target. No old proof was edited.

Read /Users/dominic/ZK/AGENTS.md completely, including security sections1–8;
the full lead reviews142–145 at the end of RR-LEAN-ROUND21.md; all round142,
143 and145 Lean files and their records; the privacy lead's
/Users/dominic/aspis-lead-infra/RR-FRESHTAPE-NOTES.txt read-only. Reference read
with git show, NEVER imported: codex/pv-ptheory-20261118 at
0e09424226d6b6d7a1fcba34f31d278d8d88d2a4:lean/PrivacyGame5.lean, Tree near20,
fresh near274, and adjacent real/cached/sharedTree definitions. External notes
were neither edited nor committed. No Rust, emitted Lean, Aeneas library,
client code or pin is changed. This lane claims no Pool/X21 credit.

Round146.Mode/Code, run/fresh/cached, Alias/PreAny, Valid/plain_modes,
actual/cachedGame/freshGame/Bad, retained_sampling and event_transfer
SUPERSEDE the corresponding round142/143/145 interfaces for subsequent mixed
mode work. SharedAgree/prefix_agrees and replay are the actual round145/142
definitions/theorems reused by abbreviation/application. Earlier interfaces
remain unchanged and valid for their original types. The round139–145 files
and records are untouched; the sole existing-file edit is the requested
Round146 append to RR-LEAN-20261116.md.

## Definitions and why the generalisation works

Code is a terminating adaptive tree, not a fixed Nat→Mode schedule. Each ask
has its own mode and address; its answer continuation supplies the entire
remaining tree, including termination, addresses and modes. Modes can depend
on ANY earlier answer for this round's coupling and sampling results. No
extra dependence restriction was necessary, hence there is no requested
restriction-violator counterexample to compile. Failed proof elaborations
in the receipts do not constitute mathematical counterexamples.

The implementation uses two transparent layers. Core.Code generalises the
accepted RENEW/CACHE interpreter to per-node modes. Round146.lower compiles
three-mode code to that core by maintaining the honest own DOMAIN on each
answer branch. It introduces no asks, padding or extra coordinates. The
public run in Semantics is an independent direct three-mode definition;
run_lower proves its equivalence to the expansion for arbitrary prior own,
under the exact own-domain invariant. direct_fresh/direct_cached discharge
that invariant at empty own, INCLUDING invalid-CACHE aborts. No prefix table
is used by lower's membership test or run's MEMO-hit test.

CACHE returns own(i), or aborts with none and the preceding log if missing.
MEMO returns own(i) when present; otherwise it executes a RENEW and records
the answer. A successful ask advances the tape index once, even CACHE/MEMO
hits and shared asks; the corresponding unused tape coordinate is discarded.
RENEW always records its answer. In fresh, a non-shared RENEW uses u[j]; in
cached, it reuses own(i) or D(i), else u[j]. Shared renewals use H. Thus the
literal old fixed schedule has identical tape positions, logs and failures.
An own hit is the most recent honest answer, including any later RENEW at
that address, rather than necessarily the first answer.

The event decisions are explicit:

| Ask situation | Alias raised by THIS ask | PreAny raised by THIS ask |
| --- | --- | --- |
| First-touch MEMO at prefix address, non-shared | no: own is empty | yes: D is populated |
| MEMO at earlier RENEW address | no: own hit, compiled CACHE | no: own hit |
| RENEW at earlier MEMO first-touch address, non-shared | yes: own is populated | iff D is populated |
| Any shared ask | no | no |

MEMO first touches join the collision-charged RENEW subsequence; MEMO hits
and CACHE hits do not. Prefix entries NEVER substitute for an earlier own
read. Valid is structural on ALL answer branches: CACHE requires seen(i),
RENEW adds i, MEMO requires no previous read and adds i on a first touch.
valid_cache/valid_renew/valid_memo expose these equations; Valid carries no
execution equality, event exclusion or probability. In the actual game every
mode is just an ordinary oracle read. erase_lower and actual_plain show
that actual is EXACTLY round143.actual on erase(code). plain_modes proves
the moded-real interpreter equals that plain evaluation under Valid.

For the NEXT Hit lift, record without proof: mode selection must not depend
on a carrier value. The structural control/AddressOnly condition must retain
mode choice when varying the independent carrier block with Rest fixed, as
well as the required publication/control information. This round proves no
such condition or Hit theorem. Its answer-dependent fixture is evidence for
this round's unrestricted chain, not evidence for that future premise.

## Full statements, hypotheses, reuse and theorem scope

RR-LEAN-ROUND146-STATEMENTS.md contains the COMPLETE numbered source of all
12 modules: every definition, theorem statement, binder, proof and SHA256.
Its file:line references are the statement inventory for EACH theorem.
Every new result is a mathematical MODEL theorem. None is an emitted-source
helper, source-to-model refinement, composed security theorem or attachment
to the release artifacts. There are no new contracts, opaque axioms or trust
facts, and no structures carrying the conclusion.

- Core.cached_fresh_safe and Core.hop12_point generalise round145's common
  induction to per-node modes. Premises are exactly no-Alias and no-PreAny
  on the FRESH run; generalized own/j are arbitrary. No Valid or prefix
  consistency premise. Equal answers choose equal continuations and hence
  equal next modes. The two excluded events concern non-shared RENEWs only.
- Core.shared_answers assumes only earlier shared own entries equal H;
  full_log_completion discharges that invariant at empty own. They generalise
  round142's proofs; replay_overlay is reused unchanged by application.
- Core.prefix_untouched assumes no-PreAny and the inductive invariant that
  prior non-shared own entries avoid D. Core.suffix_oracle discharges the
  latter at empty own, and takes exactly SharedAgree, no-Alias, no-PreAny.
  Its conclusion is D(i).getD(H i) on dom D, completed freshCache elsewhere.
  SharedAgree is necessary as shown by the unchanged round144 obstruction;
  prefix_agrees is the accepted round145 theorem, applied without a new
  prefix hypothesis. Arbitrary non-shared D entries may disagree with H.
- Core.plain_modes uses Valid plus seen-to-own inclusion and consistency
  of earlier own answers with H; both invariants are discharged from empty
  own in the top plain_modes and hop01. No prefix entry validates CACHE.
- Core.sample_congr has the completed-table equality as its extensionality
  premise, proved/applied only to already cached coordinates in sampling.
  Core.cached_expectation and prefix_expectation have only the ask bound,
  no Valid or bad premise, since both sides preserve invalid aborts. They
  generalise the round143 inductions, reusing resample_cell,
  complete_resample, complete_put_at, mean_comm and mean_vector_succ.
  The actual prefix eager/eager_complete/eager_eval/eager_replay are reused
  from round143 by application, without rebuilding unchanged proofs.
- Core.sample_cached assumes only shared consistency of own-or-D. Core.hop01
  derives it from eager_complete on the actual prefix, then applies the
  sampling/prefix results and plain_modes. Core.off_bad applies the new
  pointwise coupling/suffix and the OLD prefix_agrees; Core.event_transfer
  averages off_bad after exact hop01, with one union term.
- Round146's top hop12_point, suffix_oracle, retained_sampling and
  event_transfer are APPLICATIONS to lower, with MEMO included. Exact law
  premises: DecidableEq I, Fintype I, Fintype A, Nonempty A, Bounded n p,
  Valid p emptySeen. Prefix/honest/suffix output types need not be finite.
  The prefix is arbitrary adaptive code with arbitrary retained state, and
  the suffix depends on that state and Option publication. The test inspects
  all three logs/outputs. No coverage, independence, event probability,
  prefix budget or mode/carrier-obliviousness premise was added. Event
  transfer has the same premises and an arbitrary complete-view event E.
- Embedding.fixed preserves each old mode/slot, for EVERY old fixed schedule
  and adaptive Program. erase_fixed/fixed_run/fixed_event/fixed_valid/
  fixed_bound prove exact erasure, execution, events, validity and bounds.
  fixed_coupling applies the accepted Round145.hop12_point through those
  identities. Generic adaptive code cannot be represented by one old fixed
  schedule (round142's accepted adaptive_mode_rejected); hence its new core
  inductions are necessary. This is not an asserted old-theorem import for
  a larger type it did not quantify over.
- erase_lower, valid_index and the Valid equations have no Prop premise.
  run_lower's sole Prop premise is own-domain equality; it proves expansion
  correctness, not a condition on an external oracle. direct_fresh/cached
  discharge it. All evidence/embedding theorems have only the visibly listed
  data/invariants; fixture validity, bounds, mass and witness theorems have
  no unproved Prop assumptions. Full generalized binders are in STATEMENTS.

Before/after: fixed Nat→Mode code becomes per-ask code with arbitrary
answer-dependent mode choice; CACHE stays read-own-or-fail; MEMO is added
as read-own-else-renew. The suffix's SharedAgree restriction and the exact
sampling/transfer finite/bounded/Valid premises are retained, not weakened
silently. No requested mathematical statement failed or needed a correction.

## One WHOLE-premise joint satisfier and violators

AspisRR146Evidence extends the literal round145 seeded seven-ask shape,
with the SAME Fin8 alphabet and source/leaf/parent constructors, shared
address source(1,7) in BOTH prefix and honest logs, the original CACHE
reread, adaptive prefix and retained suffix. The parent is followed by MEMO
first-touch at source(0,6), and then a read of that address in CACHE mode if
the earlier source0 label is0, MEMO mode otherwise. Both mode branches are
actually inhabited (mode_depends). This is genuine answer-dependent code.
The extra address is distinct from the other sources/leaves/parent/prefix.

memo_hits proves for EVERY H,D,u that the last two fresh log entries are
(source(0,6),u7) twice. safe_tape uses baseline0, labels1,2, MEMO answer5:
no Alias or PreAny; full cached/fresh views and the suffix formula agree.
AspisRR146Joint.whole_joint proves ALL of the following on this ONE fixture:
Valid, Bounded9, differing mode branches, actual shared-prefix agreement,
shared reads on both sides, MEMO first touch/hit on every tape, pointwise
safe coupling/suffix at the named tape, both exact-law sides, and both
corollary sides. No incompatible fixtures discharge separate premises.

Computed complete-view masses: actual1/8, cached1/8, fresh1/8, Bad11/32<1;
corollary1/8 <= 1/8+11/32=15/32. The E test inspects all three log lengths,
retained prefix answers, honest shared answer/publication and suffix answer
and log. cached mass follows by the ALL-TESTS law, not brute-force oracle
enumeration. bad_formula reduces to label0=label1 OR label0=prefixLabel OR
label1=prefixLabel; unused coordinates sum out BEFORE the tiny Fin8×Fin8
scalar check. tail_lower removes the adaptive CACHE/MEMO operational
equivalence symbolically before reducing the full log. These are fixture
measurements, not a bound for arbitrary Alias/PreAny events.

AspisRR146Diagnostics compiles the required violations WITH masses:
- first-touch MEMO at the prefix's own real Unit/Bool read: PreAny1,
  Alias0, interpreter-difference1/2; cached returns H(), fresh returns u0.
  This is not an inconsistent arbitrary prefix table;
- CACHE before MEMO first touch: not Valid, invalidity mass1; both
  interpreters abort even though the retained prefix contains that address,
  cached-abort mass1;
- MEMO after RENEW hits own, Alias0; RENEW after MEMO first touch is Alias1.
  The direct returned log is computed too;
- round140_collision transports the LITERAL original Round140 colliding
  tape/program through fixed_event and the accepted round145 witness: still
  final Alias. shared_witness reuses the old PreAny mass1 and computes final
  revised Bad mass0 for the unchanged round144 genuine shared prefix.
No carrier-dependence violator is required for this round's unrestricted
coupling/law. The future Hit-lift restriction is recorded, not proved here.

## Validation and resource receipts

RR-LEAN-ROUND146-RECEIPTS.json retains ALL18 attempts, including six failures,
with exact target/command, SHA256, source and command GIT revisions, X20
LEAN_PATH, exit, wall, peak RSS, swaps, admission/reservation, limits, memory
events and full #print axioms output. source_revision is a git revision with
those exact source bytes; command_revision records the actual launch HEAD.
The first two launch stdout labels use short git revisions, normalized to
full revisions in the collector. RR-LEAN-ROUND146-METRICS.md tabulates all12
final successful targets. COLLECT.py reads existing receipts and history
only; it never launches Lean. STATEMENTS preserves every final source.

Every new top theorem has an axioms audit, including Core.shared_answers
and full_log_completion audited in Modes. All successful new audits use only
propext, Classical.choice, Quot.sound or subsets. Failed-attempt error output
is retained but receives NO success credit. Six failures were local
elaboration/index bookkeeping, a private helper not imported across modules,
fixed embedding match reduction, and fixture simplification. No mathematical
counterexample, missing object, memory kill or raised limit occurred. The
second evidence attempt's overly broad context simplification was replaced
by the named symbolic tail_lower lemma. The final fixture compile took10.53s,
peak2007292KiB. No unchanged successful source was recompiled.

All compiles used the smallest next changed module; no package replay.
HOLD checked immediately before EVERY launch and inside rr50-compile.sh;
none encountered. One scope at a time, FV_CAP_G8, MemoryHigh6GiB,
MemoryMax8GiB, MemorySwapMax0, lean -j1 -M7000 -DElab.async=false. LEAN_PATH:
W/p0/rr/objs-x20 FIRST, then exactly the rebuild-x20/final/
lean_path_verifier_bind.txt roots. No retired overlay, copied object tree,
emission/library rebuild, local Lean compile, Rust/SBF job or large numeral
reduction. All task host writes are under W/p0/rr; fv_slot.sh itself creates
its required receipts in W/receipts. Source/object replacements use .new
then rename. Lane footprint121MiB, host190GiB free. No key/wallet/account,
funds or authority operation occurred.

The SSH connection dropped while waiting for the suffix result. Its original
completed receipt was recovered: rr-r146-suffix-1 exit0,3.29s,1934040KiB,
swap0. It was NOT rerun. Existing round139–145 object/proof evidence was
reused by reference and theorem application, not credited as new compiles.

Out of scope: the round141 Hit-bound and first-touch lift (NEXT round);
bounds on Alias and PreAny; attachment to the concrete client, Bytes domain,
windows/B/W and constants; obligations11 and13; joins; endpoint. No general
probability bound on an event is claimed. Remaining blocker: that Hit lift,
the same-space event bounds/routing, and concrete attachments. Next deliverable:
round147 lifts Hit/first-touch to these final definitions, including the
structural restriction on carrier-dependent mode selection.
Status: target not yet established.

## Landing review

Ran `review_landing.py HEAD origin/future-version` on
ad387a34d53b4fe9a81c2381d5df6685718ca0c5 against
7cba8ba3e1bcc71e639b95662c8739ece87f6606: exit0, wall1.188122s.
Full exact command/stdout/stderr: RR-LEAN-ROUND146-LANDING.json.
It reports12/12 clean exact-source X20 compiles, all source hashes present,
no unsound constructs, raised limits, co-author lines or successful-source
sorryAx. Trial merge is conflict-free. The only non-additive path is the
authorized master-record append; no outside paths. Failed-attempt axioms
remain visible and uncredited. No X21/Pool credit is sought. The tracking
advance added identical round145 sources already present at the initial
merged HEAD. Imported RR dependencies and X20 records have identical bytes
between that merged workspace and the landing target.
The final landing-record commit alters no validated Lean source; no unchanged
compile is rerun. Mac df before final commit:164GiB free.
Status: target not yet established.
