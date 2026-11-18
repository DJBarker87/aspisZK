# Round 145 — revised events and repaired suffix; partial delivery

Delivered item (1) and the RENEW/CACHE specialisation of item (4). This is
the expressly permitted partial stopping point before item (2), not completion
of the requested MEMO/adaptive-mode chain. Obligation 12 stays OPEN.
Status: target not yet established.

The mathematical STOP in round144 is repaired by the named structural
condition SharedAgree S H D: every populated SHARED entry of D equals H.
The suffix theorem uses only this shared-entry condition, not agreement on
all entries. prefix_agrees derives it for ANY terminating adaptive prefix's
FULL answer cache against H, using round143's eager_complete/eager_eval/
eager_replay. No distribution, event or caller hypothesis is added for an
actual prefix. The pointwise honest coupling is stronger: it still works
for arbitrary D, without SharedAgree, because both honest interpreters give
shared RENEWs H. The suffix formula is where consistency is necessary.

## Provenance and retained definitions

Read /Users/dominic/ZK/AGENTS.md in full, including security sections1–8;
the full lead reviews of rounds142/143/144 at the end of RR-LEAN-ROUND21.md;
all five round142, all six round143 and the round144 Lean files and their
records. Read /Users/dominic/aspis-lead-infra/RR-FRESHTAPE-NOTES.txt read-only;
it was not edited or committed. Read with git show, never imported:
codex/pv-ptheory-20261118:lean/PrivacyGame5.lean, Tree near20 and fresh near274,
with adjacent real/cached/sharedTree semantics. The reference has per-node
modes; its cache-labelled fresh read is read-own-else-tape-and-record, unlike
our retained CACHE read-or-fail. That difference remains pending here.

Fetched origin and merged origin/future-version before source work or any
compile. Merge dfff7db16092426ec628614716df4e72d998ea2f, target
1ca5f71a7925806dd97b0953db4390ae2606098b, exit0. The tracking ref subsequently
advanced, without altering the imported RR sources or X20 environment.
The initial merge was made before the first df check: a procedural miss of
the requested before-EVERY-commit order. Every later commit has its preceding
Mac df check, showing164GiB free. No wallet/key/account operation occurred.

New Round145.event/Alias/PreAny supersede Round142's shared-inclusive events
for the theorems in this round. They coincide definitionally with round144's
candidate events. The interpreter, Mode, run/fresh/cached, replay, Valid,
plain_modes, actual and cachedGame are REUSED unchanged from rounds142/143.
No round139–144 file is edited. The old suffix counterexample and both old
shared fixtures remain intact and are cited, not rebuilt. No imported library,
Rust, emitted code, client code or pin is changed. These are MODEL results,
not local emitted-source helpers, source refinements or composed security.

## Statements and every hypothesis

RR-LEAN-ROUND145-STATEMENTS.md contains the complete numbered source,
including every definition and binder, with SHA256. It is the full-statement
inventory; theorem names alone are not used as evidence. References below
are under docs/research/future-version/lean/refine/.

AspisRR145Coupling.lean:
- event tests only NON-SHARED RENEWs. Alias tests own(i) populated; PreAny
  tests retained D(i) populated. Both follow the FRESH transcript, retaining
  errors. CACHE reads own or aborts, raises no event and does not insert.
- cached_fresh_safe: for every fixed schedule m, S,H,D,u,p, earlier own,j,
  cached=fresh as complete log and Option output, under exactly no-Alias and
  no-PreAny for that fresh continuation. No consistency/Valid premise.
  Shared branch uses H directly; only non-shared branches derive empty
  own(i) and D(i) from the excluded events.
- hop12_point: the preceding statement at empty own, j=0. Same two premises.
  No probability or equal-run premise is assumed.

AspisRR145Suffix.lean:
- SharedAgree is the shared-entry condition stated above; it carries only
  pointwise table/baseline consistency, not the requested coupling.
- prefix_agrees: any eval-H-prefix full cache satisfies SharedAgree. No
  Prop hypothesis. Parameters include arbitrary retained prefix state R.
- prefix_untouched: no-PreAny plus the induction invariant that earlier
  non-shared own entries avoid D imply every NON-SHARED logged address
  avoids D. Both premises are visible; empty own discharges the invariant.
- suffix_oracle: under SharedAgree, no-Alias and no-PreAny, completing replay
  D cachedLog with H is D(i).getD(H i) on dom D, and complete freshCache H
  elsewhere. This is the exact old round142 conclusion with the announced,
  binding repair to its prefix quantifier. Shared log answers equal H by
  application of Round142.shared_answers; full_log_completion and
  replay_overlay are also applied unchanged. Non-shared D entries may
  disagree with H. Actual prefix caches discharge SharedAgree unconditionally.

AspisRR145Transfer.lean:
- freshGame preserves all prefix/honest/suffix logs and states. Its suffix
  oracle is D on dom D and completed freshCache elsewhere, as above.
- Bad is ONE disjunction of REVISED Alias or PreAny on the fresh run.
- off_bad: sole premise no-Bad, implies cachedGame=freshGame as full view.
  Applies revised hop12_point/suffix_oracle and prefix_agrees.
- retained_sampling: for EVERY rational full-view test, mean_H actual equals
  mean_H mean_u cachedGame, by application of Round143.hop01. Exactly the
  original two Prop premises: Bounded n p and Valid m p emptySeen 0.
  Typeclasses: DecidableEq I, Fintype I, Fintype A, Nonempty A. Prefix state,
  honest output and suffix result need not be finite. No bad-event premise.
- event_transfer: same two premises and typeclasses; for EVERY full-view
  event E, Pr_actual(E) <= Pr_fresh(E) + Pr_fresh(Alias OR PreAny). One union
  term, Alias charged once. It averages off_bad after the exact sampling law.
  No observer coins, independence certificate or assumed probability bound.

Valid/plain_modes are reused by application within Round143.hop01, not
reproved. Valid requires each CACHE address to be in the honest earlier
RENEW set on EVERY answer branch. The generalized plain_modes premises
are Valid, seen-to-own domain inclusion, and prior own answers equal H;
empty own/seen discharge both invariants in hop01. These remain valid for
RENEW/CACHE only. NO theorem here claims they already cover MEMO.

The evidence theorems have no Prop premises: valid, bounded, actual_score,
fresh_score, bad_formula, actual_mass, fresh_mass, bad_mass, joint_satisfier,
transfer_instance, shared_witness, shared_interpreters, round140_collision.
The score/formula lemmas have arbitrary baseline/tape DATA only. Their full
statements and numbered lines are in STATEMENTS. All new public results
have #print axioms, with only propext, Classical.choice, Quot.sound or subsets.
No extra contracts, axioms, structures or conclusion-bearing hypotheses.

## One joint instance, exact law and exact corollary masses

AspisRR145Evidence extends the seeded round143 shape with the SAME shared
address source(tag1,seed7) asked by BOTH prefix and honest program. Honest:
shared read; source0(seed0); source1(seed0); two salted leaves; CACHE reread
of first leaf; parent. CACHE is slot5 after its own earlier RENEW on EVERY
answer branch, even colliding labels. Honest bound7. Prefix: shared read;
source0(seed7); adaptive leaf chosen by that answer; retains all three
answers. Suffix: asks source0(seed7), keeping its answer and log. Alphabet
Fin8; address constructors are exactly the seeded sources/leaves/parents.

The full-view predicate inspects all three log lengths, the prefix's last
logged address/answer against its retained pair, the honest shared answer
against retained prefix shared state, the honest publication's first label
being0, the suffix's answer against prefix state, and its logged address/
answer. It is not a constant test or a publication marginal.

ONE joint_satisfier proves all premises together (Valid, Bounded7, actual
shared cache agreement, actual shared reads in both logs), BOTH sampling-law
sides and BOTH corollary sides on this SAME instance:
- actual event mass =1/8;
- cached event mass =1/8, by the exact all-tests retained_sampling law;
- fresh event mass =1/8;
- revised Bad union mass =11/32, strictly below1;
- corollary is1/8 <=1/8+11/32=15/32. transfer_instance applies the generic
  corollary at these exact parameters as well as computing its masses.

bad_formula first reduces the seven-slot adaptive execution symbolically
at arbitrary H,u to (label0=label1 OR label0=prefixLabel OR label1=prefixLabel).
The independent shared and unused tape coordinates are removed by explicit
mean_vector_succ/mean_const steps. Only the resulting 8-by-8 scalar table
is checked for each of eight possible prefix labels. No full oracle table,
large recurrence or seven-coordinate tape enumeration is performed.
actual_mass uses resample_cell; fresh_mass uses one uniform tape atom.
These are fixture measurements, not a general bound on any event.

shared_witness compiles old PreAny mass1 versus revised Bad mass0 for the
genuine shared prefix; shared_interpreters applies the accepted round144
full-view equality. The old arbitrary-D failure mass1/Bad0 and its genuine
prefix suffix equality are retained in AspisRR144SharedObstruction and
RR-LEAN-ROUND144-RECEIPTS, unchanged and not rerun. round140_collision applies
Round144.round140_collision to verify the literal colliding tape is still
revised Alias. Round144.round143_violators is reused with an axioms audit:
its already compiled conjunction applies the three round143 diagnostics,
with masses0 vs1/4, 1 vs1/2, and unnormalized2 >0+1. Their unchanged compiled
proofs and masses are cited, not claimed as a MEMO generalisation.

## Exact stopping point and remaining evidence

The brief permits stopping after (1)/(4) before (2) if the round is too large.
This delivery uses that permission. Item (1) is complete. Item (4)'s exact
law and revised union corollary are complete for the existing RENEW/CACHE
special case only; its requested MEMO extension remains with item (2).
The joint satisfier is the WHOLE premise conjunction of THIS completed
special case, not the requested final MEMO/adaptive-mode conjunction.
No evidence was removed to call the larger chain complete.

NOT delivered: MEMO interpreter/events/Valid/plain bridge and its sampling
specialisation; one MEMO first touch plus later hit in the joint fixture;
first-touch-MEMO-prefix PreAny/different-interpreter mass; CACHE-before-MEMO
invalidity mass; transcript-dependent modes and their coupling/sampling law
or counterexample. These are the exact next deliverable, before any Hit lift.
No claim of falsity of (2), (3) or full (4) is made. For the future Hit lift,
mode/control choice must obey the same carrier-obliviousness requirement as
address-only control; equality-until-bad alone will not prove blindness.
This observation is recorded, not proved here.

Out of scope: round141 Hit-bound and first-touch lift to moded programs;
bounds on Alias/PreAny; concrete client/Bytes-domain/constants attachment;
obligations11 and13; joins; endpoint. No general probability bound is claimed.
Obligation12 stays OPEN. Status: target not yet established.

## Validation and resources

RR-LEAN-ROUND145-RECEIPTS.json retains ALL nine capped attempts, exact command,
source SHA256, matching source git revision, command git revision, LEAN_PATH,
exit, wall, peak RSS, swaps, cap/admission and complete stdout/axiom output.
The collector only reads receipts/history; it launches no compiler. Every
revision field is a real git revision. STATEMENTS contains full final source.

Each compile was the smallest changed module next in dependency order:
Coupling, Suffix, Transfer, Evidence. One scope at a time, HOLD checked before
EVERY launch and inside rr50-compile.sh; none present. FV_CAP_G8 with explicit
MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0; lean -j1 -M7000
-DElab.async=false. LEAN_PATH is rr/objs-x20 FIRST, then precisely
rebuild-x20/final/lean_path_verifier_bind.txt. Source and object replacements
are .new then rename. Task writes only W/p0/rr; fv_slot.sh itself writes its
mandatory W/receipts paths. No missing object, rebuild, copied object tree,
retired overlay, local Lean compile, package replay or emission/Rust job.

| Final target / attempt | Source git revision | Exit | Wall s | Peak RSS KiB | Swap |
| --- | --- | ---: | ---: | ---: | ---: |
| Coupling / rr-r145-coupling-2 | a4549b0f98be0c714f075411e66317a464de49d9 | 0 | 1.37 | 1914624 | 0 |
| Suffix / rr-r145-suffix-2 | a1e350185ff0d8c4d11facb1ea21be7792f5aa12 | 0 | 1.20 | 1931160 | 0 |
| Transfer / rr-r145-transfer-1 | a1e350185ff0d8c4d11facb1ea21be7792f5aa12 | 0 | 1.04 | 1937900 | 0 |
| Evidence / rr-r145-evidence-4 | ba06dba5bd8ba343314f82775107c2cc7051bd70 | 0 | 7.72 | 1993956 | 0 |

Five failed attempts remain: explicit Boolean simplification in coupling;
local dependent-case/rewrite errors in suffix; evidence scalar-sum normal
forms and declaration annotations; no-progress simplifications; and a
heartbeat failure caused by expanding all tape coordinates before removing
unused ones. The last was restructured to remove unused coordinates first,
with NO heartbeat or resource cap increase. Failed-attempt sorryAx output
is error evidence only, never success credit. Four final exact sources are
green; no successful unchanged compile or full regression was repeated.

Host footprint was109MiB initially; disk192GiB free. Mac164GiB at subsequent
commit checks. No keys, wallets, accounts, funds or authorities were deleted.
The initial merge-before-df procedural miss is stated above. Only new Lean
and round145 records plus the authorized master-record append are delivered.

## Landing review

Ran review_landing.py HEAD origin/future-version on
869066e85b2a4b6a4ff38f23b7d8e9b0fa43d72f against
a03e93b95807ffa89e44152cd851bd587ef76d8a: exit0, wall0.733007s.
Full exact stdout/stderr and command are in RR-LEAN-ROUND145-LANDING.json.
It reports4/4 committed Lean sources with clean exact-source X20 compiles;
no missing hashes, unsound constructs, raised limits, successful-source
sorryAx, co-author lines or outside paths. The sole non-additive path is
the authorized master record append. Trial merge conflict-free. No X21/Pool
credit sought. Historical failed attempts remain visible and uncredited.
The final record-only commit does not change any compiled source, and no
unchanged compile is rerun. Stopping scope remains exactly the partial scope
above, not completion of MEMO or transcript-dependent modes.
