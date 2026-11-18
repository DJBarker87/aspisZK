# Round 142

## Obligation 12 decision (written before the proof)

Round55 item12 (RR-LEAN-20261116.md:4001) asks to define ACTUAL SHA
leaf-label recovery absent from the information union at the relevant cut,
and bound that adaptive/multi-label event by epsilonMissingLabelSHA, with
correct candidate/attempt accounting and conditioning. It gives no numerical
formula beyond that named right-hand side. It excludes any Poseidon2 2^-256
charge. Alias, PreAny and Hit are transfer events, not its original statement.
The statement has no ideal-publication-law conjunct. Closing this item needs
the actual memoised-to-fresh transfer, bounds/routing for Alias and PreAny,
and the fresh Hit bound with the actual event/windows/inventory attached.
It does not require the general H3-to-H4 ideal publication kernel hop for any
conjunct. That stronger privacy-law task is separate; it is not this round's
next deliverable. Obligation12 remains OPEN.

## Provenance and interface

Initial HEAD 145f8dd6501f5f9c08d3d3a91be83e12ff0154a2 on
aspis/rr-lean-20261116. Fetched origin and merged origin/future-version
257374334c34fd228dc5e15a906ec3c98808421a before proof/compilation; merge
11402595d3708f685ac5026adbd25dc00c80850e, exit 0. The tracking ref subsequently
advanced to 80bfb5ebc9dd94374ea96a27100d1c7fc2ff57c6 during work; the required
round139/141 sources and X20 environment have no diff against that target.
Read /Users/dominic/ZK/AGENTS.md fully (security sections1–8 included), the
round141 final review, round141 record and all eight Lean files, round139
FreshTape, hop table and STOP list, and the privacy lead's external notes
read-only. Read the reference's fresh/cached, cached_fresh_safe, event and
hop12_point definitions at 24861b0d583:lean/PrivacyGame5.lean, plus hop01's
cached_expectation/prefix_expectation. No reference import or external-notes
commit. Client pin aee17fea8c4c1a015fe04de70cef1a283be2519e remains unchanged
(client-side prover change, owner-approved). No emission/client refinement.

The code of an honest program consists of the fixed mode schedule m:Nat→Mode
and its adaptive Program. m is fixed before execution; continuations receive
answers and can change addresses, output and termination, but cannot change
m. This deliberately rejects answer-dependent mode selection. It does not
restrict adaptive address choice. Every successful ask advances j, including
CACHE and shared asks: their unused tape coordinates are discarded. Thus a
renew-only program uses exactly its old tape positions. A CACHE ask consults
ONLY the honest own table, in BOTH interpreters. A miss (even if D1 hits)
aborts with output none and retains the complete preceding answered log.
An invalid CACHE performs no oracle read. A successful run returns some o;
no success or well-formedness premise is needed by hop12_point.

New Round142.fresh/cached/Alias/PreAny supersede Round139's corresponding
interfaces for programs with modes. Round139.cache and freshCache are reused
unchanged. CACHE does not insert; each RENEW inserts into the own table.
Consequently every own entry originates at an earlier honest RENEW.
Alias is EXACTLY a duplicate in the ordered RENEW-address subsequence
(alias_pairs); PreAny is EXACTLY a RENEW-address intersection with dom D1
(preany_characterization). These definitions conservatively include SHARED
RENEWs as well. This is explicit: no claim of a small shared-event mass is
made. They are not silently identified with round139's non-shared predicates.
The fixture has no shared addresses. Every ordinary shared answer remains H;
CACHE at a previously read shared address consequently also returns H.

The consistent interpreter uses own(i) or D1(i) on a non-shared RENEW hit,
u[j] on a miss; shared RENEWs retain round139's precedence for H. CACHE
returns the own answer in both runs and never introduces a new address.
Replaying the full returned log from D1 is its extended suffix table: a
CACHE hit writes back the same entry, and a RENEW writes its returned answer.
The retained prefix can be arbitrary and can disagree with H; the theorem
does not smuggle in the prefix sampling law.

## Statements, hypotheses and scope

RR-LEAN-ROUND142-STATEMENTS.md preserves every full statement and definition
with file:line references and SHA256. All theorems are MODEL theorems; none
is a source-helper, source-to-model refinement or composed security theorem.
There are no opaque/emission contracts or new trust facts.

AspisRR142Modes.lean:
- cached_fresh_safe is the generalized induction for arbitrary own,j: under
  no-Alias and no-PreAny on that fresh continuation, cached=fresh, including
  the entire honest log and Option output. Its two Prop hypotheses are
  exactly the brief's excluded-event branch, not an assumed coupling.
- hop12_point specializes own=empty,j=0. For EVERY H,D1,u,mode schedule and
  adaptive Program, the full log/output equality holds off Alias or PreAny.
  It covers program errors too. No validity premise was added.
- renew_only equates the new fresh run, with its success tag, to the exact
  old round139 fresh view for arbitrary own,D1,j. No Prop premise.

AspisRR142Events.lean:
- alias_characterization for arbitrary own separates a hit in the initial
  own domain from duplicate RENEWs in the continuation.
- alias_pairs specializes empty own: Alias iff the RENEW-address list is
  not Nodup. No Prop premise and CACHE is excluded from that list.
- preany_characterization: PreAny iff some RENEW address has D1(i)≠none.
  No Prop premise. All three follow the same fresh execution/abort paths.

AspisRR142Suffix.lean:
- replay_overlay: replay D1 log i = (cache log i).or (D1 i), for every log.
  No Prop premise; it records last-write semantics including repeats.
- shared_answers: every shared logged answer equals H. The generalized
  induction's sole invariant says previous shared own answers equal H;
  it is discharged by empty own in full_log_completion.
- full_log_completion discharges round139 STOP5: completing the FULL fresh
  log cache with H equals completing its non-shared-only freshCache with H.
  This is unconditional, including repeated RENEWs, CACHE and aborts.
- prefix_untouched: under no-PreAny and the induction invariant that prior
  own entries avoid D1, every logged address avoids D1. The invariant is
  discharged by empty own in suffix_oracle.
- suffix_oracle has ONLY the brief's no-Alias and no-PreAny premises. The
  suffix oracle after cached execution is, at each i: complete freshCache H
  if D1(i)=none; otherwise D1(i).getD(H i). Thus inside dom D1 it is EXACTLY
  the retained D1 value. The fresh oracle itself gives H there (no honest
  read touches it). For arbitrary D1 that value need not equal H. On an
  actual baseline prefix they agree there too, but proving the distributional
  retained-prefix representation is the separate hop01 task, not a premise
  added here. Full logs remain available throughout.

AspisRR142Compatibility.lean / AspisRR142Evidence.lean:
- cached_renew_only equates the new consistent interpreter with old cached
  started at own-or-D1, retaining full logs and all ordinary cache hits.
- renew_sampling re-derives round141's ALL-TESTS finite causal tape law for
  renew-only programs by applying finite_tape_law after renew_only. Its sole
  Prop premise is the original structural Bounded n p, not a sampling law.
- renew_predicate transports EVERY predicate on the tagged renew-only view.
  Hence round141's Coverage, AddressOnly, window maps, first-touch views and
  Hit scores retain their original meanings for their original programs.
  round141_preserved re-derives seeded AddressOnly, Coverage and the 3/7 Hit
  bound by application of the accepted theorems. No old theorem is rerun or
  claimed for the new mixed-mode fixture's probability law. Round141's
  old Alias remains its original non-shared predicate in those statements.
- All typeclass assumptions (decidable equality, finite/nonempty alphabet
  for averaging) and all data parameters are visible in STATEMENTS. There
  is no assumed event probability, cache equality, coverage certificate,
  client attachment or independence premise in the coupling.

## Joint satisfier and compiled diagnostics

The seeded five-read program is extended by an intentional CACHE reread of
opened leaf0 after leaf1 and before the parent. The original source/leaf/
parent address constructors are retained. Seed=0; tape gives labels0,1,
leaf answers2,3, discarded CACHE coordinate0, root4. D1 is the singleton
source(tag0,seed7)↦6. joint_satisfier simultaneously proves nonempty D1,
no Alias, no PreAny, successful output some(0,2,4), equality of the WHOLE
cached/fresh views, and the suffix formula at EVERY address. never_error
proves success on ALL seeds/tapes, including collisions, so CACHE validity
is not a hidden assumption. In the colliding case CACHE returns the most
recent earlier RENEW answer at that address; the two RENEWs are still Alias.

prefix_violator uses the SAME seed/program/tape with D1 additionally holding
source(tag0,seed0)↦5. PreAny holds, Alias does not, and the logs differ already
on the first answer. Thus no-PreAny cannot be dropped. reread_alias proves
a reread marked RENEW is Alias on EVERY tape; reread_mass computes its mass
as1 on a uniform two-coordinate fixture. invalid_cache compiles the D1-only
CACHE abort in BOTH interpreters. adaptive_mode_rejected proves no single
schedule can make slot1 CACHE after Bool true and RENEW after Bool false;
that proposal is rejected by the interface. collision_is_alias checks the
seeded round141 extension for every seed. round140_collision also checks
the LITERAL original Round140.honest and Round140.tape0, with their Fin4
alphabet: its two RENEW leaves at address0 remain Alias.

Neither requested (3) nor (4) is false under these definitions. No failing
claim was replaced by an extra hypothesis.

## Validation and remaining work

RR-LEAN-ROUND142-RECEIPTS.json contains ALL twelve attempts, exact commands,
git source revisions, SHA256, X20 LEAN_PATH, exit, wall time, peak RSS, swaps,
cap/admission/reservation and complete axiom output. Every revision field
is a git revision, including the command labels. STATEMENTS contains the
full final source and line references. COLLECT.py only reads receipts.

All five final sources compiled once successfully; all 24 public theorem
axiom audits use only propext, Classical.choice, Quot.sound or subsets.
Seven failed attempts are preserved: abbreviation rewrite/local elaboration,
a small fixture case split, and a proof-search normalization issue. One
Evidence launch occurred before its Suffix dependency was green and failed
on the missing object; the next launch followed that dependency/environment
change. No successful unchanged compile or full regression was rerun.
No axiom output from a failed attempt is credited.

| Final target / attempt | Source revision | Exit | Wall s | Peak RSS KiB | Swap |
| --- | --- | ---: | ---: | ---: | ---: |
| Modes / rr-r142-modes-2 | 517c6326316556aa4d77a38a1223e03c4fc03ba4 | 0 | 1.63 | 1916152 | 0 |
| Suffix / rr-r142-suffix-3 | c6728f843210cf1e5742351772bd3e34a2b1cd06 | 0 | 1.53 | 1913176 | 0 |
| Evidence / rr-r142-evidence-3 | 59e7e0ad273fcb167b00574f7a94d8a9d2fd53f4 | 0 | 1.76 | 1920088 | 0 |
| Events / rr-r142-events-2 | 593824a6ffb08f0c640d8780ba78b1ae904b3c44 | 0 | 3.01 | 1939296 | 0 |
| Compatibility / rr-r142-compat-2 | 4b776f3b21e1a9b806e5a869a311b589afb3f017 | 0 | 1.16 | 1912172 | 0 |

Every launch used HOLD checks immediately before fv_slot.sh and inside the
compile script. One lane scope at a time, FV_CAP_G=8, MemoryHigh=6GiB,
MemoryMax=8GiB, MemorySwapMax=0; lean -j1 -M7000 -DElab.async=false, using
rr/objs-x20 then the exact rebuild-x20 path. Existing dependency objects
were reused by reference, including the accepted round141 objects; there
was no package replay, retired overlay, emission rebuild, limit increase,
resource kill, or large concrete term reduction. Host disk was98%/47GiB
free. Mac checks before source commits were159–163GiB free. The initial
merge commit preceded the first disk check (163GiB); this procedural miss
is recorded. No files, keys, accounts, funds or authorities were deleted.
The only existing tracked file changed is the expressly requested master
record append. All Lean files are new.

Out of scope: distributional hop01 with the retained prefix; ANY bound on
Alias or PreAny; attaching the concrete client or round133/138 constants;
the general ideal publication kernel hop (not required by item12's statement);
obligations11 and13; joins; endpoint. No actual-game probability is claimed.
The remaining item12 blocker is prefix-retaining distributional transfer,
Alias/PreAny bounds/routing on the same space, and real event/window/B/W
attachment. Next deliverable: retained-prefix hop01 with its full cache and
suffix oracle law, followed by those bounds and attachments. Obligation12
stays OPEN. Status: target not yet established.

## Landing review

Ran `review_landing.py HEAD origin/future-version` on
54a28a513086039961fce16220c2e2bba870565d against
80bfb5ebc9dd94374ea96a27100d1c7fc2ff57c6: exit0, wall0.803226s.
Exact output is RR-LEAN-ROUND142-LANDING.json. It reports five of five clean
exact-source compiles in X20; no unsound constructs, raised limits, missing
source hashes, co-author lines, out-of-scope paths, or exit0 entries on
committed sources containing sorryAx. The sole non-additive path is the
explicitly authorized master append. No X21/Pool credit is sought. The
receipt/record-only final commit does not alter any validated Lean source.
Final Mac disk check:164GiB available. Status: target not yet established.
