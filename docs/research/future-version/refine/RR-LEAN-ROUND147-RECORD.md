# Round 147 — incomplete; stopped after missing new lane object

The requested ONE deliverable is NOT complete. Only the moded first-touch
part has a successful exact-source X20 compile. No actual-game probability
bound, moded Hit bound, two-alphabet actual theorem, joint premise satisfier
or new violator masses receive credit. Do not land the draft modules as
validated proofs. Obligation 12 remains OPEN. Status: target not yet established.

## Provenance and required stop

Initial worktree was clean. Read /Users/dominic/ZK/AGENTS.md completely,
including security sections 1–8, the lead reviews of rounds 141 and 146,
the round-141/146 source and record context, and the privacy lead's notes
read-only. No external notes were modified or committed. No Rust, emitted
Lean, client, Aeneas or library source was modified. Historical round139–146
files were not edited; the master record append is expressly requested.
Fetched origin and merged origin/future-version FIRST, merge commit
cc5d2b48c6c. The immediately preceding df check reported 164 GiB available.
Every source and record commit also has a preceding df check above 5 GiB.
No wallet/account/key operation occurred.

A sequencing mistake launched AspisRR147Actual after the Hit attempt had
failed, before checking its diagnostics. Actual then failed at its first
import because this NEW lane object did not exist:

`/home/dombarker/project-offloads/future-version-20261111/p0/rr/objs-x20/AspisRR147Hit.olean`

This is not evidence of an X20 dependency-cache defect. The exact missing
object is reported here and in the handoff. The brief says, “if a compile
fails on a missing object report the exact path and rebuild nothing.” No
further compile or rebuild was launched after this failure was observed.
No unchanged successful compile was rerun. This is an operational stop,
not a counterexample or an assertion that the requested mathematics is false.

## Validated claim and every premise

The complete numbered source statements, definitions, binders and hashes
are preserved in RR-LEAN-ROUND147-STATEMENTS.md. Only
AspisRR147Programmed.lean has final validation. All its results are MODEL
theorems, not source helpers, refinements, concrete-client attachment or
security endpoint results. Its namespace is AspisRR.Round147.

- Core.preserve, file line 30: for arbitrary core program, initial own
  table and tape index, an earlier own(i)=some a at non-shared i remains
  some a in replay own fullFreshLog, provided no final-core Alias occurs.
  Premises are non-shared i, the prior own entry, and no Alias. This is
  an internal generalized cache invariant, not an assumed final bound.
- Core.read_cache, line 56: an actual non-shared logged read (i,a) has
  final replay value some a off core Alias, including repeated CACHE log
  entries. Premises: non-shared i, membership in that execution log, and
  no Alias; initial own and index are arbitrary. No nodup-of-full-log
  premise is imposed, which would reject intentional rereads.
- mismatch_alias, line 90: for final round146 Code, a determined value
  disagreeing with the reconstructed non-shared cache implies FINAL
  round146 Alias. Sole substantive external premise: Coverage S det p H.
  Coverage quantifies all tapes, witnesses every det value by a successful
  non-shared logged read, and states the witnessed-domain equivalence.
  Missing cache entries count as mismatches, as in round141.Mismatch.
- first_touch_hit_alias, line 103: completed-fresh-cache suffix execution
  equals programmed(det,publication,H) suffix execution, OR programmed
  suffix touches Hidden, OR final round146 Alias. Includes full suffix
  log and result. Only substantive premise: Coverage. The program and
  tape are arbitrary, including MEMO and transcript-dependent modes,
  and the suffix is arbitrary adaptive Program. It applies the accepted
  round141.first_touch arbitrary-view theorem and round141.touched_log;
  the new cache invariant discharges determined mismatch off Alias.

Each result has DecidableEq I; the mathematical data (program, S, H, tape,
prior own/index where applicable) are explicit. No new contracts or trust
facts are introduced. Coverage is the named structural precondition in the
brief, not a result assumed through a structure field. No Valid, Bounded,
AddressOnly or probability premise is needed for this pointwise claim.
The full domain/value coverage is retained even though mismatch_alias uses
only its det-to-nonshared-read direction.

CACHE/MEMO hits return the previous own answer and create no new address.
They may add another identical log entry at an existing address. Hidden
still means non-shared, present in the full reconstructed honest cache,
not in det's domain; such a hit does not enlarge that domain. Off Alias,
read_cache proves that a hit cannot introduce a determined mismatch. A
CACHE miss aborts without a logged read. Therefore a det naming an address
that ONLY an invalid first CACHE attempted would fail Coverage. A full
compiled diagnostic and mass for that case has NOT been supplied here.

## Unvalidated drafts and unfinished work

AspisRR147Hit.lean defines trace (original modes plus tape-use flags), a
proposed AddressOnly predicate preserving publication, ask count, shared
classification, non-carrier logged answers and original mode sequence,
and requiring designated tape slots to be used rather than discarded.
The draft fresh_hit_bound applies round141.hidden_window_bound, deriving
blindness from publication invariance. Its attempted two_kind_window_bound
applies round141.two_kind_window_bound. The module fails in that last proof
at a dependent rewrite under a Decidable instance. A potential local repair
is `simp only [blind v w]` instead of `rw [blind]`, but it was NOT compiled
and receives no validation credit. No theorem in this failed module is
claimed established merely because earlier declarations printed axioms.

AspisRR147Actual.lean is an UNCHECKED draft. It defines HiddenEvent on
CompleteView, attempts to identify the genuine-prefix fresh suffix oracle
with completed freshCache off PreAny, and attempts the safe-branch
pointwise transfer absorbing first-touch Alias in Bad. Its first import
failed; NONE of its declarations were elaborated. It does not yet contain
the final actual-game W*B/(|A|-W) theorem or its two-alphabet form. It must
not be cited as an actual-game result.

The direct sum of the coarse event_transfer conclusion and a separate
first-touch Alias mass would double-charge Alias. The draft instead
retains the safe branch of event_transfer's pointwise proof via
retained_sampling and Core.off_bad. This is an intended proof strategy,
not an established theorem in this round. The requested final use of
event_transfer, the full product-space placement, and its complete visible
premise list are still owed.

No requested JOINT satisfier has been constructed: no positive actual
hidden-address mass, numerical bound terms, or whole-premise conjunction
has been proved. Required mode-carrier violator, three lifted round141
violators, CACHE-only determination diagnostic, and round140/144 re-checks
are also owed. Existing accepted evidence remains historical evidence;
it has not been relabelled as new round147 validation.

## Validation and receipts

RR-LEAN-ROUND147-RECEIPTS.json preserves all four original host receipts,
including full commands, source hashes, matching GIT source revisions,
expanded X20 LEAN_PATH, admission/reservation, limits, time logs, exits,
RSS, swap and axiom stdout. COLLECT.py only reads receipts and git history;
it does not launch a compiler. Short launch revision 35d7a90f412 resolves
to the full git revision in the collector; no revision field is a label.

| Target / attempt | Exit | Wall s | Peak RSS KiB | Swap |
| --- | ---: | ---: | ---: | ---: |
| Programmed / rr-r147-programmed-1 | 1 | 2.45 | 1923920 | 0 |
| Programmed / rr-r147-programmed-2 | 0 | 3.11 | 1936176 | 0 |
| Hit / rr-r147-hit-1 | 1 | 3.79 | 1930928 | 0 |
| Actual / rr-r147-actual-1 | 1 | 0.26 | 202924 | 0 |

First failure was namespace/unfolding bookkeeping, repaired by a source
change before the next attempt. Programmed's final four axioms audits
use only propext, Classical.choice and Quot.sound. Failed-attempt sorryAx
output is retained and gets NO proof credit. No axiom/admission/native
reduction bypass was introduced in source.

All attempts used FV_CAP_G=8 fv_slot.sh, one capped scope at a time,
lean -j1 -M7000 -DElab.async=false, MemoryHigh6 GiB, MemoryMax8 GiB,
MemorySwapMax0. HOLD checked before every launch and by rr50-compile.sh.
The overlay is W/p0/rr/objs-x20 followed by the exact X20 environment
of record. No old overlay, object-tree copy, package-wide replay, library
rebuild or local compile. Task source writes on host stayed under W/p0/rr;
fv_slot.sh writes its required receipts under W/receipts. Source staging
uses .new then rename. No object was removed. No memory failure occurred.

Out of scope: bounds on Alias and PreAny; attachment to concrete client,
Bytes and constants; obligations 11 and 13; joins; endpoint. No use of
16*S_h or a full-width uniform seed law. Future two-kind statements must
keep answer A and seed K separate and attach no constants here.
Obligation 12 remains OPEN: Alias-or-PreAny is unbounded and nothing is
attached, and this round has not finished the first actual-game bound.
Next deliverable remains the original complete round147 task, beginning
with the Hit draft and then actual transfer and all joint/violator evidence.
Status: target not yet established.

## Landing review (incomplete checkpoint; not landing-ready)

Ran `review_landing.py HEAD origin/future-version` on
54457f8609e810b05648b08e2cfaa40e7dcfda09 against
3e96d67a750dcc31ecd29d06b3a21a5c2d7859cc. Exit 0, wall
0.692474s. Exact command/stdout/stderr: RR-LEAN-ROUND147-LANDING.json.
The script's exit 0 is informational, NOT successful validation of the
requested deliverable: it explicitly reports 1 of 3 clean exact-source
X20 compiles, with AspisRR147Hit and AspisRR147Actual missing successful
compiles. No unsound source constructs, raised limits, outside paths,
missing recorded source hashes, co-author lines, or exit-0 sorryAx entries.
Trial merge is conflict-free; the only non-additive path is the requested
master-record append. No X21/Pool credit sought. Final record commit
changes no Lean bytes and triggers no unchanged compile.
Status: target not yet established.
