# RR-LEAN Round 136 — exclusive-prefix conditional-law audit

**The requested ONE deliverable is not established.** Exclusive stopping is
now defined, with the triggering input and answer excluded. The assertion
that this alone makes the stopped-prefix view independent of the hidden label
is false in the local oracle-program model. No full-game counterexample,
source refinement, campaign mass bound, sum or epsilon12 is claimed.

Read /Users/dominic/ZK/AGENTS.md completely, including security sections 1–8,
Round55's thirteen obligations, and the Round135 lead review in
RR-LEAN-ROUND21.md. Initial fetch/merge succeeded, fast-forwarding
5a69df154fa to origin/future-version 0c39909757c. The requested client pin
is aee17fea8c4c1a015fe04de70cef1a283be2519e (commit object checked).
ASPIS-PIN-RECORD.md was read; no current Pool/X21 or emitted-code credit.
Only new lane files and the expressly requested master-record append change.
No existing Lean definition, event, Rust, or emission is edited.

## Exact diagnostic

Let N=2^256, let L be product-uniform on the existing State carrier, and
choose distinct fixed states a and b. The trace makes two adversary reads,
with inputs bytes a and bytes b, ignores both answers, and terminates.
The honest/shown inventories at every cut are [L]/[]. Each input has exactly
one in-bounds 32-byte window. No simulator read or cached-parent stop occurs.
These inventories describe the local diagnostic; their attachment to the
complete honest history is not asserted.

At the second attempted read, the exclusive prefix has survived exactly when
L≠a. This is connected to the actual exclusive interpreter log by
reaches_second. The next input bytes b is fixed even before the prefix.
The exact reach mass is 1-1/N and the joint reach-and-hit mass is 1/N.
Their ratio is 1/(N-1)>1/N. per_read_conditional_false proves the positive
conditioning mass and the strict failure of the requested conditional upper
bound. concrete_conditional_false discharges distinctness using constant-0
and constant-1 states. This uses the actual 256-bit carrier, not a smaller
analogue, additional windows, an unbounded input, or an entropy premise.

For any fixed first answer, the prefix preceding the second input contains
the same first address and answer for every surviving L. Answers are ignored
by the trace. A bound conditional on every such prefix would also bound the
conditional mean over their union (survival); the exact ratio above excludes
that assertion. Survival is information about L even though the triggering
query is absent. In particular, absence of a bad read is not independence of
the stop decision or of the prefix length from L.

The two-run FreshCoverage claim also fails by constructor inversion. For
L=a, exclusive stops before the first ask. For L=b≠a, it issues the first ask.
FreshCoverage has no constructor relating done to ask. The result holds for
arbitrary full initial tables and arbitrary substitution predicate D, so
retaining an owning entry or a baseline cannot repair this mismatch. Neither
exclusive run executes its triggering read. Excluding that read fixes the
Round135 retained-trigger issue but does not prove this distinct control/law
property. No additional hypothesis hiding coverage is introduced.

Round104's chronological disintegration remains valid (chronological_identity
is explicitly only a reuse of its exact statement). It preserves prefix
weights and does not assert that the hidden-label conditional distribution
on surviving prefixes is uniform. The local unconditional joint mass remains
1/N; this round does not sum it or infer any full-game bound. A possible next
deliverable is a weighted per-position statement that retains the reach
weight, with an independently proved two-run prefix construction. That is a
recommendation for lead review, not a silently substituted target.

## Statements and hypotheses

Full line-numbered definitions and theorem statements are preserved in
RR-LEAN-ROUND136-STATEMENTS.md. All results below are local model theorems.
File: docs/research/future-version/lean/refine/AspisRR136ExclusivePrefixAudit.lean.

| Line | Theorem | Claim and every logical premise |
| --- | --- | --- |
| 32 | single_window | No premise. SuppliedLabel (bytes guess) label iff label=guess. |
| 48 | first_test | No premise. The unchanged hiddenAt test for singleton/empty inventories and the first fixed adversary input is label=guess. |
| 57 | exclusive_coverage_false | b≠a is the diagnostic case selection. For arbitrary D and tables, the two exact exclusive programs do not satisfy FreshCoverage. This premise is satisfiable and is discharged by the explicit states used below. |
| 77 | reaches_second | No premise. Nonempty actual exclusive interpreter log iff label≠a. H and the full initial table are arbitrary data. |
| 92 | singleton_mass | No premise. Uniform equality mass is 1/N. |
| 101 | reach_mass | No premise. Uniform survivor mass is 1-1/N. |
| 111 | joint_mass | b≠a only. Uniform survivor-and-fixed-window mass is 1/N. |
| 124 | per_read_conditional_false | b≠a only. Reach mass positive, and conditional fixed-window mass is not ≤1/N. |
| 139 | concrete_conditional_false | No premise. Constant-0/constant-1 instance of the conditional-law failure. |
| 152 | chronological_identity | No premise. Reuses Round104.IndexedPrefixDisintegration verbatim; no new chronological law is proved. |

Types, tables, inputs, H, D, n, and label/guess values are data. Uniformity is
the explicitly defined finite mean, not a hypothesis. No new external contract,
axiom, structure, class, probability law premise, freshness premise or
conclusion-carrying field is added. No statement is promoted to the full
operational game, frozen client conformance or a composed security theorem.

## Validation and receipts

RR-LEAN-ROUND136-RECEIPTS.json preserves all six capped attempts, including
failed elaborations: exact command, source SHA256 and recovered source revision,
expanded X20 LEAN_PATH, exit, wall, peak RSS, swaps, admission/cgroup records,
and full stdout including every #print axioms. The collector reads receipts
only and matches exact source hashes to committed blobs.

| Attempt rr-r136-audit- | Exact source revision | Exit | Wall seconds | Peak RSS KiB | Swaps |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | f3cba89008d | 1 | 3.93 | 4445720 | 0 |
| 2 | 9d3930deb5c | 1 | 3.23 | 4447592 | 0 |
| 3 | e30736076a7 | 0 | 3.39 | 4455472 | 0 |
| 4 | 27cfc991bf7 | 1 | 3.85 | 4447428 | 0 |
| 5 | 6c7aed31622 | 0 | 3.14 | 4456444 | 0 |
| 6 | 95adcef9296 | 0 | 3.75 | 4454172 | 0 |

Metadata correction, preserving raw receipts: attempt2's command incorrectly
reported source_revision=local-record and attempt3 incorrectly reported
2b69f589. Their SHA256 values match the committed revisions in the table;
the collector records those exact recovered revisions. Final attempt6 reports
the correct full revision 95adcef929663fe88952f79797b2555376a5745c.
No unchanged compile was rerun to repair these metadata labels.

Final target AspisRR136ExclusivePrefixAudit.lean SHA256:
266ec2375c4c72a885bb5986a50b71f807b1ea256634b17ee3fc0c94d6cc1081.
Attempt6 is the final exact-source compile. All TEN final #print axioms outputs
are exactly [propext, Classical.choice, Quot.sound]; no external emission
axiom. Failed attempts' elaborator-generated sorryAx diagnostics are retained
and are never counted as validation. Failures were local rewriting, concrete
carrier normalization and instance elaboration; no memory failure. Arithmetic
was made symbolic before State instantiation; no limit was raised.

Every launch checked HOLD immediately before the slot wrapper; the compile
wrapper checks it again. No HOLD encountered. Commands:
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 120 bash W/p0/rr/rr50-compile.sh MODULE REV.
Compiler lean -j1 -M7000 -DElab.async=false, Lean4.36.0-rc2.
W=/home/dombarker/project-offloads/future-version-20261111.
MemoryHigh6442450944, MemoryMax8589934592, MemorySwapMax0; one lane scope
at a time. LEAN_PATH starts at W/p0/rr/objs-x20 followed by the exact contents
of W/p0/rebuild-x20/final/lean_path_verifier_bind.txt. Imported compiled objects
were reused by reference. No retired overlay, object-tree copy, dependency
build, package/manifest replay, Aeneas, Rust, arithmetic gate, SBF or unrelated
suite. No emitted source used, so historical emission hashes were not rechecked.

Obligation4 remains DONE at the Round90 accepted conditional authored-model
scope. The requested new conditional law and coverage inference are stopped
on the explicit local diagnostic; obligation12 remains OPEN. This does not
negate any complete-game security bound. Out of scope: obligations11–13;
joins; the endpoint; sum; epsilon12; Rust/client conformance.
Status: target not yet established.


Round136 landing review: review_landing.py HEAD origin/future-version exit0,
wall0.536s; reviewed1ee91c5dd65 againstf692a6c20d4. Receipt:
RR-LEAN-ROUND136-LANDING.json. Reports1/1 final exact-source clean X20 compile,
no forbidden constructs, raised limits, missing hashes, successful-source
sorryAx, out-of-lane paths or co-author lines. Only the authorized master
append is non-additive. Final fetch/merge exit0; merged StateRaw round14
additions only, with no imported RR source/dependency change. No unchanged
proof replay. Subsequent changes are records only. No X21/Pool credit.
Requested conditional claim stopped on the documented local counterexample;
actual-game bound and obligation12 remain OPEN.
Status: target not yet established.
