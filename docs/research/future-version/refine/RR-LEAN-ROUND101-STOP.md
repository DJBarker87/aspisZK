# Round 101: STOP on the unrestricted coordinate-family statement

The ONE deliverable is not established. The generic statement as written
allows repeated addresses; on that domain it is false. This is a symbolic
statement audit, not a counterexample to the intended Q22 event intersected
with no Coll, and not an assertion that the distinct-address theorem needs a
new probabilistic assumption. No requested bound was added as a hypothesis.

Read the complete /Users/dominic/ZK/AGENTS.md (including security sections1-8),
the thirteen obligations at Round55, and the entire Round100 lead plan at the
end of RR-LEAN-ROUND21.md (1775f03af9c). Initial fetch and merge both exit0;
prework HEAD1775f03af9c704d1f5c9332332323f142c2e0a31, initial merge
0e70113104d2dfc644b871a9e8bba5d91ea60ffe, merged remote parent
15aaa3b97024f5af38ad571bb65df4d2be7ccb52. Before landing also merged current
origin/future-version12b0277afeae35dc37d9f49c1e763f76395fce2d (record-only
round100 landing); exit0. Client pin remains
aee17fea8c4c1a015fe04de70cef1a283be2519e. No Rust, emission, library, existing
Lean/model/event or key is changed. New files only except the requested master
append.

## Exact obstruction and interpretation

Take any finite answer type A with more than one element. Set all eight
addresses a_0,...,a_7 to one constant address a and start with t(a)=none.
The addresses are fixed before all answers and hence independent of those
answers. Every address in this family is absent at its own FIRST read: the
shared first-definition index is0. All eight reads are executed and logged.
Later occurrences use the one sampled value. Let the scanner return the
Boolean equality of its first two inputs, with finite containment set
S={true}. The actual lazyMean mass of membership is1. The i.i.d. eight-answer
product mass is1/card(A), strictly smaller. The six unused coordinates are
integrated out by symbolic resampling; no enumeration of product answers.
For A=Fin2 this gives1 versus1/2 and a closed Lean counterexample.

This audits the literal phrase "each fresh at its own first read"; it does
NOT claim each of the eight sequential OCCURRENCES is fresh. If the intended
precondition means eight distinct first-definition events, that is exactly
the missing restriction exposed here. It excludes this example, and the
intended theorem is then still open. Do not silently identify these two
statements. A family indexed by firstIdx need not be injective: Round100's
minimum theorem explicitly permits duplicates.

The missing structural condition is stated, not assumed, as the Lean Prop:

    AspisRR.Round101.DistinctReservedCoordinates address :=
      Function.Injective address

It is NOT an additional law of the oracle or a new cryptographic assumption.
ConditionalTableLawFixed is consistent with repeated adversary queries and
cannot repair them: law_and_counterexample combines the established
abort_joint_law with the failing continuation bound; two_answer_counterexample
has no Prop premises. That conjunction is deliberately not a claim that the
abort code executes the adversary's reads: the generic plan quantifies over
ANY continuation. No stronger law is proposed as an assumption. The alternative
comparison for a noninjective family is to a pre-sampled TABLE, whose coordinate
answers repeat on equal addresses; that is not the requested i.i.d. VECTOR law.

## Exact established facts and hypotheses

All are authored mathematical/oracle-interpreter model facts, not source
helpers, source-to-model refinement, EarliestQ22ScannerDomination or a composed
security theorem. Full source with every statement/binder and file:line is in
RR-LEAN-ROUND101-STATEMENTS.md; source is
lean/refine/AspisRR101RepeatedCoordinates.lean, SHA256
01d816fb06be17d1136191964ccbff6791af409acae66b05395b372211a347f2.
Namespace is AspisRR.Round101. Type/data binders I,A,O,n,a,t,out,score,H and
address carry no security hypothesis. DecidableEq I is the interpreter's table
index requirement; Fintype A and Nonempty A are the uniform-mean requirements.
Classical decidability is used for the equality indicator. No external contract
or emission axiom occurs.

| Theorem / source line | Claim and all Prop premises |
|---|---|
| discard_mean:21 | Integrating n additional reads with an output-only score preserves that score. No Prop premise; induction on n, both cached and fresh cases. |
| family_fresh:41 | All eight coordinates are absent initially. Only fresh:t a=none, exactly the named local freshness precondition. No finite/decidable index or answer instance needed. |
| repeatedEight_trace:46 | Eight actual log entries, all(a,H a), and returned pair(H a,H a). No Prop premise. |
| repeated_mass:53 | Equality test has lazyMean mass1. Only fresh:t a=none. |
| independent_mass:66 | Two independent uniform answers agree with mass1/card(A). No Prop premise. |
| independent_eight_mass:77 | Eight-coordinate product mean of the same equality predicate is1/card(A). No Prop premise. Two symbolic resample_cell bijections. |
| unrestricted_family_domination_false:104 | Negates the requested inequality for the repeated family. Only fresh:t a=none and nontrivial:1<card(A), satisfied by the closed witness. |
| law_and_counterexample:117 | ConditionalTableLawFixed(abortSimulator())1(abortCode()) AND failure of domination from empty table. Only nontrivial:1<card(A). The existing law is proved, not hypothesized. |
| two_answer_counterexample:126 | Same conjunction for I=Unit,A=Fin2. No Prop hypothesis. |
| repeated_not_distinct:141 | The repeated family fails DistinctReservedCoordinates. No Prop premise. |

No hypothesis is substituted for the domination theorem. DistinctReservedCoordinates
is a named open structural correction; it is not a field or premise of any
coverage result. The requested generic induction/coupling proof and its Q22
instantiation are not supplied after this STOP.

## Q22 scope

Round84.frames_separate separates advance from squeeze addresses. It does
not assert distinctness BETWEEN two squeeze addresses. Round96.inventory_eq
fixes S after completion of its owner under InstancePerCall and structured
saves; it does not establish distinctness of squeeze-chain states. Round44's
kernel remains a finite-counting result; it is not applied here. For the
intended chain intersected with no Coll, a distinctness restriction may be
DERIVABLE. This run does not prove or refute that derivation, and does not
claim this repeated-address example satisfies the Q22 linkage/no-Coll event.
Next deliverable: make the intended distinct-first-definition condition
explicit, derive it from the unchanged Q22/no-Coll event (or compare using a
quotient of addresses), prove the corresponding generic coupling, and then
instantiate the unchanged scanner event. No event, metric or target is changed.

## Validation actually run

RR-LEAN-ROUND101-RECEIPTS.json preserves ALL5 raw capped attempts with exact
command, source revision/hash, expanded X20 LEAN_PATH, exit, wall time, peak
RSS, swap, admission/reservations, memory events, and full axioms output.
The collector only reads receipts; it launches no compile.

| W/receipts/ attempt | Source revision | Exit | Wall seconds | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| rr-r101-coordinates-1 | 1155300cb02 | 1 | 2.28 | 4429992 | 0 |
| rr-r101-coordinates-2 | d09fc363f30 | 1 | 2.35 | 4429820 | 0 |
| rr-r101-coordinates-3 | 623d5a90cf5 | 1 | 13.79 | 4501356 | 0 |
| rr-r101-coordinates-4 | b8513527f1d | 1 | 2.92 | 4435536 | 0 |
| rr-r101-coordinates-5 | d48969d0fbf | 0 | 2.29 | 4438740 | 0 |

Attempt1: cached-table simplification and an implicit answer type.
Attempt2: doc-comment placement before omit. Attempt3: elaboration heartbeat
limit specializing the closed witness; replaced implicit inference by explicit
I=Unit,A=Fin2 without unfolding the product mean. Attempt4: classical versus
concrete indicator instance; retained the generic indicator explicitly.
No memory kill or raised heartbeat/RSS cap; no unchanged rerun.
Final10 audits: family_fresh has no axioms; repeatedEight_trace uses[propext];
repeated_not_distinct uses[propext,Quot.sound]; all other final audits use exactly
[propext,Classical.choice,Quot.sound]. Failed diagnostics are not success evidence.

Every compile was the smallest and only changed module, from committed source:

    FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 \
      bash W/p0/rr/rr50-compile.sh AspisRR101RepeatedCoordinates REV
    lean -j1 -M7000 -DElab.async=false -o W/p0/rr/objs-x20/MODULE.olean.new W/p0/rr/src/MODULE.lean

W=/home/dombarker/project-offloads/future-version-20261111. HOLD checked before
EVERY launch and again by wrapper; one scope at a time. MemoryHigh6GiB,
MemoryMax8GiB, MemorySwapMax0. X20 rr/objs-x20 first, then the rebuild path of
record (base sha256 f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2).
Sources replaced via .new then rename, no copied object tree or retired overlay.
Dependencies reused by reference. No package/full manifest, Rust/Aeneas/SBF,
runtime, arithmetic gate or unchanged regression replay. No pinned emission
was used or checked for a source-refinement claim. Landing review is separate
in RR-LEAN-ROUND101-LANDING.json and cannot certify the missing theorem.

Obligation4 remains DONE at Round90's accepted conditional authored operational
model scope; no premise or conclusion changed. Obligations1-8 retain their
previous scopes. Obligation9 remains OPEN. Out of scope: obligations10-13,
joins(2)/(3), the endpoint and Rust conformance.
Status: target not yet established.
