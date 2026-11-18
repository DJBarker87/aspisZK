# Round 112 — campaign sum not established

Status: target not yet established.

The ONE requested deliverable is NOT established. Obligation 9 stays OPEN.
This is an incomplete proof attempt and interface audit, not a false-obligation
STOP or an accepted-domain counterexample. No new theorem, probabilistic
assumption, weakened event, or alternate bound is offered as the deliverable.

## Integration and scope

Read the complete /Users/dominic/ZK/AGENTS.md, worktree AGENTS.md, Round55's
thirteen-item list and the entire Round111 lead review. Initial HEAD
c05141d5911; fetched origin and merged origin/future-version FIRST, exit0,
fast-forward to 7e9b32ec76a. Branch aspis/rr-lean-20261116. Client pin remains
aee17fea8c4c1a015fe04de70cef1a283be2519e. X20 remains the environment of record.
Only new records and the authorized Round112 master append change. No Lean,
model, selector, Rust, emission, library, wallet or key changed.

## Exact requested statement (UNPROVED)

With the SAME experiment and operational-model premises of
Round111.earliest_E_i_inclusion, define A to be accepted reused off
MissingLabelSHA2, Collision, DuplicateHonestLeaf, Outside2/OutsideAt2 and
Reuse/ReuseAt. The requested campaign inequality is

    Pr[A] <= (Q_H + Q_S + 1) * C(264*k,22) / C(262144,22).

Here Q_S must remain explicit, and the final verifier submission contributes
ONE slot. The brief's k must bound the historical saving-call count for each
selected owner; Round111's actual cap is indexed by
Round71.k f.beforeCalls f.beforeCalls.length chosen.owner.2.1. A uniform-k
specialization must retain that meaning. This record adds no such hypothesis
and claims no new instantiation of the wallet-conformant k=1 scope.

At k=1 the requested right-hand side is SYMBOLICALLY

    (Q_H + Q_S + 1) * C(264,22) / C(262144,22).

No numeral reduction was run. This displayed specialization is arithmetic
notation for the requested bound, NOT a theorem about its left-hand side.
There is no compiled full Lean statement or #print axioms output for this
campaign inequality; none is fabricated below.

## Specialization audit

1. AspisRR111SelectedScanner.lean:79 defines E_i using slotCut, the selected
   Eligible' prefix and ScannerInside on the reconstructed observation oracle.
   It does not include all-eight squeeze freshness, full logged scanner-chain
   receipts, the total-read budget, or no-Collision. The scanner computation
   in that predicate alone does not assert that every cell it uses was logged.
2. AspisRR110PrefixSelector.lean:22 defines Eligible' as Round105.Eligible plus
   PrefixChain. AspisRR105PrefixSelector.lean:64 checks ONLY current-address
   freshness. PrefixChain supplies the absorb and advances THROUGH the selected
   offset, not initial absence of every squeeze address of that chain. Thus
   simply unpacking Eligible' does not supply the round102 event premises.
3. AspisRR102ScannerDomination.lean:21 defines ChainScannerEvent with full
   ChainReceipt, ALL EIGHT initial cache absences, total-read budget and
   no-Collision on before ++ actual continuation log. earliestQ22_coverage
   (AspisRR102Q22Kernel.lean:103) bounds precisely that restricted event.
   Neither this theorem nor EarliestQ22ScannerDomination states an
   unconditional bound for E_i as currently defined.
4. Round111.earliest_E_i_inclusion, AspisRR111Inclusion.lean:20, retains the
   all-eight freshness witness separately in its CONCLUSION. Its premises
   retain the total-read bound and charged-event exclusions. These facts are
   available for accepted witnesses and must be kept when proving a subevent
   inclusion into ChainScannerEvent. This audit does not refute that route
   or the requested campaign inequality. In particular, it is not a reason
   to add freshness or a per-index mass estimate as a new assumption.
5. Round104.trace_indexed_law (AspisRR104TracePrefixLaw.lean:44) disintegrates
   at a deterministic CHRONOLOGICAL query index. Round111's family coordinate
   is a PAID index or its final slot, with a separate chronological j. A proof
   must transport those coordinates while preserving actual prefix mass.
6. AspisRR111IndexedEvent.lean:15 defines finalIndex by findIdx over the
   completed observation using the final proof's actual query addresses.
   Its documentation explicitly says it asserts no stopping-time law.
   slotCut (:22) uses that index only when the paid coordinate is the final
   slot, filtered by verifier origin and final inventory. slotCut_eq (:33)
   proves deterministic agreement with the inclusion witness, not a law for
   this selected index. Round104 therefore cannot be applied to finalIndex
   by merely substituting its run-dependent value for deterministic i.
   Summing all verifier query occurrences would lose the requested ONE-slot
   count. No such replacement is made here.

The missing work is a proved specialization retaining the clean accepted
witness's chain/freshness/budget facts, transport through the paid-index law,
and a final-verifier law that pays once. Then the actual campaign union and
uniform historical-k envelope must be composed. The claimed intermediate
Pr[E_i] <= Pr[Eligible'(i)]*kernel is NOT established by the inspected sources.
No counterexample to the requested accepted-event inequality has been proved;
this is remaining proof work, not a new external blocker or law assumption.

## Validation and receipts

No Lean source changed and no compilation was launched. Hence there is no
new compile target/command, source revision/hash, exit/wall/RSS/swap or axioms
audit. A read-only host check found HOLD absent; no build used that check as
compile authorization, and no host file was written. No package/manifest,
Rust/Aeneas/SBF, emission, or unchanged regression replay occurred.

Reused evidence, NOT rerun:
- RR-LEAN-ROUND111-RECEIPTS.json, rr-r111-inclusion-2: exit0, wall2.38s,
  peak4437620KiB RSS, swap0; earliest_E_i_inclusion uses only
  [propext, Classical.choice, Quot.sound].
- RR-LEAN-ROUND104-RECEIPTS.json, rr-r104-trace-law-5: exit0, wall2.24s,
  peak4437040KiB RSS, swap0; trace_indexed_law uses only
  [propext, Classical.choice, Quot.sound].
- RR-LEAN-ROUND102-RECEIPTS.json, rr-r102-kernel-3: exit0, wall2.28s,
  peak4440196KiB RSS, swap0; earliestQ22_coverage uses only
  [propext, Classical.choice, Quot.sound].
Their exact commands, source hashes/revisions, X20 LEAN_PATH and raw resource
receipts remain in those files. They establish their earlier statements only.
RR-LEAN-ROUND112-RECEIPTS.json hashes the unchanged audited source files;
RR-LEAN-ROUND112-LANDING.json records review_landing.py separately. Landing
hygiene cannot establish the missing campaign theorem.

## Handoff

No campaign inequality or epsilonCoverage attachment is established.
No premise is added, removed or weakened. Obligation4 remains DONE at the
Round90 lead-accepted conditional authored operational-model scope;
obligation9 remains OPEN. Out of scope: obligations10-13; joins(2)/(3);
the endpoint; Rust conformance. Next deliverable remains the SAME campaign
sum, including the clean-event specialization and single-final-slot law.
Status: target not yet established.

Final integration: fetch/merge origin/future-version exit0, already up to date
at 7e9b32ec76aa23d8cb78bf73caacc182ede54440. Landing review exit0,
wall0.228s, reviewed315ba19d1b1, trial merged tree3794c351d4eb; zero new
Lean files, no out-of-lane change, unsound construct, raised limit or co-author
line. Authorized master append is the only non-additive change. Subsequent
changes are records only. No campaign theorem or new compile evidence.
