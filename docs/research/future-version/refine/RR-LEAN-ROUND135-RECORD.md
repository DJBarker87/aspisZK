# RR-LEAN Round 135 record

**The ONE requested deliverable is NOT completed.** No actual two-run
read-support certificate is claimed. This round audits a specific obstacle to
using the unchanged Round128 FreshCoverage or Round132 StoppedCoverage on the
exact Round134 stopped interpreter. It does not establish that the complete
game's requested read-support property is false.

Initial fetch/merge exit0: d48855dceea fast-forward to
2a1c57fd621aa0818e8d2c46a8e8f6a2a6edc3ad (origin/future-version).
Final fetch/merge also exit0; StateRaw round13 additions only, no imported RR
source change. Merge commit f02237cdf9b. Read all /Users/dominic/ZK/AGENTS.md,
security sections1–8, Round134 lead review and Round55's full thirteen items.
Client commit object checked: aee17fea8c4c1a015fe04de70cef1a283be2519e.
Read ASPIS-PIN-RECORD.md; no new Pool/X21 or emitted-source credit.
Only new lane files and the expressly requested master-record append.
No Rust, emitted Lean, old theorem, event, or interpreter definition changed.

## Statements and hypotheses

Complete statements, definitions, proofs and file:line references are in
RR-LEAN-ROUND135-STATEMENTS.md. All three results are LOCAL MODEL AUDITS;
none is client conformance, source-to-model refinement, an actual-game
certificate, a probability law, or a composed security theorem.

- AspisRR135StoppedCoverageAudit.lean:21 retained_trigger_obstruction:
  for arbitrary inventories and continuations, different first simulator
  input addresses i and j, and t i=some a, the exact Round134 stopped programs
  cannot satisfy Round128 FreshCoverage. The stopper always issues the query
  before testing either event. Inverting FreshCoverage leaves only retained
  (requires identical inputs) or fresh (requires t i=none).
- Line35 option_trigger_obstruction: for ANY output maps into Option X,
  Round132 StoppedCoverage also cannot relate those exact stopped programs.
  Its discard constructor cannot discard an ask. Its covered constructor
  reduces to the first obstruction; its other constructors have the same
  incompatible input/cache requirements. No cache-loss routing is attempted.
- Line55 height18_stopped_coverage_obstruction: the full, unchanged Round128
  node builder at Round89's source height, with the selected position0 leaf
  substituted by the constant0 or constant1 state and Round129's retained
  singleton parent baseline, still fails FreshCoverage after exact online
  stopping. The owning leaf is fresh in the common baseline; its sampled
  value is retained in both continuation tables. The left parent00 is cached;
  the right parent10 has different bytes. The proof uses the symbolic
  first_parent theorem, never unfolds the height18 tree. Inventories can be
  different between the two runs. No post-stop suffix is executed.

All types, D, inventories, indices, addresses, tables, continuations, answer
values and projection maps are data. The logical premises in the first two
results are exactly i≠j and t i=some a: they describe the diagnostic case,
not preconditions added to the requested coverage theorem. The height18
instance discharges both. Its remaining premises are SourceLeaf kind own
(the existing source-framing precondition) and own.position=0 (selecting the
concrete occurrence). No coverage, freshness, entropy or mass premise is
assumed. No axiom, new contract or conclusion-carrying structure was added.
All final #print axioms results use exactly
[propext, Classical.choice, Quot.sound]; no external emission axiom.

## Completed-build validity and attachment audit

Read Round86.CompletedRootsBody and its derivation from WellFormedTree,
Round89.uniform_valid and uniform_run_wellformed, and Round134.collect_run /
stopping_law. Completed-build validity verifies actual received answers and
child/event chronology in a full call. It permits cached answers. It does not
assert t i=none at a changed query, nor that the full build's suffix occurred
before an earlier stopping event. collect_run attaches the actual ordinary
and tagged logs but does not supply a coupling between substituted histories.

These facts are NOT used as an invented premise discharging the failed
FreshCoverage constructor. This diagnostic does NOT instantiate the whole
WellFormedTree/operational-game conjunction or attach the two inventories to
actual completed visits. Thus it is not a complete-game counterexample, and
not a false-obligation STOP for the requested read-support statement. In
particular, mere executed-address support is weaker than FreshCoverage;
the failure proved here must not be advertised as its negation.

Before/after: the unchanged Round128/132 relations remain uninstantiated for
the actual game. What is newly excluded is the attempted construction by
simply applying those constructors to Round134's retained-trigger programs,
including arbitrary post-execution Option projections. There is no silent
change to stopping time, carriers, outputs, cached answers, or quantifiers.
A future proof must define and justify how its two-run relation handles the
retained triggering read, then prove chronological support in both actual
histories. It cannot count this audit as the requested construction.

## Validation

RR-LEAN-ROUND135-RECEIPTS.json preserves all four attempts, full commands,
source hashes/revisions, exact X20 LEAN_PATH, scope admission and limits,
exit, wall, RSS, swap and every axiom result. The collector reads receipts
only. RR-LEAN-ROUND135-STATEMENTS.md preserves complete line-numbered source.

| Attempt | Source revision | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | ---: | --- | ---: | ---: |
| rr-r135-audit-1 | 16ef964aced | 1 | 0:02.53 | 4428968 | 0 |
| rr-r135-audit-2 | ca674eb3f12 | 0 | 0:02.61 | 4438252 | 0 |
| rr-r135-audit-3 | f1674b2e9a9 | 1 | 0:02.63 | 4429608 | 0 |
| rr-r135-audit-4 | 42fd995f989 | 0 | 0:02.76 | 4436916 | 0 |

Final source SHA256:
4d69a98e0cf50ddc69dd7ae28c9793ec0a44502e35c77d260c7ee83bb138c659.
Final source revision: 42fd995f989d82cf9a608e85be6db8bfa1f5cb6f.
Exact target: AspisRR135StoppedCoverageAudit.lean. Attempt4 exit0,
wall2.76s, peak4436916KiB, swaps0. One unused simp-argument warning remains;
it is not an elaboration or axiom failure. Attempt1 failed answer inference;
attempt2 passed before the statement was tightened to name own.position;
attempt3 failed syntactic rewriting; attempt4 is the final exact-source run.
Failed diagnostics are retained, never counted as successful evidence.

Each compile used:
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 120 bash W/p0/rr/rr50-compile.sh MODULE REV.
Compiler: lean -j1 -M7000 -DElab.async=false, Lean4.36.0-rc2.
W=/home/dombarker/project-offloads/future-version-20261111.
Full expanded paths and command argv are in the receipts. Each launch checked
HOLD immediately before fv_slot; the compile wrapper checked it again.
No HOLD encountered. MemoryHigh6442450944, MemoryMax8589934592,
MemorySwapMax0. One lane scope at a time; no cap increase or resource failure.
Only rr/objs-x20 followed by the exact X20 final verifier-bind path was used.
Existing imported objects were reused by reference; no object tree copied,
retired overlay used, dependency build or unchanged successful replay.
No full manifest/package, Aeneas, emitted-source, Rust/SBF or unrelated gate.
No emission source used, so historical emission hashes were not rechecked.

Obligation4 remains DONE in the Round90 lead-accepted conditional authored
operational-model scope. Obligation12 and round134 lead item1 remain OPEN.
Out of scope: obligations11–13 except the expressly requested obligation12
coverage subtask; joins; the endpoint; cache-loss routing; B-slot attachment;
the numerical bound; epsilon12; Rust/client conformance.

Next deliverable remains the actual two-run chronological read-support
certificate, with an explicit treatment of the retained triggering query.
Status: target not yet established.


Round135 landing review: review_landing.py HEAD origin/future-version exit0,
wall0.555s; reviewed16af3805b0d againstfde8f0e5929. Receipt:
RR-LEAN-ROUND135-LANDING.json. Reports1/1 exact-source clean X20 compile,
no forbidden constructs, raised limits, missing hashes, successful-source
sorryAx, out-of-lane paths or co-author lines. Only the authorized master
append is non-additive. No X21/Pool credit. Subsequent changes are records
only; no unchanged proof replay. Requested actual two-run certificate remains
OPEN. Status: target not yet established.
