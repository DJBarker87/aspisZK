# Round 129 — exact cache-coverage obstruction

STOP on the proposed unconditional discharge of Round128 FreshCoverage. The requested (a) does not follow from reading every leaf and parent of a completed build. No replacement hypothesis is silently introduced. Parts (b) and (c) are not claimed, and obligation12 remains OPEN. This is a model obstruction, not a counterexample to the complete game or its security bound.

Merged origin/future-version FIRST: already up to date, remote 67cac4bfe07983e34f5de8e39985088d5f67f2e9. Read /Users/dominic/ZK/AGENTS.md completely, security sections1–8, Round55's thirteen obligations and the Round128 lead review at RR-LEAN-ROUND21.md:7835–7851. Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e. No emission, Rust, model definition or existing Lean source was edited.

## Exact claims and hypotheses

Full statements, definitions, source hash and line numbers: RR-LEAN-ROUND129-STATEMENTS.md. All results below are mathematical/model theorems, not source refinements or security mass bounds.

- AspisRR129CoverageObstruction.lean:20 first_parent: for every n and label array, nodes (n+1) labels 0 is an ask at nodeAddress (labels0) (labels1), with its entire continuation retained. No hypotheses beyond parameters; symbolic induction avoids expanding height18.
- :35 cached_changed_read: for any substitution D and both continuations/tables, i≠j and t i=some a imply NOT FreshCoverage D (ask i p) (ask j q) t u. These two hypotheses describe the counterexample's cache state; neither is added as a protocol assumption. Retained requires identical addresses; fresh requires t i=none. Thus neither constructor applies.
- :55 source_leaf_ne_parent: every source-framed leaf address differs from every parent address. SourceLeaf is the brief's inherited source-width precondition; the proof actually needs only the leaf's existing framing, and does not use its width. All remaining arguments are arbitrary parameters.
- :62 changed_parent: the explicit first-parent inputs for selected label all-zero versus all-one differ at byte1. No hypotheses. Only two Fin256 inequalities use decide; no large finite computation occurs.
- :73 height18_coverage_obstruction: for every kind and source leaf at position0, the explicit singleton baseline leaves its owning address fresh, yet the EXACT universal FreshCoverage premise in Round128.exact_honest_leaf_transport is false at source height18. SourceLeaf and position0 are inherited framing and the selected concrete occurrence, respectively; they do not carry the result. No freshness, coverage, probability law, collision exclusion or execution-join hypothesis is added. The proof chooses v=zero and w=one, retains the common baseline and owning cache entries, and inverts the first parent read.

The baseline has at most one entry: nodeAddress zero zero ↦ zero. It contains no leaf address. It can be produced by one ordinary parent read from an empty table with that received answer. The left run reads this cached parent; the substituted right run asks nodeAddress one zero. The leftmost parent is part of the full fixed-height builder, whose root is returned and whose later reads are retained in the continuation. Whether all addresses are read does not make that cached read fresh. Completion validity checks received answers and owning reads, not absence from a prior cache. No baseline repair or deletion is permitted by the Round128 transport.

Before/after: the Round128 transport statement is unchanged. Its forall v w FreshCoverage premise is NOT removed. A negation of that precise premise for an explicit finite baseline has been proved. No event, quantifier, carrier, conclusion or model has been weakened. The example does not establish failure on a collision-free/duplicate-free/SeedGuess-free complete history; those good-event and chronological attachments are exactly the unresolved work. It does not establish that the actual client produces this chosen labelled history. Consequently this is a STOP on the unconditional inference requested in (a), not a claimed complete-game false-obligation counterexample.

## Validation and receipts

Every compile used the X20 path of record, overlay W/p0/rr/objs-x20 first, read-only rebuild roots by reference, Lean4.36.0-rc2, -j1 -M7000 -DElab.async=false. Commands/source revisions/hashes, complete stdout, time/RSS/swap, admission logs, cgroup limits and memory events: RR-LEAN-ROUND129-RECEIPTS.json. Host prefix: /home/dombarker/project-offloads/future-version-20261111. Each command was FV_CAP_G=8 bash $W/fv_slot.sh <attempt> 120 bash $W/p0/rr/rr50-compile.sh AspisRR129CoverageObstruction <revision>. HOLD was absent before each launch and rechecked by the compile wrapper; one scope at a time. MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0. Admission reported no other running scopes; no pressure or OOM events.

1. rr-r129-coverage-1, source50fca626784, exit1, wall2.31s, peak4415000KiB, swaps0. Elaboration failures in the symbolic induction and implicit Public argument; preserved in receipts. Replaced proof, no limit change.
2. rr-r129-coverage-2, source98aadc08ba0, exit0, wall2.36s, peak4421940KiB, swaps0. Correct symbolic proof and byte discriminant. This revision used a larger-support baseline.
3. rr-r129-coverage-3, sourcea3b0eb5228e, SHA256 f806c2acf9260eac8ccaaace61aa432ee3be7119461d1309d3ab39d037ac76c6, exit0, wall2.39s, peak4422484KiB, swaps0. Final finite singleton baseline, hence a justified changed-source recompile. Five final axioms audits: first_parent [propext]; cached_changed_read [Quot.sound]; source_leaf_ne_parent [propext]; changed_parent [propext]; height18_coverage_obstruction [propext, Quot.sound]. No external axioms. The failed elaboration's sorryAx output is not a successful-source audit. Final warnings are unused source-width and simp arguments, not proof gaps.

No full manifest, runtime, adversarial suite or unchanged successful-source compile was run. Existing Round128 objects and X20 dependencies were reused by reference. review_landing.py is recorded separately after committing the records.

## Handoff

Established: the exact source-height conditional node-builder premise admits a finite cached-parent obstruction with a fresh owning leaf; full read coverage is insufficient for that premise. Not established: (a) its unconditional discharge, (b) actual honest-history transport, or (c) epsilon12. No probability constant or missing-label campaign mass is claimed. Obligation4 remains DONE at its accepted Round90 conditional authored-model scope; obligation12 stays OPEN.

Out of scope: obligations11–13 beyond the expressly requested epsilon12 work, joins, endpoint, and Rust conformance. Next deliverable: a cache-aware transport that handles moved cached parent reads, or a proved SAME-game bad-event inclusion and explicit mass charge for all coverage failures, followed by actual invoke/track/occurrence attachment. Merely assuming FreshCoverage again would not discharge this blocker.

Status: target not yet established.

Round129 landing review: review_landing.py HEAD origin/future-version exit0,
wall0.534s; reviewed b171aa2bd66 against67cac4bfe07.
Receipt: RR-LEAN-ROUND129-LANDING.json (both review runs preserved).
It reports1/1 exact-source clean X20 compile, no unsound constructs, raised
limits, missing source hashes, successful-source sorryAx, co-author lines or
out-of-lane paths. Only non-additive path is this authorized master append.
Final fetch and merge succeeded; the merge changed no file tree. No Lean
source changed after its final compile; subsequent changes are records only.
No X21/Pool credit. Obligation4 DONE; obligation12 and actual history transport
remain OPEN. Status: target not yet established.
