# RR-LEAN Round 138 — concrete kernel; obligation 12 OPEN

The ONE requested actual-game instantiation is NOT established. Compiling the
constant specialization does not close obligation 12. No actual-event epsilon12
inequality is claimed. The new epsilon12 definition records the requested
expression, not a proved probability bound.

Read /Users/dominic/ZK/AGENTS.md completely, security sections 1–8, Round55's
thirteen obligations, and Round137's lead review in RR-LEAN-ROUND21.md.
Initial fetch/merge origin/future-version exited 0, already up to date at
dc85553c353267896cb8630a8e10c6ae66ac11c7. Client scope remains
aee17fea8c4c1a015fe04de70cef1a283be2519e. ASPIS-PIN-RECORD.md read;
no Pool/X21, source refinement or emitted-code result is claimed.
New files only except the explicitly requested master-record append.

## Established statements and hypotheses

RR-LEAN-ROUND138-STATEMENTS.md preserves the FULL source, definitions, proofs
and line references. All four results are mathematical/model kernels, not
source-helper or complete source-to-model refinements or actual-game laws.

- AspisRR138GuessingInstance.lean:33 query_windows_bound: all windows in reads
  whose origin satisfies Round133.QueryOrigin (including verifier) are at most
  64 times their SHA compression calls. No logical premise. Arbitrary lengths,
  repeated reads and cached reads are counted.
- Line44 total_windows_bound: query windows plus submitted-proof windows are
  at most W_total = 64*(C_H+k*2276439)+k*55815. Logical premises: work bounds
  the verifier-inclusive compression sum by C_H+k*2276439; count bounds the
  proof list by k; parsed says each proof passes the existing model parser.
  These are explicit counting preconditions, NOT actual campaign attachments.
  The work premise is NOT a newly discharged source-budget theorem.
- Line61 joint_honest_build_control: for ANY placement of the entire
  Fin (16*S_h*3*2^18) → State vector into the historical leaf array, the two
  source-height builds satisfy ControlOblivious NodeSubstitution. No logical
  premise. The placement is arbitrary data; it is NOT an inventory attachment.
- Line72 honest_vector_guessing: for the product-uniform honest-sized vector
  and an adaptive miss-history guesser, hit mass is at most
  W_total*B/(2^256-W_total), B=16*S_h*3*2^18. Sole logical premise is explicitly
  W_total<2^256, as required by the brief. State cardinality 2^256 is proved.
  This has no public actual-game view; it is the independent-vector kernel.

C_H names adversary/sampler compression work, rather than oracle-read count.
S_h names honest saves. k names submitted attempts. The epsilon12 definition
is duplicate + W_total*B/(2^256-W_total) + seedGuess + coll. Its duplicate,
seedGuess and coll arguments are rational data placeholders, not identified
actual masses and not premises used by any theorem. No probability bound is
inferred just by defining this expression. Round124's SaveInventory-dependent
DuplicateHonestLeaf result and Round123's SeedGuess kernels are reused as
prior evidence only; no same-experiment composition has been established.

## Why closure is withheld

The lead's proposed source of transport, Round128.source_height_control,
proves ControlOblivious only. The actual Round137 theorem
transported_adaptive_guessing also requires vector-pair FreshCoverage on the
FULL memo tables, retained baseline, and programs producing the complete public
view. HiddenHistoryTransport's proof uses fresh_coupling with coverage;
control alone cannot replace this argument.

The existing Round135.height18_stopped_coverage_obstruction proves that the
literal coverage relation fails on the fixed-height family with a retained
cached changed parent, even with the owning leaf fresh at the baseline and
retained after sampling. Round129 and Round136 diagnostics remain unchanged.
These are local model obstructions, not a complete-game counterexample and
not a proof that the requested actual probability inequality is false.
Jointly changing the vector does not establish the missing coverage fact.

No theorem in the imported closure supplies actual B-slot sampling/inventory,
cache-loss routing to the existing Coll terms, complete public-view transport,
or identifies chronological HiddenLabelQuery and adaptive submitted windows
with hits. Adding coverage, a desired event inclusion, or an independence
hypothesis would merely retain the fact the task asks to discharge; none was
added to claim completion. Actual verifier compression attachment also remains
separate from the proved arithmetic. Thus the requested actual-game epsilon12
is OPEN, despite the concrete kernel compiling. No model/event was reshaped.

## Validation and receipts

RR-LEAN-ROUND138-RECEIPTS.json retains BOTH attempts, exact target/command,
source hash and matching committed revision, expanded X20 LEAN_PATH,
GNU time wall/RSS/swaps, admission/reservation, cgroup limits and axiom output.
RR-LEAN-ROUND138-COLLECT.py reads receipts only, never compiles.

| Attempt | Source revision | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | ---: | --- | ---: | ---: |
| rr-r138-instance-1 | b2f17e896f2 | 1 | 2.87 s | 4428408 | 0 |
| rr-r138-instance-2 | a2dbe68683f | 0 | 2.87 s | 4435796 | 0 |

Final source SHA256:
55617d5b1923366959ab59dba0b646e6a3a059fe686589e2639df3b6159fedaf.
First failure was Tree resolving to Mathlib's generic tree; fixed by qualifying
the existing provenance carrier. All four final axiom audits contain only
propext, Classical.choice, Quot.sound (control uses propext and Quot.sound).

Every launch checked HOLD immediately before admission and again in the
wrapper. Single lane scope, MemoryHigh=6GiB, MemoryMax=8GiB, MemorySwapMax=0.
FV_CAP_G=8 bash W/fv_slot.sh rr-r138-instance-N 120 bash
W/p0/rr/rr50-compile.sh AspisRR138GuessingInstance REV, with
lean -j1 -M7000 -DElab.async=false. W is
/home/dombarker/project-offloads/future-version-20261111.
LEAN_PATH is W/p0/rr/objs-x20 followed by the exact X20 record path file.
Only committed sources were staged by new-file rename. Dependency objects
were reused by reference, no retired overlay or object-tree copy. No memory
failure, raised limits, full regression, manifest, Rust/Aeneas/SBF, or raw
emission use. No keys were touched. Landing review recorded separately.

Obligation4 remains DONE at the accepted Round90 conditional authored-model
scope. Obligation12 remains OPEN. Out of scope: obligations11–13 except this
requested obligation12 attempt; joins; the endpoint; Rust/client conformance.
Next concrete deliverable: an actual two-run transport with justified cache-loss
routing and complete public view, then the same-event guessing/mass attachment.
Status: target not yet established.


Round138 landing review: review_landing.py HEAD origin/future-version exit0,
wall1.021s; reviewed382e73d5bf6 againstdc85553c353. Receipt:
RR-LEAN-ROUND138-LANDING.json. Reports4/4 exact-source clean X20 compiles:
three Round137 modules reused and one Round138 module newly compiled. No
forbidden constructs, raised limits, missing source hashes, successful-source
sorryAx, out-of-lane files or co-author lines. Two non-additive record paths
in the cumulative diff: this authorized master append and the inherited
Round137 lead-review append in RR-LEAN-ROUND21.md (not edited in Round138).
Final fetch/merge exit0, already current; no dependency changes or unchanged
compile replay. Subsequent changes are records only. Obligation12 remains
OPEN; no X21/Pool or endpoint credit. Status: target not yet established.
