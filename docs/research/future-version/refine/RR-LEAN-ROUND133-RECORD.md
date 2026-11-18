# RR-LEAN Round 133 record

**Partial deliverable. Item 3, the actual stopped-history certificate and its
HiddenLabelQuery mass bound, is NOT established. Item 4, epsilon12, is NOT done.**
No complete-game counterexample or false-obligation STOP is claimed.

Merged origin/future-version FIRST: fetch exit0; merge exit0, already up to
date (initial HEAD ad74d3ac12148e1de8bf5ce2e3398afa83076640,
origin/future-version 1adacd8fbdf12ff45f966f7d5692826e0feed2e1).
Read /Users/dominic/ZK/AGENTS.md completely, security sections1–8, the
thirteen obligations at the end of Round55, and Round132's lead ruling and
C_V addendum in RR-LEAN-ROUND21.md. Client pin remains
**aee17fea8c4c1a015fe04de70cef1a283be2519e** (commit object checked).
The pin record was read; no claim about the newer Pool pin or X21 is made.
New files only except the expressly authorized Round133 master append.
No old definition, model, oracle, emission, Rust or client source changed.

## Exact changes and claims

**1. Widening and old-arm inclusion: proved at the exact terminal inventory.**
Before: Round131.HiddenLabelQuery requires Round80.NonHonest, i.e. adversary
or sampler. After: NEW Round133.HiddenLabelQuery requires QueryOrigin,
i.e. adversary, sampler OR verifier. Simulator remains excluded. The old
Round131 event is kept byte-for-byte; old_included proves its inclusion for
EVERY identical read list and cut-indexed honest/shown inventory. Quantifiers,
chronological index, unseen-label test and literal in-bounds window test are
unchanged. This is the conservative event change authorized in Round132's
lead review, not a premise-removal claim about the old event.

preimage_included derives the new event from the EXISTING Candidate and
PreimageAt. semantic_preimage_included handles the WHOLE semantic preimage
arm of MissingLabelSHA2. The result retains an existential commitment-instance
id. Its reads are the actual terminal verifier replay tagged verifier;
honestFor enumerates exact owning LeafRead labels of that instance in the
observation, and shownFor is exactly the old all-roots same-instance
KnownLabel union. Those inventories are constant during this terminal replay,
after the pre-verifier honest-call cut. No global inventory is substituted.
There is no new assumption of an earlier adversary/sampler read, independence,
freshness or collision exclusion. The accepted height18 path and parent
window are reused from Round132.preimage_terminal_window.

This is a deterministic MODEL event inclusion. It does not yet identify this
instance-indexed terminal event with a bounded B-slot uniform label vector in
the actual multi-call campaign. It is not an emitted-code refinement.

**2. Named C_V and work accounting: proved from the MODEL verifier.**
C_V = 1111 * verifierMaxBlocks = **2,276,439** compression calls per
verification as an UPPER BOUND, not a measured/exact execution cost.
verifierMaxBytes = **131,072**, SelectedTranscriptParams.L.
verifierMaxBlocks = compressionCalls 131072 = **2,049**.
compressionCalls n = (n+72)/64 = ceil((n+9)/64), unchanged from Round132.

This constant is NOT merely named or assumed. addr_length proves that any
Addr L byte projection has length <= L. sampler_bound uses the actual
LiteralByteSampler.eval_eq address map; rows_bound follows the actual causal
40-row program. leaf_length handles the three actual selected-leaf formats
using slice/take bounds, including short/malformed Parsed input. Their maxima
are 514,162,162 bytes; every parent input is 65 bytes by nodeInput_length.
The bound is propagated through hashLeaves, runLevel, runLevels, the guarded
in-place/tail/slot programs, short circuit, and dV_aspisR33. verifier_bound
therefore proves the all-input length bound for Decision.verifier, including
rejections and cached reads. verifier_compressions combines it with the
EXISTING all-input AspisR33.verifier_issued <=1111. There is NO new verifier
length, count or compression premise in that theorem.

W counts ALL max(0,len-31) windows of adversary/sampler/verifier inputs.
W_le_compressions proves, for ANY tagged list:
W <= 64*(Round132.C_H reads + verifierCompressions reads).
window_budget consequently gives **W <=64*(C_H+k*C_V)** under the named work
budget and verifier ledger budget. campaign_verifier_compressions DISCHARGES
the latter for any list of at most k actual evaluated model-verifier logs,
allowing a different oracle for each log. The full interleaved campaign's
attachment to that log ledger is not asserted by the list theorem. C_H still
counts adversary/sampler SHA-256 COMPRESSIONS; it is never silently equated
with Q_H+Q_S. The deterministic bound charges overlaps, repeated/cached reads
and arbitrary non-honest input lengths without omission.

**3. Stopped-history certificate: OPEN.**
first_hit_preserved proves that stopping a concrete trace AFTER its earliest
HiddenLabelQuery input preserves the exact event and its cut-indexed
inventories. stopAtFirst is a deterministic trace transformer; no probability
law is inferred from it. It does not stop at cached-parent events.

stopped_window_kernel adapts Round132's generic abort-aware kernel to the NEW
origin set and exact W count. stopped_compression_kernel derives the exact
coefficient **64*(C_H+k*2276439)*B/2^256** for its product-uniform label vector
and window-hit test. The label-blind reference program and syntactic
Round132.StoppedCoverage remain EXPLICIT generic hypotheses. These are
conditional MODEL kernels, NOT the requested actual-history certificate.

Specifically still missing: construct the TWO-RUN full-cache relation for the
actual invoke/track/owning-read history, retaining the first bad-event marker
when either run encounters it, and routing each cached-parent stop without
throwing away an uncharged loss. Attach the actual instance-specific unseen
inventory to the sampled uniform B-slot labels. Honest-build descent from
Round132 still needs arbitrary-cache-read association and repeated-coordinate
handling. First-hit truncation alone proves neither joint-view equality nor
those cross-run facts. No unproved coverage, freshness, independence or mass
fact is relabelled as established. The existing Round132 certificate is not
silently asserted for the actual game. No actual adaptive
Pr[HiddenLabelQuery] bound is claimed here.

**4. epsilon12: NOT done because item3 and the adaptive label-window arm's
history attachment remain unproved.** No theorem composes a conjectural arm
mass through Round123. Round124's exact DuplicateHonestLeaf birthday result,
Round125's fixed-submission bound (stored bytes55815, exact windows55784,
conservative L55815), Round123's SeedGuess/hop, and existing Coll terms are
retained, with their original premises. No endpoint, joins, obligations11–13,
source-conformance or security-target credit is taken. Round55 obligation4
remains DONE at its accepted Round90 conditional authored-model scope;
that is distinct from this round's optional item4.

## Full statements and every hypothesis

RR-LEAN-ROUND133-STATEMENTS.md reproduces ALL four final sources with line
numbers, source SHA256, definitions, full theorem statements and proofs.
All new results are MODEL theorems. None is a local emitted-source helper,
complete source-to-model refinement or composed release security theorem.

- old_included: arbitrary read list/inventories and OLD event; inclusion
  preserves them exactly. No new execution premise.
- preimage_included/semantic_preimage_included: only the EXISTING Candidate
  and PreimageAt / semantic arm. Their complete fields are in Round56/64;
  the new statements add no hypothesis. honestFor and terminalReads are
  derived execution data, not supplied security certificates.
- bound_done/bind/ask: generic local composition. The ask address length and
  component bounds are local induction premises, discharged by each concrete
  caller; they are NOT premises of verifier_bound/verifier_compressions.
- addr_length, sampler_bound, rows_bound, leaf_length, leaves_bound,
  level_bound, levels_bound, inPlace_bound, tail_bound, slot_bound,
  merged_bound, decision_bound, verifier_bound, verifier_compressions,
  C_V_value: only the displayed input data. short_bound assumes bounds for
  its listed component programs; merged_bound discharges those. No source
  read-shape or input-length hypothesis is retained at the verifier theorem.
- compression_sum_bound: arbitrary list plus per-input length bound; this
  is DISCHARGED by verifier_bound when used on the verifier.
- W_le_compressions, queryWindows_length: arbitrary tagged list, no premise.
- window_budget: named C_H work cap plus verifier compression cap. This is
  trace arithmetic, not a claim those caps already attach to the actual game.
- campaign_verifier_compressions: at most k logs, and each is an evaluated
  actual MODEL verifier at some stored input/oracle/public/proof. These are
  ledger/call-association premises; all read lengths/costs are proved.
- fixed_windows: arbitrary fixed read list and explicitly product-uniform
  labels Fin B -> State. No adaptive-history independence is inferred.
- first_hit_preserved: arbitrary list and inventories, no hypotheses.
- stopped_window_kernel: arbitrary program/table data; syntactic two-run
  StoppedCoverage for each label vector; reference-program worst-case window
  cap. These are exactly the generic coupling/work preconditions, not actual
  campaign facts proved in this round.
- stopped_compression_kernel: the same uninstantiated certificate and named
  C_H/verifier work caps on the reference program's possible outputs. The
  displayed probability bound is a CONCLUSION; no mass bound is assumed.

No new axiom, sorry/admit, structure/class carrying a requested conclusion,
PlatformWord64 hypothesis or external-contract assumption. Every new theorem
has a #print axioms audit (the three composition helpers are audited from
AspisRR133WindowBudget). All31 final audits are subsets of
[propext, Classical.choice, Quot.sound]; no emitted external occurs.

## Validation and receipts

RR-LEAN-ROUND133-RECEIPTS.json preserves ALL11 attempts, failures included:
exact target, command/argv, full LEAN_PATH, source revision/hash, exit, wall,
peak RSS, swap, cgroup limits/events, admission and full #print axioms output.
RR-LEAN-ROUND133-COLLECT.py only reads receipts, never launches builds.

| Final exact target | Attempt | Revision | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---|---:|---:|---:|---:|
| AspisRR133HiddenLabelQuery | rr-r133-event-3 | f5080e5f2fe | 0 | 2.42s | 4436224 | 0 |
| AspisRR133VerifierBudget | rr-r133-verifier-3 | f220c9228cc | 0 | 2.85s | 4459164 | 0 |
| AspisRR133WindowBudget | rr-r133-window-3 | 48d04f0bddd | 0 | 3.00s | 4454248 | 0 |
| AspisRR133StoppedKernel | rr-r133-stopped-2 | df0fb553402 | 0 | 2.60s | 4447072 | 0 |

Smallest changed module first, then dependents, sequentially. Every launch
checked W/p0/HOLD immediately before FV_CAP_G=8 bash W/fv_slot.sh
rr-r133-<step>-<n> 120 bash W/p0/rr/rr50-compile.sh <target> <revision>;
the compiler wrapper checked HOLD again. No HOLD encountered. Every scope
MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0; lean -j1 -M7000
-DElab.async=false. Admission records current aggregate reservations.
LEAN_PATH = W/p0/rr/objs-x20 FIRST, then the exact X20 final
lean_path_verifier_bind.txt contents. Dependencies reused by reference,
no retired overlay, object-tree copy, cold rebuild or package/manifest job.
All host writes under W/p0/rr (fv_slot owns its instructed receipt paths).
No resource failure, raised limits or unchanged successful-source replay.
Seven failed elaborations are retained; no final source has sorryAx.

Final fetch/merge exit0, merge commit f12ff681717; changes were unrelated
State/owner records. No Round133 source or dependency changed, so successful
exact-source receipts were reused without an unchanged replay.
The complete frozen release manifest was not run: this is focused model
work, not a formal release result. No runtime/adversarial/SBF/Aeneas gate was
rerun for unrelated Lean additions. Landing review is recorded separately.

Out of scope: obligations11–13; joins; the endpoint; Rust/client conformance.
Next deliverable: the actual first-event/cache-stop full-history certificate
and B-slot inventory attachment, followed by the two adaptive masses and
epsilon12. The actual mass obligation remains OPEN.
Status: target not yet established.

Landing review: RR-LEAN-ROUND133-LANDING.json, exit0 wall0.768s,
head4bb641c7955/target0dead14e5d7. Four of four final exact-source hashes
have clean X20 compile evidence; no successful-source sorryAx, forbidden
construct, raised limit, co-author or out-of-lane path. The inherited
RR-LEAN-ROUND21.md change is initial lead commitad74d3ac121's C_V addendum;
this round did not edit it. Only other non-additive change is the authorized
master append. Host lane footprint99MiB. Final hash/receipt and whitespace
audits passed. No Lean source changed after its successful compilation.
Records only after review; no unchanged successful proof replay.
Status: target not yet established.
