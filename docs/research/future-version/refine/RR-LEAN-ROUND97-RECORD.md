# RR-LEAN round 97 — exact G/T transport; global attachment incomplete

**The ONE requested global deliverable is incomplete. Obligation8 remains
OPEN. Obligation4 remains DONE (Round90, lead accepted).** Client pin:
aee17fea8c4c1a015fe04de70cef1a283be2519e. These are conditional authored
operational-model results and local byte-shape audits, not implementation
refinement, Rust conformance, probability-law attachment or endpoint credit.

Read the complete /Users/dominic/ZK/AGENTS.md, the Round55 thirteen-item list,
the Round96 lead review in RR-LEAN-ROUND21.md and RR-LEAN-ROUND78-STOP.md.
First fetched origin and merged origin/future-version, both exit0; fast-forward
c7f92871002d686a0576b9b4881fb65f9fabb870 to
ca59291ea31eb12048d61164bddccec28cdc8283. A final fetch/merge also exited0,
already up to date. Only new Lean/record files and the authorized master
append. No old Lean/model/event, Rust, emitted code or HW-SPEC change.

## What is established

1. **G/T continuation transport is proved, including Invocation.after.**
   `run_seq`, `cuts_seq`, `prefix_cut` and `prefix_data` in
   AspisRR97CutTransport.lean prove the exact composition equations. Prior
   invocations become `extendCall tail v`, with the SAME publicInput, history
   and call, and `after = v.after ++ tail`. Prefix cuts have the SAME origin,
   input, answer, beforeLog and indexed call DATA; the record equality that
   Round96 warned against is never assumed.
2. **Exact prior inventory/publication congruence is proved.**
   AspisRR97InventoryTransport.lean proves Available' equivalence at EVERY
   supplied cut/id/position, openedPositions equality, raw pullback opened
   equality and prefix drawn-publication equivalence after extension. These
   need no honest/freshness/coverage premise: the observers ignore after.
3. **Paid occurrence indices and final-slot membership transport exactly.**
   AspisRR97PaidTransport.lean proves paid(T) = map(extendCut tail)(paid(G)),
   including duplicates/cache hits. Appended verifier work remains in T but
   contributes no adversary/sampler paid cut. The family and the extra final
   submission INDEX are equal across G/T. This is not final-slot selection or
   coverage, and not attachment of the first definition of a Q22 input.
4. **Matched/unmatched composition is proved on the literal root-bearing
   domain.** `root_cut_attachment` (AspisRR97RootCutAttachment.lean:21) handles
   EVERY accepted Candidate and EVERY actual non-honest game cut whose
   literal inputRoot is that candidate's root/kind. Off MissingLabelSHA2,
   Collision, DuplicateHonestLeaf, Outside2 and Reuse, prior publication is
   derived by Round95.unmatched_root_events. Round96 then gives selection,
   all22 prior Available', rawChoice legality and subset at an indexed paid
   experiment cut, count Q_H+Q_S+1, and the SAME subset at the original game
   cut. No selector-success or prior-publication antecedent remains in THIS
   ROOT-BEARING-CUT theorem.

Full statements, file:line, every premise and each claim's limits are in
RR-LEAN-ROUND97-STATEMENTS.md. In particular the root-bearing-cut antecedent
has NOT been hidden in a structure, source clause or top-level global claim.
The desired existential attachment from every accepted candidate is absent.

## Concrete parser gap and the unproved global step

AspisRR97ParserAudit.lean compiles against the current X20 objects:

* `squeeze_not_root_frame`: for every s,
  `Round96.inputRoot (Fixed.challengeInput s) = none`.
  Q22 squeeze input is duplex-state bytes plus marker1. Applying the literal
  root-bearing-cut consumer to a Q22 first-definition query therefore needs
  a producing-chain decoder on the pre-answer history, not an identification
  of those inputs.
* `row30_not_root_frame`: for every s and payload,
  `Round96.inputRoot (RawTranscriptFrameBytes.absorb s 30 payload) = none`.
* `folded_root_definition`: in the CURRENT imported definitions,
  committedRoot p 2 decodes wire bytes at offset7751; rowBytes p 30 is the
  framed offset7751/256-byte payload; rowBytes p 28 is the separate framed
  offset7495/32-byte payload. Round96's literal parser recognizes label28
  for kind2, not label30. Its kind2 parser-adequacy bridge cannot be supplied
  by unfolding the current accepted layout.
* `row30_existing_target`: existing collision target3 DOES decode the root
  at offset38 of the actual row30 frame. No new collision target or event is
  needed for this frame.

These are local, universally quantified byte/layout facts. They do not
invalidate any Round96 theorem, whose parser agreement was an explicit
antecedent. They are NOT a counterexample to the full accepted context, NOT
a false-obligation ruling, and NOT a client-failure assertion. No claimed
accepted-run theorem is weakened. The global obligation is not declared
false; it remains unproved.

The missing proof must decode each accepted root from the producing chain
visible before its actual Q22 first-definition query, with the correct
row30 folded-root position; prove that this is a pre-answer function of the
input and prior data; and connect the decoded root to a selected instance or
the exact existing unmatched event route. The first-definition origins and
the fresh verifier/final-submission branch must be composed on the SAME
accepted candidate. Family membership of the extra slot alone does not do
that. Neither a publication premise nor parser-adequacy callback is installed
to bypass these requirements. **No global theorem for EVERY accepted reused
candidate, with no cut/selection antecedent, is claimed.**

## Assumptions and validation

Retained: Round95.HonestRunsClassified (the SAME Round89 clauses plus
InstancePerCall), ChronologicalProviderFixed, ConditionalTableLawFixed,
universal total-first-read Q, ReusedAccept, the five charged-event exclusions,
and Round75 hash/sampler accounting. The root-cut theorem additionally retains
its literal accepted Candidate and actual non-honest root-bearing cut as the
universally analyzed branch. No new source/trust/law premise. The transport
and parser lemmas have only data and, where relevant, literal indexed-cut
membership. Every premise is audited in the statements record. Source/client
conformance, shared durable nonce-ledger and injective generation attachment
remain open at the unchanged pin.

RR-LEAN-ROUND97-RECEIPTS.json contains ALL14 attempts, full stdout/time/cgroup
receipts, exact commands, committed source revision/hash, expanded X20
LEAN_PATH, exit, wall, peak RSS, swaps and #print axioms. The collector is
read-only. Five final source hashes have clean exit0 compiles; their19 final
audits contain only propext, Classical.choice, Quot.sound or subsets;
folded_root_definition uses no axioms. No emission external appears.

| Final target | Receipt W/receipts/ | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---|---:|---:|
| AspisRR97CutTransport | rr-r97-transport-4 | 0 | 0:02.15 | 4427340 | 0 |
| AspisRR97InventoryTransport | rr-r97-inventory-1 | 0 | 0:02.09 | 4423116 | 0 |
| AspisRR97PaidTransport | rr-r97-paid-2 | 0 | 0:02.25 | 4425752 | 0 |
| AspisRR97RootCutAttachment | rr-r97-root-3 | 0 | 0:02.17 | 4426880 | 0 |
| AspisRR97ParserAudit | rr-r97-parser-4 | 0 | 0:02.31 | 4423472 | 0 |

All nine failed attempts are retained elaboration/simplification diagnostics,
not successful audits. Parser attempt1 reached Lean's default recursion-depth
limit while simplifying concrete lengthBytes256. It was replaced by the
symbolic List.length_ofFn width lemma, with no raised limit; the final proof
never evaluates the payload bytes. No memory kill, larger-cap rerun, or changed
math premise. Subsequent parser attempts fixed the implicit theorem argument;
all final sources are clean. No successful committed-source sorryAx.

Every launch checked HOLD immediately before FV_CAP_G=8 fv_slot.sh, and the
wrapper checked again. One scope at a time, MemoryHigh6GiB/MemoryMax8GiB,
MemorySwapMax0; lean -j1 -M7000 -DElab.async=false. Smallest changed module
first, then dependent modules; sources committed before launches. Exact
commands and reservations are in receipts. The existing fresh objs-x20 overlay
and unchanged X20 dependencies were reused by reference, with no retired
object path or copied tree. No unchanged full regression, manifest, Aeneas,
SBF, Rust gate, emission replay, wallet or key operation. No package-wide job.
review_landing.py is recorded separately in RR-LEAN-ROUND97-LANDING.json;
landing hygiene is not semantic closure.

Out of scope: **obligations9–13; joins(2)/(3); the endpoint**. Next concrete
deliverable: the pre-answer producing-chain root decoder (including actual
row30), Q22 first-definition/final-slot attachment, and the global theorem
with neither root-bearing-cut nor successful-selection antecedents.
Status: target not yet established.
