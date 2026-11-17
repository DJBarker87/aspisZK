# Round 75 — sampler charge and input-binding stop

Initial HEAD: d3d5fb59c32. origin/future-version was fetched and merged first
(already up to date). Before landing, also merged the advanced origin at
1ddf4e3bf13 into bc17d46449d. Imported RR dependencies did not change. Client pin: aee17fea8c4c1a015fe04de70cef1a283be2519e.
Read the complete /Users/dominic/ZK/AGENTS.md, round-55 obligation list and
round-74 DESIGN RULING. This is a partial result on obligation 8.

## Established count; exact before/after

Before: Round72.paid retains adversary-origin occurrences only, and its family
has one final slot, with card ≤ Q_H+1.
After: Round75.paid retains adversary OR sampler occurrences in original order,
including cached and repeated reads. Round75.samplerReads is the number of
sampler-origin occurrences across the SAME whole run. No sampler-domain
restriction is imposed. Round75.before_after proves EXACTLY:

```lean
(paid H T).length = (Round72.paid H T).length + samplerReads H T
(family H T).card = (Round72.family H T).card + samplerReads H T
```

Round75.experiment_count (AspisRR75SamplerCharge.lean:69) proves
`family.card ≤ Q_H+Q_S+1` on the actual operational experiment. Its two
hypotheses are the existing pointwise adversary hash-call budget and
`samplerReads H T = Q_S`. The latter merely names the exact total by the
explicit numeric parameter Q_S: for every trace it is instantiated by reflexivity
with Q_S := samplerReads H T. It is not a new protocol premise or a sampler
budget assumption. No assumption of Q_S=0 is made. The paid list itself has
length ≤ Q_H+Q_S; the extra 1 belongs to the final-submission family.
Round75.charged_slot (:53) preserves each retained occurrence's actual strict
prior log and call inventory; it assumes only a valid list index.
Round75.split_count (:30) and before_after (:41) have no hypotheses; xs/H/T
are arbitrary data. These are deterministic MODEL accounting results, not
candidate selection, a Q22 law, or a source refinement.

Complete statements, including data quantifiers, definitions and file:line,
are in RR-LEAN-ROUND75-STATEMENTS.md. No events change. The intermediate count
widens conservatively under the express round-74 ruling. The endpoint must
later account for honest sampler work on the attacker's side of the metric.

## STOP: first-origin does not yet identify a producing transcript

The requested honest/simulator exclusion and its transcript-prefix transport
are NOT proved. The exact unresolved input is a simulator-origin
`frameAddress x (.challenge s) = Fixed.challengeInput s` (also `.advance s`).
Here s is a free event operand; its binding to the owning call's x is absent
from the retained obligation-8 operational interface. Equal input bytes alone
do not supply two recorded producing prefixes, so they cannot yet be
backtracked to equal statements or to the existing Collision event.

AspisRR75BindingAudit.lean:17,21 proves that these inputs are identical for
ANY owning public statements x and y when the state operand is the same.
Its simulator_cut (:27) proves the corresponding local chronological cut has
empty preceding log and no completed calls. These are LOCAL diagnostics only:
they are not an accepted-context counterexample, not an instance of the full
honest-code/provider/joint-law assumptions, and not a refutation of binding of
the verifier's genuine reached Q22 transcript. In particular this audit does
NOT establish that a deployed valid transcript reaches Q22 without binding its
statement. The stop is at the missing origin-to-transcript derivation; no such
stronger counterexample is claimed.

The distinction matters in the actual statements:

* VisitTrace.invoke (AspisRR26OperationalVisits.lean:28) lifts all code reads
  as simulator. It does not distinguish a proof's Q22 query from another read.
* Round73.queryChain and first_transcript_query attach the FINAL verifier's
  genuine row-31 chain to its first occurrence. Their conclusions contain no
  producing honest/simulator prefix or same-statement provenance.
* Round68.HonestCodeWellFormed3 combines commit/tree wellformedness, RootsBuilt
  and SavesStructured. Those clauses concern saves and trees, not the state
  progression of ordinary transcript queries.
* ChronologicalProviderFixed gives returned-log/evaluation equality, final
  table equality and a length cap. ConditionalTableLawFixed attaches the same
  private run to a distribution. Neither specifies the queried statement's
  transcript computation. They are retained, not silently strengthened.
* SourcePathsFixed (AspisRR23Targets.lean:68) is a separate source-path row,
  not a premise of Round71.accepted_cap or Round73.first_transcript_query.
  It cannot simply be inferred from those theorems. Even its backtracking
  consumer OriginPath.root_eq_of_state_eq requires TWO recorded paths with a
  COMMON suffix sequence, and concludes root equality, not statement equality.
  Inserting a recorded-prefix conclusion or a transcript conformance field
  as a new assumption would violate this round's no-new-premise instruction.

The X20 sampler audit did not find a valid-Q22 statement-erasing branch:
R1UnifiedSampler.samp row 0 uses PublicInitFrame on pubBytes and C1;
row 26 reseeds with the variant tag AND the preceding state; row 31 absorbs
its message into the preceding state and runs QuerySamplerBridge.sampler.
The latter reads the absorb input and eight squeeze/advance pairs.
R1DuplexSamplers.reseeded retains the preceding state through advance and
reseed. Thus the immediate query has a chained state, and a correct proof
needs its recorded producing history on BOTH sides. Merely observing that
an honest/simulator-origin read has the same input supplies neither that
history nor its relationship to the statement recorded in queried.
The invalid constructor branch returns `.queries (.error 0)` and is not a
valid Q22 output; no counterexample is claimed from that totalization.
Audited X20 source hashes are retained in RR-LEAN-ROUND75-INPUTS.json.

No new event, contract, hypothesis about honest transcript execution, or model
change was introduced to bridge this gap. In particular no unrestricted
state-injectivity assumption or origin-based whole-transcript-replay assertion
was used. No claimed NewStatement contradiction or collision witness exists
in this round. The two local diagnostic theorems carry no inequality premise
on x/y and establish only input independence, as their full statements show.

## Validation

Raw receipts: RR-LEAN-ROUND75-COMPILES.json; exact committed source hashes,
X20 path/hash and successful-attempt associations: RR-LEAN-ROUND75-INPUTS.json.
Each receipt retains command, source revision/hash, cgroup admission and
reservation, limits, events, peak, exit, time, RSS, swap and axioms output.

| attempt under W/receipts | target | revision | exit | wall s | peak RSS KiB | swaps |
|---|---|---|---:|---:|---:|---:|
| rr-r75-charge-1 | AspisRR75SamplerCharge | 65dc6265a7e | 1 | 1.78 | 4429856 | 0 |
| rr-r75-charge-2 | AspisRR75SamplerCharge | 0ef7f59833c | 1 | 1.72 | 4429428 | 0 |
| rr-r75-charge-3 | AspisRR75SamplerCharge | 8eed41bab60 | 0 | 1.78 | 4439988 | 0 |
| rr-r75-binding-1 | AspisRR75BindingAudit | 0ef7f59833c | 0 | 1.63 | 4422316 | 0 |

The two failures were local Boolean normalization/elaboration issues, fixed
by normalizing the induction hypothesis with Bool.decide_or. All attempts
are retained. No memory-pressure failure occurred. Clean final axioms:
challenge_input and advance_input use [propext]; simulator_cut and all four
count theorems use [propext, Classical.choice, Quot.sound]. No emitted
externals, added axioms or prohibited primitives. Failed-attempt diagnostics
are not evidence for final sources.

Each launch checked W/p0/HOLD (absent), then used FV_CAP_G=8 bash W/fv_slot.sh
ATTEMPT 180 bash W/p0/rr/rr50-compile.sh MODULE REV; the wrapper checked HOLD
again and invoked lean -j1 -M7000 -DElab.async=false. One scope at a time,
MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. The smallest independent
count module was attempted first. Fresh rr/objs-x20 and the X20 environment
of record were reused by reference; no retired overlay or copied tree.
Host lane footprint 54 MiB. New-file upload/rename; no key or artifact deletion.
No package-wide, manifest, Aeneas, SBF, Rust, arithmetic or runtime suite ran.
Only this round's two new modules were compiled; no unchanged regression.

Remaining blocker: derive the honest/simulator state's actual recorded prefix
and its owning statement from existing execution facts, then perform full
prefix transport into queried-or-Collision. The local input diagnostics do
not replace that theorem. Principles (1) and (3), obligations 9–13, joins and
the endpoint are out of scope. Status: target not yet established.
