# Round 115 — origin gate and inclusion; requested bound and sum INCOMPLETE

Status: target not yet established. Obligation9 remains OPEN. The requested
ONE deliverable, including its fallback gate/inclusion/per-index-bound package,
is **not complete**. The prefix-origin replacement and accepted-event inclusion
are proved; the chronological per-index product bound and campaign sum are not.
This record does not substitute a local scanner bound for that missing result.

Merged origin/future-version FIRST: fetch and merge exited0, fast-forward
b7d3461b195 to85bc6b4125c. Read /Users/dominic/ZK/AGENTS.md completely,
worktree rules, the Round55 thirteen-obligation list and the ENTIRE Round114
lead review in RR-LEAN-ROUND21.md. Client pin remains
**aee17fea8c4c1a015fe04de70cef1a283be2519e**. X20 is binding. New files only,
except the expressly requested Round115 master-record append. No Rust,
emitted Lean, Aeneas/library, pre-existing event/selector or key was changed.

## Established claims and complete statements

The complete line-numbered definitions, theorem statements, hypotheses and
proofs are preserved in [RR-LEAN-ROUND115-STATEMENTS.md](RR-LEAN-ROUND115-STATEMENTS.md).
These are authored operational-model results and a local model diagnostic,
not emitted-source refinements or a composed security theorem.

In lean/refine/AspisRR115OriginGate.lean:

- :16 `OriginGate origin` is exactly `origin = adversary OR origin = sampler
  OR origin = verifier`. Its sole argument is the causal origin; it has no
  answer, completed run, finalIndex or Invocation.after argument.
- :21 `E''_j` retains Round113's exact chronological cut, length, prefix-only
  selector, Eligible', selected absorb and prior owner/kind inventory, and
  the FULL ChainScannerEvent (chain receipts, all-eight initial absence,
  total-first-read budget, no-Collision, raw scanner containment). Only
  PaidOrFinal is replaced with OriginGate. D is no longer a parameter of
  this event because the gate no longer uses finalIndex D.
- :32 `paidOrFinal_origin`: for D,H,T,j,f, Round113.PaidOrFinal D H T j f
  implies OriginGate f.origin. The sole hypothesis is the old gate, used
  only in the deterministic implication; this is not a probability premise.
- :40 `E_prime_subset`: for D,iv,Q,H,T,j, Round113.E'_j D iv Q H T j implies
  E''_j iv Q H T j. The old-event hypothesis is precisely the inclusion's
  antecedent; no assumption was added to the game.
- :47 `originGate_prefix`: for any QueryCut f, OriginGate f.origin equals
  OriginGate (prefixOfCut f).origin, with no hypotheses.

In lean/refine/AspisRR115Inclusion.lean:

- :18 `accepted_E_double_prime_inclusion` has the complete unchanged
  Round113.accepted_E_prime_inclusion operational premises and concludes
  `exists j, E''_j iv Q H T j` for the SAME experiment T and oracle H.
  Before/after: the conclusion `exists j, Round113.E'_j D iv Q H T j`
  becomes `exists j, E''_j iv Q H T j`; H,G,T,z, the quantifiers, accepted
  event, charged events and budgets are unchanged. It applies the old
  inclusion and E_prime_subset, with no candidate or law assumption added.
  Every retained hypothesis: ChronologicalProviderFixed and
  ConditionalTableLawFixed (existing authored operational realization/law);
  SourceOpeningBudget (existing source envelope); HonestRunsClassified on
  the actual calls (existing classification); universal total-first-read
  budget Q; RootSplit.ReusedAccept (the event antecedent); exclusion of the
  SAME MissingLabelSHA2, Collision, DuplicateHonestLeaf, Outside2 and Reuse;
  adversary hashCalls <= Q_H; and samplerReads = Q_S. x0,n,c,sample,runs,code,
  nc,pc,adv,D,coins,iv and H are unchanged data/parameters. No new trust fact.

## Freshness audit: precise scope and limitation

Round110.Eligible' is `Round105.Eligible AND PrefixChain`. Its freshness
clause is only `forall value, (f.address,value) notin f.log`. Neither that
clause nor PrefixChain requires absence of OTHER squeeze coordinates.
The lead review's sentence that every later chain block fails Eligible'
after the earliest one therefore is not a consequence of those definitions.

lean/refine/AspisRR115FreshnessAudit.lean:109, `two_eligible_prefixes`, supplies
a checked local witness, for arbitrary DATA x:Public and base:Leaf and with
NO hypotheses. It produces the same completed-publication past and two
selections at blocks0 and1. Both verifier-origin prefixes satisfy the EXACT
unchanged Eligible'. The second log is the first log followed by the first
squeeze (answer val9) and its advance to the second block; the first squeeze
is expressly proved to belong to the second prefix. Its symbolic producers
are rootFrame->val1, advance(val1)->val2, opening(row31)->val3, and
advance(val3)->val4. Both decodeRootAt results recover the same root val0
and kind2. A completed depth-zero call supplies the actual selectOwner
witness, including its drawn root and treeBuilt marker. The construction
does not assume decoding, eligibility, selection or the target count.

`val_injective` (:17) has no hypotheses and proves injectivity of the
constant-byte State embedding. Private producer/decoder helpers have only
the explicit local membership/uniqueness and parser/linkage interfaces
printed in the complete source. They are discharged in the concrete witness;
none becomes a premise of the inclusion or a new operational contract.

**This is NOT a counterexample under all of the requested operational
experiment premises.** In particular, the past is depth zero, and the two
prefixes have not been embedded in VisitTrace.experiment of a production
honest code or an accepted game. It does refute the proposed generic
freshness implication on Eligible' itself. No false-obligation STOP or
accepted-domain counterexample ruling is asserted. No factor8/24 substitute,
changed Eligible', extra independence law, post-selection law or count
hypothesis was introduced.

An explicit additional PREFIX test for prior squeezes of the selected chain
is a possible repair to investigate: the accepted earliest witness carries
all-eight absence, so it may preserve inclusion, while rejecting later
verifier blocks. It would be an additional event/gate change and is NOT made
in this landing. The user's optional question about this repair remains
separate from the proved claims. Alternatively, the exact origin-only
proposal needs a stronger operational counting proof than the current-
address freshness argument. The full-game count has not been disproved here.

## Remaining mathematical work

The actual chronological product inequality

`E[1{E''_j}] <= E[1{Eligible'(j) AND OriginGate(origin(j))}] *
 C(264*k,22)/C(262144,22)`

is OPEN. Round104.trace_indexed_law and Round102.earliestQ22_coverage,
and Round114's deterministic-prefix helpers, are reused, not claimed to
supply the missing transport automatically. In particular the exact residual
program/cache, selected absorb/frame, and selected-owner source cap with the
brief's uniform Round71.k <= k still need to be composed through the stopped
prefix. This round adds no theorem claiming that composition. No probability
bound at k=1, pointwise Q_H+Q_S+1 count, sum, or epsilonCoverage attachment is
claimed. The next deliverable remains this per-index bound and a justified
prefix counting interface, followed by the campaign sum. Obligation9 OPEN.
Obligation4 remains DONE at the Round90 lead-accepted conditional authored
operational-model scope; its statement and assumptions were not changed.

## Validation and receipts

[RR-LEAN-ROUND115-RECEIPTS.json](RR-LEAN-ROUND115-RECEIPTS.json) contains every
attempt's source revision, exact SHA256, command, expanded X20 LEAN_PATH,
stdout/stderr, exit, time.log, scope timestamps, memory admission and cgroup
limits/events. The collector [RR-LEAN-ROUND115-COLLECT.py](RR-LEAN-ROUND115-COLLECT.py)
reads receipts only and never starts a compile.

Every launch checked HOLD, with a second check inside rr50-compile.sh, and
used one scope at a time:

`FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash W/p0/rr/rr50-compile.sh MODULE REV`

where W=/home/dombarker/project-offloads/future-version-20261111. The wrapper
uses `lean -j1 -M7000 -DElab.async=false`, W/p0/rr/objs-x20 FIRST, then exactly
`cat W/p0/rebuild-x20/final/lean_path_verifier_bind.txt`. MemoryHigh6GiB,
MemoryMax8GiB, MemorySwapMax0; no cap was raised. Only committed sources were
compiled; replacement source files were uploaded as .new then renamed.
No object tree was copied and no retired overlay used. Lane footprint89M.

| Receipt W/receipts/ | Exact module | Revision | Exit | Wall s | RSS KiB | Swap |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| rr-r115-gate-1 | AspisRR115OriginGate | 3523d062922 | 1 | 2.15 | 4422824 | 0 |
| rr-r115-gate-2 | AspisRR115OriginGate | dda0ec7f0bb | 0 | 2.15 | 4432000 | 0 |
| rr-r115-inclusion-1 | AspisRR115Inclusion | dda0ec7f0bb | 0 | 2.17 | 4432276 | 0 |
| rr-r115-freshness-1 | AspisRR115FreshnessAudit | 66f4ae35e05 | 1 | 2.31 | 4436180 | 0 |
| rr-r115-freshness-2 | AspisRR115FreshnessAudit | b2fe5c1ab2a | 1 | 2.68 | 4443320 | 0 |
| rr-r115-freshness-3 | AspisRR115FreshnessAudit | 1bab43e6d16 | 1 | 2.91 | 4468104 | 0 |
| rr-r115-freshness-4 | AspisRR115FreshnessAudit | 22c89e17f0d | 1 | 2.90 | 4468644 | 0 |
| rr-r115-freshness-5 | AspisRR115FreshnessAudit | efc41e35211 | 0 | 3.02 | 4477764 | 0 |

The first gate attempt lacked the AspisR1 namespace qualification. The four
failed audit attempts had reserved identifier/elaboration, opaque-choice
case proofs, monadic reduction and overly broad concrete-byte simplification
issues. They were corrected with explicit symbolic producer/decoder steps
and length lemmas, without raising recursion/heartbeat/memory limits. No
memory failure. Failed sorryAx diagnostics remain solely as failure evidence.

Final #print axioms: paidOrFinal_origin, E_prime_subset, originGate_prefix,
accepted_E_double_prime_inclusion and two_eligible_prefixes use exactly
[propext, Classical.choice, Quot.sound]; val_injective uses [propext]. No
external axiom occurs. All three exact final Lean sources have clean X20
exit0 evidence. Smallest module first, dependent inclusion next; audit compiled
independently. Existing Round102/104/110/113/114 dependencies and their prior
receipts were reused by reference. No unchanged regression, full manifest,
package, Rust, Aeneas, SBF, dense arithmetic or emission replay was run.
No emitted-source theorem or new emission hash validation is claimed.

Out of scope: **obligations10-13; joins(2)/(3); the endpoint; Rust conformance.**
Status: target not yet established.

Round115 landing review: review_landing.py HEAD origin/future-version exit0,
wall0.359s, reviewed eeca6fc11b1 against85bc6b4125c, trial merged
tree131b367e0bc1. **3/3 exact-source clean X20 entries**; no unsound constructs,
raised limits, missing hashes, co-author lines or out-of-lane changes. Only
the authorized master append is non-additive. No successful committed-source
entry contains sorryAx. X21 informational; no Pool-dependent credit. Final
fetch/merge exit0, already up to date. Subsequent changes are records only;
focused evidence reused without an unchanged replay. The review validates
landing hygiene, not the missing per-index/count/sum result. Obligation4 DONE;
obligation9 OPEN. Status: target not yet established.
