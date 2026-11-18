# RR-LEAN round 96 — selected-instance prior coverage; obligation 8 OPEN

The requested ONE deliverable is **not complete**. In particular, the results
below must NOT be reported as closing obligation 8. Obligation 4 remains DONE
(Round90, lead accepted). Client pin: aee17fea8c4c1a015fe04de70cef1a283be2519e.

Read the complete /Users/dominic/ZK/AGENTS.md, Round55's thirteen obligations,
Round95's lead review in RR-LEAN-ROUND21.md, and RR-LEAN-ROUND78-STOP.md.
Initial `git fetch origin` and `git merge origin/future-version` both exited 0;
the merge was already up to date at c80debe4173 (the round95 lead review).
Before landing, the newly advanced origin/future-version fd5246fa402 was also
merged, exit 0, in 530e78297f6. That merge introduced no tracked file changes
relative to the existing lane tree. No historical Lean, Rust, emission, model,
HW-SPEC or event definition was changed. Only new files and the explicitly
authorized master-record append are landed.

## Four required outputs, audited separately

1. **Not complete.** `inputRoot` is a total input-byte parser; `selector` takes
   only those bytes and completed-call DATA (Public, History, JointCall), not
   the current answer, beforeLog, accepted q, or Invocation.after.
   `selector_pre_answer` proves that dependency restriction. `matched_selection`
   derives selector success and a literal completed instance on the matched
   branch, from the accepted Candidate, input/root agreement and a prior drawn
   publication. It does NOT derive that input/root agreement or the relevant
   paid first-definition cut from every accepted round77 producing chain.
   `inputRoot_target` proves only inclusion in the existing parsed-target
   family; it does not establish parser adequacy for the accepted chain.
   `selected_call_unique` proves occurrence uniqueness for the selected
   INSTANCE, not uniqueness of arbitrary calls with equal roots. No root
   determinism clause is added. Round95.unmatched_root remains available on
   its exact GAME-cut/non-honest/root-bearing domain; this round does not
   compose the complete matched/unmatched selection for every accepted chain.
2. **Proved for a carrying instance whose completed call is in the prefix.**
   `inventory_eq` proves actual openedPositions equality between that prefix
   and its terminal extension, under InstancePerCall and structured saves.
   The later contribution's Visible leaf is related to a genuine structured
   save by Round69.visible_save; InstancePerCall forces its call INDEX to
   equal the prefix owner's index. No terminal-to-prior implication is assumed.
3. **Proved for the exact successful selection at an actual experiment cut.**
   `candidate_positions` generalizes Round91.accepted_positions to ANY accepted
   Candidate and ANY completed Instance in that candidate's call. It retains
   the same accepted parser/decoder and all22 clauses. `selected_prior` then
   proves all22 prior Available' clauses for the selector's exact instance,
   together with the inventory equality. It does not assume prior Available'.
4. **Proved as a selected-slot consumer, not as full obligation-8 attachment.**
   `indexed_selected_coverage` concludes
   `rawChoice q ∈ RootCoverage.choices 22` and
   `rawChoice q ⊆ Round73.opened f (s.2.1, kind)` at an actual paid index,
   and `(Round75.family H T).card ≤ Q_H + Q_S + 1`.
   `rawChoice` is literally Round70.choice = Finset.univ.image q.
   The theorem still has the successful selectOwner antecedent. It does NOT
   attach every reused accepted candidate to such a slot. The extra final
   submission slot is counted by the reused Round75 family but no new
   final-submission selection/coverage attachment is proved here.

Thus (2) is the new substantive premise removal; (3)/(4) are exact consumers
of the selected instance; the missing global attachment in (1) prevents DONE.
This is a missing proof, not a counterexample, false-obligation ruling, event
revision, or assertion of client failure. A publication, selector-success, or
prior-coverage hypothesis is NOT installed in the honest premise or used to
claim closure.

A cut-transport detail matters to the next proof. Round95.unmatched_root uses
cuts of the pre-verifier game G. The new coverage consumer uses cuts of the
whole experiment T, so Round72.cut_prefix supplies a literal terminal call
prefix. Invocation.after contains the continuation log, and appending the
verifier can change that field. Equality of these call records across G/T
must not be silently assumed. The selector deliberately uses invocationData,
which discards after; the next attachment needs the corresponding proved
cut/data transport (and exact inventory congruence), or a wholly game-cut
coverage proof. This is an interface requirement, not an accepted-context
counterexample.

## Statements and every hypothesis

RR-LEAN-ROUND96-STATEMENTS.md records all14 full theorem statements, file:line,
claims and limits. The source definitions of OwnerAt/selectOwner are included
by reference and must be audited: they are intermediate selection predicates,
not new honest-code assumptions.

* instance_carries: a supplied literal Instance marker; this is a local
  extraction lemma, not a proof of existence of an instance.
* visible_carries: RunSavesStructured and Visible; both retain their exact
  old definitions, and the former is an existing honest-code clause.
* inventory_eq/prior_available: InstancePerCall (round94/95 wallet requirement),
  structured saves on the terminal list, a prefix indexed call and Carries.
  prior_available also takes the terminal all22 clauses that it transports.
  These are local prefix lemmas; no chronological selection is assumed proved.
* selectOwner_spec/selectOwner_exists: success/existence antecedents describe
  the helper being analyzed. inputRoot_target takes successful raw parsing.
  selector_pre_answer takes equal inputs and equal prior DATA projections.
* ownerAt_calls: OwnerAt; selected_call_unique additionally takes
  InstancePerCall and a terminal indexed carrying occurrence. These extract
  the selected instance and rule out a second occurrence of that instance.
* candidate_positions: the unchanged Round89.HonestRunsClassified,
  ChronologicalProviderFixed, ConditionalTableLawFixed, total-first-read
  bound Q, ReusedAccept, exclusions of MissingLabelSHA2, Collision and
  DuplicateHonestLeaf, actual Candidate and completed Instance. These are
  the named retained accepted-context premises or the literal instance being
  analyzed. No new source premise is introduced. The original Round91 result
  existentially chose Candidate/Instance; the new result universally handles
  their supplied values and concludes Covered' for that EXACT instance.
* selected_prior: Round95.HonestRunsClassified (= Round89 clauses AND
  InstancePerCall on the SAME terminal calls), provider/law/budget/acceptance
  and three exclusions as above; supplied actual Candidate, actual experiment
  cut and successful selectOwner. Success is an explicit limitation of this
  consumer, not a discharged attachment premise.
* matched_selection: retained Round89 honest/provider/law/budget/acceptance,
  no Collision, actual Candidate/cut, inputRoot agreement and prior drawn
  publication. The last two are explicit MATCHED-BRANCH antecedents. This
  result removes selector success and completion as assumptions on that
  branch, but does not discharge the global branch selection.
* indexed_selected_coverage: selected_prior's retained premises, a paid
  indexed cut, success, hashCalls ≤ Q_H and samplerReads = Q_S. The latter
  two are round75's named accounting interface. Q_S is neither zero nor
  attacker work by fiat. No SourceOpeningBudget or Q22 distribution is needed
  for this subset/count theorem; cap/law consumers remain separate.

None of these statements is source-to-model refinement or an implementation
join. Shared durable ledger, injective reserved-generation attachment,
provider/joint-law conformance and other source obligations remain open at the
unchanged client pin. The production-height satisfier and unmatched event
route from Round95 are reused, not reproved or strengthened here.

## Validation and receipts

RR-LEAN-ROUND96-RECEIPTS.json contains all9 attempts with complete wrapper
receipts, commands, committed source revision/hash, expanded X20 LEAN_PATH,
exit, wall time, peak RSS, swaps and axiom output. The collector is read-only.
Five final source hashes have clean exit-0 compiles; their14 final audits use
only propext, Classical.choice and Quot.sound (or subsets). No external
emission axiom appears. The three failed attempts are syntax/namespace/
elaboration failures, retained with their diagnostics, not successful proof
evidence. The superseded first candidate-positions compile was clean but is
not the final-source receipt.

| Final target | Receipt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---|---:|---:|
| AspisRR96PriorInventory | rr-r96-inventory-2 | 0 | 0:01.82 | 4441264 | 0 |
| AspisRR96CandidatePositions | rr-r96-positions-2 | 0 | 0:02.25 | 4450080 | 0 |
| AspisRR96Selector | rr-r96-selector-1 | 0 | 0:02.40 | 4430684 | 0 |
| AspisRR96PriorCoverage | rr-r96-prior-3 | 0 | 0:02.47 | 4427384 | 0 |
| AspisRR96MatchedSelector | rr-r96-matched-1 | 0 | 0:02.29 | 4429476 | 0 |

All compiles used the X20 environment of record through FV_CAP_G=8 fv_slot.sh,
lean -j1 -M7000 -DElab.async=false, one scope at a time, 8GiB maximum/6GiB high,
MemorySwapMax=0. HOLD was checked immediately before EVERY launch and again
by the wrapper. The fresh objs-x20 overlay and unchanged dependencies were
reused by reference. No memory kill or raised limit. No unchanged full replay,
package/manifest/Aeneas/SBF/Rust gate, wallet/key action or emission access.
New sources were committed before compilation. review_landing.py is recorded
separately in RR-LEAN-ROUND96-LANDING.json; it is hygiene, not semantic closure.

Remaining deliverable: the actual producing-chain-to-paid-selector attachment,
including the exact matched/unmatched domains and final slot, then removal of
successful-selection antecedents from the accepted-candidate coverage result.
Out of scope: obligations 9–13; joins (2)/(3); the endpoint.
Status: target not yet established.
