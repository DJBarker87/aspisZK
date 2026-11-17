# Round 66: owning alignment does not yet supply public association

Status: obligation 5 remains open; target not yet established.

This is a source-statement audit, not a new Lean theorem, an accepted-execution
counterexample, or a substitute deliverable. The requested completion was not
obtained. The Round65 local counterexample is retained and is not promoted to
a counterexample to the full accepted-experiment implication.

The lead review in RR-LEAN-ROUND21.md:6989 directs binding each visible label to
the aligned owning event. Reading the complete statements exposes the step
that still needs proof:

1. AspisRR55AcceptedAlignment.lean:36, OpeningAlignment, supplies a leaf l,
   its actual commit event, instance/root/position/address equalities, its
   received label, and an owned origin. It does not assert Visible l.
   accepted_build_alignment (:89) derives this for every accepted opening.
2. AspisRR57OpeningLedger.lean:53, operational_event_first, and :102,
   alignment_first, transport the actual commit receipt to an occurrence
   coordinate and give the address's first-definer ledger report. A ledger
   read is not a public opening. Neither conclusion contains Visible or
   membership in the public information inventory.
3. AspisRR65AllOpeningCoverage.lean:58, accepted_all_labels, supplies an
   owning LeafRead and same-instance LABEL membership for all 22 positions.
   Expanding labels and information yields a visible leaf m with
   m.instanceId = l.instanceId and m.label = l.label. It does not yield
   m.root = l.root, m.position = l.position, or m.address = l.address.
4. AspisRR58TypedAssociation.lean:54, information_association, explicitly
   retains Unassociated as an alternative. Even its associated arm says that
   the visible leaf has some historical save, not that it is the particular
   accepted opening's owner. commit_information (:39) is an equivalence of
   TWO memberships for the SAME leaf; it does not prove either membership.
5. AspisRR56SemanticEvents.lean:58, Available, requires a visible witness
   with ALL of those equalities. Covered (:66) quantifies this requirement
   over every Fin 22, and OwnedAt (:73) fixes the actual requirements.

Thus aligning l is not yet an identification of m with l. Noncollision could
identify two recorded hash addresses after deriving equality of their received
outputs and proving both reads are recorded; Leaf.address still omits root
and position (LeafInstance.lean:25). The owning event's metadata cannot be
substituted for the visible witness's metadata solely because their labels,
or even their addresses, agree. The Round65 theorem at :21 formally refutes
that unrestricted local inference even when instance/root/address agree.

The exact remaining proof step, in the full accepted context and with the
same selected candidate/instance, is to derive for every aligned opening l:

```lean
Round56.Available z.2.2.2 z.2.2.2.length id (committedRoot p kind)
  (index q kind pos.val) (leaf p kind pos.val)
  (Round56.oracle z (leaf p kind pos.val))
```

This is a proof goal, not an assumed contract. No field, hypothesis, event
revision, inventory enlargement, or model change was introduced to supply it.
No impossibility of this goal under the complete operational premises is
claimed. A proof using further consequences of those premises, or a genuine
accepted-context counterexample, is still needed. Neither has been obtained
in this round. No scope or security-contract change is proposed or adopted.

No Lean source changed, so no compile was launched and no new axioms output
exists. The unchanged Round65 X20 receipt rr-r65-coverage-1 (exit 0, wall
1.81 s, peak RSS 4,430,424 KiB, swaps 0, three standard axioms) validates ONLY
its existing statements. It provides no coverage-completion credit. The audit
JSON binds inspected source hashes and the merged revisions. Landing review
is recorded separately and is not proof of obligation 5.

Out of scope: obligations 6-13, joins (2) and (3), the endpoint, and Rust
conformance. Obligation 4 remains DONE at the accepted conditional operational
model level (Round64); no revision to that accepted result is made.
