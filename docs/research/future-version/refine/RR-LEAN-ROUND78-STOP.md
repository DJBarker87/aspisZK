# Round 78 — unmatched-root event route STOP

Obligation 8 is NOT closed. This is the brief's explicit STOP when no existing
Outside or Coll witness is available for an unmatched root. No event, model,
source premise, bound or release target is changed. Obligation 4 remains DONE
(Round64, lead accepted). Client pin: aee17fea8c4c1a015fe04de70cef1a283be2519e.

Read the complete /Users/dominic/ZK/AGENTS.md, Round55's thirteen obligations,
and the Round73–77 lead reviews in RR-LEAN-ROUND21.md. First fetched origin
(exit 0), then merged origin/future-version (exit 0), fast-forward from
05fd8f48803 to 2532fae4f930d349d0a11b55a24a571a30c45e38. Exact audited source
hashes are in RR-LEAN-ROUND78-INPUTS.json. No emitted code is used or changed.

## The missing route, audited by statement

Round75.paid includes both adversary and sampler query cuts. The count is
Q_H + Q_S + 1, with Q_S honest sampler work, not attacker work. Adding sampler
queries to a finite family supplies payment and chronology; it does not
establish a root-publication invariant for those queries.

VisitTrace.game (AspisRR26OperationalVisits.lean:42–62) executes the arbitrary
sample Program with sampler origin BEFORE invoke. invoke records a completed
visit only after code returns (:29–32). Round72.cuts appends to beforeCalls
only at a visit. Thus there is no general scheduling rule that an oracle
query follows an honest publication. At an initial sampler query beforeCalls
is empty. The sample parameter remains arbitrary in Round77's final theorem.

Even granting successful backward transport to a root in an accepted
producing chain, its existence is not evidence of prior publication. The
required unmatched branch must produce one of these SAME-event witnesses:

* Round56.Outside D z (:142): a Candidate, completed Instance, accepted opening
  position pos < 22, and OutsideAt at leaf p kind pos. OutsideAt (:105) requires
  a LeafRead of that historical owner, a STRICTLY EARLIER FIRST read of the
  SAME SALTED-LEAF ADDRESS, and adversary origin at that first read. A sampler
  transcript query is neither an adversary-origin witness nor a leaf-address
  witness. An adversary transcript query alone also supplies no leaf witness.
* Round56.Collision iv Q z (:147): the existing unrestricted-byte
  BinCombinedMerkleCollision.Coll on view z. Round77.transcript_collision_covered
  requires two recorded DISTINCT inputs with EQUAL answers (as well as the
  existing consistency/budget interface). A root absent from published history
  supplies neither such pair nor an output equality. Repeating the identical
  transcript input later is not a pair of distinct inputs.

No witness of either event was derived from the unmatched branch. In
particular, the word Outside cannot be used as a generic event for an
unpublished commitment: its committed definition is the salted-leaf event
above. Round74 changed accounting for sampler reads, not that definition.
Round77.queried_or_collision (:23) applies to a matching read in an actual
completed honest/simulator invocation's call.log. It does not quantify over
sampler-origin reads, and cannot be applied merely because a sampler computed
a chain. Its honest/simulator exclusion is retained without weakening.

This is a missing event-route/proof interface, NOT a compiled counterexample
to the complete accepted context, NOT a claim of client failure, and NOT a
proof that the requested conditional theorem is false. No unrestricted local
diagnostic is promoted to an accepted-context result. Work stops here under
the explicit unmatched-root STOP rule; there is no new closure theorem.

## Prior-cut coverage and the exact intended consumer

Round69.accepted_positions (:31) proves Covered' at the TERMINAL inventory.
Its visible witness comes from KnownLabel on z.2.2.2; its index is bounded by
the final list length. It supplies no inequality placing that witness before
the first-definition query. MissingLabelSHA2 also tests terminal information;
its exclusion cannot silently be read as exclusion of recovery before every
earlier query. Round72.later_inventory is already a compiled LOCAL diagnostic
showing terminal Available' need not imply prior Available'. It is reused as
that diagnostic only, not as an accepted-context counterexample.

For a successfully input-selected pair (id, kind) at a paid cut f, the required
obligation-8 OUTPUT to obligation 9 is all 22 clauses

    ∀ pos : Fin 22,
      Round69.Available' f.beforeCalls f.beforeCalls.length id
        (AspisR1.OraclePortSelectedDraft.index q kind pos.val)

and, using the accepted distinct raw-choice transport from Round70, the
kernel-facing form

    rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
      rawChoice q ⊆ Round73.opened f (id, kind)

where rawChoice q denotes Finset.univ.image q and Round73.opened is exactly
Round70.pullback kind (Round69.openedPositions f.beforeCalls
f.beforeCalls.length id). Round69.available_exact and Round70 transport are
the existing interfaces; Round73.opened_cap supplies the prior cap under the
existing SourceOpeningBudget. The selection must be a function of the paid
input and pre-answer history, identify a root published BEFORE f, and agree
with the accepted witness. The indexed family bound remains Q_H + Q_S + 1.
These are REQUIRED OUTPUTS, not new definitions, assumptions, or proved
statements. The requested final obligation-8 theorem is unavailable because
the unmatched route above and this accepted prior-cut transport are unproved.
No terminal inventory is substituted in the kernel-facing statement.

## Validation, assumptions and next deliverable

No new Lean declaration or hypothesis was introduced. No compile, axioms
audit, full regression, manifest, Rust gate, emission rebuild, wallet or key
operation ran. Hence new compile target/exit/wall/RSS/swap/axioms are N/A.
Reused evidence: Round77's accepted X20 result and its unchanged
RR-LEAN-ROUND77-LANDING.json (11/11 exact-source clean compiles); the prior
Round69/70/72/73/75 statements were inspected, not recompiled. This record-only
STOP claims no new X20 theorem. Landing hygiene is recorded separately in
RR-LEAN-ROUND78-LANDING.json. An initial invocation of review_landing.py with
--help exited 1 because that script has no help option; it was not a landing
review or compile and is not credited as validation.

Retained assumptions remain H4, provider/joint-law/source-opening-budget and
the named query budgets at their existing consumers; none was discharged,
added, or repackaged. H4 client conformance remains open. No number for k or
Q_S=0 is asserted. Next deliverable: resolve the existing-event route for an
accepted root unmatched at its paid first-definition cut, then prove the
all-22 prior-cut clauses for the input-selected instance. A publication or
prior-coverage hypothesis would assume the requested conclusion and is not
added here. An event revision, if needed, requires a lead ruling with its
before/after and mass consequences; this record does not authorize one.

Out of scope: obligations 9–13; joins (2) and (3); the endpoint.
Status: target not yet established.
