Consumer: **Round162.RR_end_one_collision_duplicate_reuse**.
Established for eps_missing: the exact END target with the formula
`64*(C_H + k*C_V)*B/2^256` is stated and compiled. Its terminal arm is
bounded under explicit hidden-label and stopped-history attachments. On the
unchanged round163 satisfier, the full raw MissingTarget, BOTH arms, is proved
below that formula. Obligation12 for a general campaign remains OPEN.

This is a partial statement-first round. All results are MODEL mathematics.
No earlier premise, event, theorem or source is changed. The original fixed
and averaged MissingTarget definitions remain the consumers of the formula.
Full theorem statements, complete binders and file:line references are in
RR-LEAN-ROUND164-STATEMENTS.md; all source references below are relative to
lean/refine/.

## Target and structural requirements

AspisRR164Target.lean defines missingEps, MissingWindowTarget and
AverageMissingWindowTarget on precisely the END observation/lazyMean.
`target_statement` unfolds the fixed target to its complete inequality.
B counts the campaign's eligible hidden leaf ANSWERS, rather than salt
coordinates or sessions. C_V is the existing proved2276439. No collision,
duplicate, outside or reuse term is added to missingEps.

The candidate fixed-address route needs:

- FreshLabelInventory: an injective FinB address map and coverage of every
  unshown value in the existing Round133.honestFor by H(address i).
  This preserves that definition's exact quantifiers. No attachment of this
  candidate proposition to the real client or round163 is claimed.
- TerminalTransport: the existing syntactic Round132.StoppedCoverage between
  terminalProgram, evaluated with the installed label vector, and ONE
  label-independent reference program q with full reference table u.
  Publication, earlier reads and retained cached answers must all satisfy
  that certificate. It contains no event probability inequality.
- The reference program's paid compression and verifier compression bounds,
  exactly the two premises of Round133.stopped_compression_kernel.
- For the unmodified Round153.stored_arm route, the separate StoredRouting
  proposition: submitted stored bytes are an actually issued suffix input.
  An application must also identify that projection with actual issued reads.

FreshSaltInventory does not supply FreshLabelInventory: it identifies
l.salt with oracle answers at derivation addresses, whereas the event concerns
l.label, the answer at a salted leaf address. Those leaf addresses can depend
on prior salt answers. Salt count N cannot silently become a fixed hidden
leaf-answer inventory with the same address map.

## Transport and the terminal arm

AspisRR164Terminal.lean:16, event_log_law, generalizes the round160
pre-sampling identity to EVERY observation event E, including both missing
arms. It is an equality on the original lazy byte-string oracle, retaining
the complete campaign and its publication. Its only Prop hypothesis is
injectivity of the fixed address map, exactly the fresh-reservation condition
of Round102.presample_distinct. This establishes the available equality-of-laws
part of transport C, for arbitrary campaign T and fixed finite reservations.
It does not identify adaptive leaf addresses with those reservations.

terminal_producer at31 applies Round153.terminal_arm to the actual terminal
log and full observation log. Its sole Prop premise is the original terminal
semantic arm. The inventory inclusion into the full log is PROVED from
LeafRead's logged answer. Its publication list is exactly Round132.shownFor;
Round153.consumer_visibility retains the original same-instance KnownLabel.
This is a deterministic END-observation projection, not a finite-table law.

table_score_mono at46 proves supported-evaluation monotonicity with the
current table; its hypothesis is the pointwise score inequality it transports.
bind_done_law at69 proves output projection for any program and current table,
with no Prop premise. These are generic integration helpers.

terminal_bound at83 combines event_log_law, the round133 terminal inclusion,
the hidden-label inventory, and Round133.stopped_compression_kernel:

```text
mass T (TerminalArm D) <= 64*(C_H + k*C_V)*B/2^256.
```

Its four structural/work premises are listed above and transcribed in full
in the statement inventory. They are explicit sufficient attachments, not
discharged facts of an arbitrary honest campaign. There is one joint B and one
joint reference program for the campaign; no per-session independence or
unproved union over sessions enters the proof. Thus the campaign-level form
of D is expressed directly, conditional on constructing that joint certificate.
No finite address type, finite full oracle table, entropy assertion or
attacker-submission condition is assumed.

## Independence obstruction and stored-arm stopping point

AspisRR164Obstruction.lean:17, publication_obstruction, compiles the missing
logical step in the proposed reading: a uniformly sampled label can be copied
into publication, then into a query input. The label-window test has mass1,
and the query has exactly one window, while1 is greater than64/2^256.
This is a counterexample to deriving label-blind inputs from uniform marginal
sampling alone. It is a publication diagnostic, not a full END MissingTarget
counterexample and not a claim about the actual distribution of a height18
root. There are no Prop hypotheses.

The smallest law supplied here is event_log_law with ALL label-dependent
publication retained. The additional sufficient transport is the explicit
stopped-history certificate; equality of laws alone supplies no such certificate.
The round153 PathCertificate/address-first-touch requirement is not discharged
or removed by round160's salt_log_law.

stored_routing_not_universal at33 proves that unrestricted submissions with
no issued suffix reads do not satisfy unconditional StoredRouting. It has
only Outcome data as a parameter. This diagnostic asserts neither acceptance
nor a missing-label witness. It does NOT refute an event-conditioned or
accepted-only stored-window route.

Exact stopping point: construction of TerminalTransport for the actual
publication and adaptive honest leaf-answer inventory, followed by proving or
refuting stored routing CONDITIONED ON the charged event. No accepted-only
replacement, new residual decomposition or general MissingTarget closure is
claimed. The earlier consumer and residual decomposition remain unchanged.

## Teeth on round163

AspisRR164Teeth.lean:18, parsed_gate, proves that parsing a stored proof on
Round163.T D forces its existing H(probe)=0 gate. Its only Prop premise is the
actual parse equation. missing_collision at32 applies this to BOTH raw
MissingLabelSHA2 arms: each already contains a Candidate with that parse.
This includes rejected submissions; acceptance is not an added premise.
Its only Prop premise is membership in the unchanged missing event.

satisfier_missing at45 has no Prop hypotheses and proves, on the SAME
Round163.T D:

```text
0 <= mass(MissingLabelSHA2)
  <= 6*1574126^2/256^32
  < missingEps 524288 0 1,
MissingWindowTarget (Round163.T D) D 524288 0 1.
```

The exact numerator comparison is14867235983256 <76384617627648.
C_H=0 here is a numerical comparison with the verifier contribution alone,
not a zero-work assertion about the campaign. The fixture estimate uses its
special probe gate; it is not evidence that the general hidden-label
attachments hold. No positive missing mass or exact mass is claimed. No
collision charge is added to missingEps, and no second collision charge is
introduced into the END consumer. FreshKS remains unestimated.

## Evidence and scope

RR-LEAN-ROUND164-RECEIPTS.json has seven distinct attempts: five clean
exact-source X20 module compiles, including the final audit, and two
changed-source terminal elaboration attempts with exit1. The failed versions
were replaced by explicit bind/score applications and an explicit
completed-oracle expression. No unchanged compile was repeated.
Each receipt gives module/hash, revision, attempt, exit, wall, peak RSS, swap,
cgroup cap, printed axiom output, path-list hash and ordered relative LEAN_PATH.
RR-LEAN-ROUND164-LEAN-PATH.txt has sha256
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.

The final audit rr-r164-audit-1 at dbb1bd34e68 exits0 in1.38s,
peak RSS4449548KiB, swap0. It imports the final new closure and prints all11
new theorem axiom sets: only propext, Classical.choice and Quot.sound.
Every compile used one scope with MemoryHigh6GiB, MemoryMax8GiB and
MemorySwapMax0 after checking HOLD. Largest measured RSS4467084KiB;
all swaps0. The pinned X20 overlay and read-only dependencies were reused by
reference. No package-wide, Aeneas, Rust, SBF or unrelated runtime replay ran.

Reused receipts: rounds133/153 for the unchanged window kernel and consumer
arms; RR-LEAN-ROUND160-RECEIPTS.json for fixed-address pre-sampling;
RR-LEAN-ROUND163-RECEIPTS.json for the unchanged campaign, parse gate fields
and collision bound; RR-LEAN-ROUND162-RECEIPTS.json for the current END consumer.
The initial merge of origin/future-version was already up to date at
e75f5f90492. Before pushing, origin/future-version094740423ea was merged;
that integration introduces no source or environment change in this proof
closure, so the existing exact-source compile evidence is retained. Source
was committed before every compile. Mac free space was checked before every
commit and merge and remained above5GiB.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
The next deliverable is an actual publication/cache certificate and hidden
leaf-answer inventory transport, then event-conditioned stored-window routing
or an accepted-only consumer with its residual decomposition rechecked.

landing check exits 0

Status: target not yet established.
