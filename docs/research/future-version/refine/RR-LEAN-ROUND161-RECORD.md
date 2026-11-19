# Round 161 — ReuseTarget on the END experiment

Consumer: **Round159.RR_end_one_collision**. **ReuseTarget is proved on exactly
its END experiment, conditionally on FreshSaltInventory and the new explicit
structural Prop ParsedLeafInventory.** Its averaged form is proved with those
attachments for every outer tape. The formula is

```text
eps_reuse(N) = C(N,2) / |State| = C(N,2) / 256^32.
```

The two-epsilon corollary replaces both duplicate and reuse target hypotheses
by these structural requirements; only eps_missing and eps_outside remain.
This is a conditional MODEL result. The new parsed-owner attachment is strong:
it covers rejected submissions as well as accepted ones, and it is not
established for unrestricted adversarial campaigns or the client. No claim
that FreshSaltInventory alone suffices for ReuseTarget is made.

## Exact experiment and finding

Read completely: the root AGENTS security sections 1–8 and operating rules;
the lead reviews of rounds 154 and 158–160; RR_end, RR_end_one,
RR_end_one_collision; the five fixed and averaged target Props; round 154
record section 3 including its reuse candidate row; Round56.Reuse and
ReuseAt; Round120.reuseAt_owner_duplicate; Round123.ledger_salt_inputs_distinct,
actual_bad_eq_ideal_bad and ledger_seedGuess_bound; round 160's
FreshSaltInventory and salt_log_law.

The experiment and events are unchanged:

```lean
let T := VisitTrace.experiment D AspisR33.dV_aspisR33
  (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
ReuseTarget T D eps_reuse := Round154.mass T (Round56.Reuse D) ≤ eps_reuse
```

Every mass is the original lazyMean of Round104.materialize T at emptyTable,
including all sampler, simulator, adversary and terminal-verifier reads,
origins and completed invocations. No acceptance conditioning, new oracle,
independent session space or event replacement is used.

ReuseAt has a first defining honest LeafRead at an instance different from
the selected id. Reuse binds a parsed candidate and a completed tree marker
for the selected id. It does **not** assert that the candidate leaf input is
saved or read by that selected instance. Matching the candidate root does
not provide the missing ownership. Round120.reuseAt_owner_duplicate takes
an actual same-instance owning LeafRead as a separate premise. A fresh salt
law supplies no such read by itself.

AspisRR161Obstruction.lean:17, owner_gap, was the first compiled
counterexample: the exact ReuseAt body can hold with one honest save and no
duplicate. This is expressly a local observation diagnostic. The subsequent
full END counterexample is below; the local diagnostic is not substituted
for it. No earlier premise, event or theorem was edited.

## Corrected target and hypothesis audit

AspisRR161Reuse.lean:20 defines ParsedLeafInventory T. Its full definition
and every theorem's complete statement, with file:line, are in
RR-LEAN-ROUND161-STATEMENTS.md. Its client/caller requirement is:
for every oracle, parsed final stored proof, kind below 3, invoked call and
completed instance whose root equals the parsed commitment root, every one
of the 22 parsed leaf inputs occurs among honest saves with that instance id.
The saved tree is allowed to differ; address and instance equality are exact.
It contains no probability, Reuse, ReuseAt, DuplicateHonestLeaf or event-mass
inequality. It is a structural linkage to execution data, not a supplied
conclusion or a bundled target bound.

This is an additional restriction on the admitted client/caller campaign,
not a guarantee inferred from the honest prover alone. In particular,
accepted-path authentication would not discharge it for rejected inputs.
The full END counterexample proves the restriction is not automatic.
An attachment for a real unrestricted campaign remains a blocker, and the
record does not assert that such an attachment exists.

The other attachment is exactly Round160.FreshSaltInventory T N address coord:
address is injective; every saved leaf has a logical coordinate coord i,
salt H(address i), and an actual read at that address. N covers the entire
campaign's saved logical coordinates. No call/session/attempt conversion,
16*S_h cap, durable nonce mapping, seed entropy or salt-law failure term is
silently added. Its initial table is the END empty table.

Proved results:

- AspisRR161Reuse.lean:32, reuse_included_duplicate: ParsedLeafInventory
  supplies the same-instance save; ReuseAt supplies the different-instance
  actual read, converted to a save with Round120.leafRead_save. Their equal
  input and unequal instance ids give DuplicateHonestLeaf.
- :46, reuse_mass_le_duplicate: integrates that inclusion using
  materialize_eval on the exact observation and original lazyMean.
- :61, reuse_target: composes this inequality with Round160.duplicate_target
  to give ReuseTarget T D (Round160.duplicateEps N).
- :69, average_reuse_target: finite nonempty outer-tape monotonicity gives
  AverageReuseTarget with the same formula. Addresses and coordinates may
  depend on the outer tape; each tape must satisfy both attachments.

The salt law is **derived**, through Round160.duplicate_target and its
salt_vector_domination/salt_log_law dependency: presample the original
oracle at the injective derivation addresses and retain the remaining
adaptive execution. It is not an independent salt-vector law assumed for
an unrelated experiment. Round123's logical seed-guessing hop is not used:
its source/nonce/origin/program linkage is not needed for this stronger,
explicit fixed-address census. Those older theorems remain unchanged and
are not claimed instantiated for the client.

All Prop hypotheses of reuse_target are precisely FreshSaltInventory and
ParsedLeafInventory. The average additionally has Fintype/Nonempty Tape
and one copy of each structural requirement per tape. T, D, N, address and
coord are data parameters. The inclusion/monotonicity lemmas take only the
parsed inventory; their H and event arguments are pointwise inputs.
No platform, SDK, emitted-external contract or new trust axiom is introduced.
All these are MODEL theorems, not local emitted-code helpers or source
refinements. The auxiliary codec, replay and witness statements are model
identities; none establishes real sampling or execution.

## Consumer, before and after

AspisRR161End.lean:17, RR_end_one_collision_duplicate_reuse, keeps the
exact END experiment and every structural premise of RR_end_one_collision:
ChronologicalProviderFixed, ConditionalTableLawFixed for Round47.simulator
runs, SourceOpeningBudget, universal HonestRunsClassified, universal first
read budget Q, adversary hash budget Q_H and exact sampler total Q_S.
The selected-owner bound remains derived as in RR_end_one, not reintroduced.
The remaining MissingTarget and OutsideTarget hypotheses are unchanged.

Before: DuplicateTarget T eps_duplicate and ReuseTarget T D eps_reuse are
target hypotheses. After: their bounds are derived from the two explicit
structural attachments and the endpoint states

```text
weakMass(erase T) <= mass(FreshKS)
 + (Q_H+Q_S+1111)*C(264,22)/C(262144,22)
 + eps_missing + 6*Q^2/256^32
 + C(N,2)/256^32 + eps_outside + C(N,2)/256^32.
```

There are two eps parameters. The duplicate and reuse terms remain separate
charges in this direct corollary; no disjointness is asserted. FreshKS is
retained and unestimated. This is premise replacement by stated structural
requirements, not unconditional premise removal from RR_end.

## Teeth on the END experiment

The counterexample uses Round158.campaign (fixtureInput D) D. It retains the
indexed height-18 two-call code, distinct attempt components, sampler and
adversary reads, terminal model verifier and their budgets. fixtureInput
retains the earlier fixed proof/statement and supplies a constructed,
parser-valid stored wire with zero packed leaf values/salts and commitment
roots. It is fixed before sampling the oracle.

AspisRR161Campaign.lean:32/35/79 prove the actual parser result, selected
root and first parsed leaf input. The zero-codec and first-cell lemmas are
symbolic; no height-18 recurrence or whole tree is normalized.
AspisRR161Teeth.lean:30/69 prove the actual owning receipt and first-definer
condition at log offset 1, preceded only by the sampler's empty address.
AspisRR161Positive.lean:19/69 prove full row-program replay from the complete
recorded log and independence of the first 33 query rounds from stored
bytes. :88, fixture_witness, proves the full Round56.Reuse event, including
its candidate, decoded query vector, selected completed instance and other
instance's first defining read. It does not infer acceptance.

AspisRR161Counterexample.lean:55, END_counterexample, jointly proves EVERY
original END structural premise, including the selected-owner bound 1, and

```text
mass(DuplicateHonestLeaf) = 0;
0 < mass(Reuse);
not ReuseTarget T D 0;
not ParsedLeafInventory T.
```

:26, fixture_mass_bounds, records the numerical interval

```text
(1/256^32)^1049838 <= mass(Reuse) <= 1/|State|.
```

The lower bound uses an actual execution atom at the existing explicit oracle;
the upper bound presamples the campaign's own probe cell. :78 proves the
proposed shortcut mass(Reuse) <= mass(DuplicateHonestLeaf) false on that same
END campaign. These refute a zero reuse charge and the missing owner linkage
under END alone. They do not establish failure of every positive bound, or
claim a fresh-salt attachment for the deterministic indexed fixture. The
requested positive-mass/failed-attachment test is met by ParsedLeafInventory.

Round158's **unchanged accepting satisfier** meets the new NUMERICAL target:
AspisRR161Nonvacuity.lean:60/67 prove the fixed and averaged ReuseTarget with
C(leafCensus,2)/|State|. :17/33 first prove Reuse requires its existing
H(probe)=0 gate, because off that gate stored=[] cannot parse, and derive
mass(Reuse) <= 1/|State| on the exact oracle by one-cell pre-sampling.
This is at most the stated birthday expression for leafCensus=2*2^18.
AspisRR161Counterexample.lean:86 composes the numerical duplicate and reuse
targets into its END conclusion. No Prop hypotheses are added to these
fixture conclusions. The earlier positive acceptance and selected cut are
reused unchanged.

As in round 160's record, this numerical satisfier is **not** claimed to
satisfy FreshSaltInventory: its indexed salts are deterministic. Nor is
ParsedLeafInventory proved for it. It demonstrates the new target's bound
on the earlier accepting experiment, not a real-shaped joint satisfier of
the two newly added structural attachments. Both attachments for an
unrestricted campaign remain open.

## Validation

The work began at c4467db2dfb, with origin/future-version already an ancestor.
A final fetch leaves origin/future-version at fc60fd71a88; it is an ancestor
of this landing. No environment/source merge changed these Lean files.
Every source was committed before its focused build-host compile. Nine
final modules have exact-source clean X20 receipts. Each compile checked
HOLD before launch, used the lane's existing pinned overlay, and ran one
capped scope at a time through fv_slot.sh with MemoryHigh=6 GiB,
MemoryMax=8 GiB, MemorySwapMax=0 and lean -j1 -M7000 -DElab.async=false.
No local/package-wide build or unchanged full regression was run.

RR-LEAN-ROUND161-RECEIPTS.json retains all 22 attempts, including exact target,
command, source revision/hash, wall time, peak RSS, swap, limits, admission
snapshot, compiler output and axiom audit. Paths are relative to the lane;
RR-LEAN-ROUND161-LEAN-PATH.txt records their exact order. Its sha256 is
d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0.
The lane footprint was 161 MiB, below 3 GB.

The first failed campaign codec attempt tried broad concrete simplification;
it was replaced by encoded_repeat, zero field/slot encodings and generic
stored_leaf readback. rr-r161-positive-3 hit Lean's own excessive-memory
check at 7,168,672 KiB RSS, exit 1, 12.06 s, swap 0. It was not a cgroup OOM
(memory.events has oom=oom_kill=0). The failing fixture_query instantiation
was replaced by generic input_query and query_stored_eq; final
rr-r161-positive-5 uses 4,444,212 KiB, 1.82 s. The cap was not raised and the
unchanged failed proof was not rerun. Other failed attempts fix local
elaboration, projections, arithmetic and list indexing. Their invalid axiom
prints are retained as failed diagnostics, not final evidence.

The one final audit, rr-r161-audit-1, checks all 34 new theorem statements
and prints every axiom set against the final compiled closure. Only
propext, Classical.choice and Quot.sound occur (some subsets); no emitted
external is used. Exact final targets and receipts are listed below. No
adversarial/runtime/reproducible-build suite was rerun: their sources and
artifacts were unchanged. No emission or Rust was edited or used for a new
source-refinement claim.

| Target | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| AspisRR161Obstruction.lean | rr-r161-obstruction-2 | 0 | 0:01.41 | 4442316 | 0 |
| AspisRR161Reuse.lean | rr-r161-reuse-1 | 0 | 0:01.41 | 4369744 | 0 |
| AspisRR161End.lean | rr-r161-end-1 | 0 | 0:01.52 | 4362272 | 0 |
| AspisRR161Nonvacuity.lean | rr-r161-nonvacuity-3 | 0 | 0:01.57 | 4446256 | 0 |
| AspisRR161Campaign.lean | rr-r161-campaign-3 | 0 | 0:01.68 | 4448952 | 0 |
| AspisRR161Teeth.lean | rr-r161-teeth-4 | 0 | 0:01.54 | 4450416 | 0 |
| AspisRR161Positive.lean | rr-r161-positive-5 | 0 | 0:01.82 | 4444212 | 0 |
| AspisRR161Counterexample.lean | rr-r161-counterexample-2 | 0 | 0:01.63 | 4448540 | 0 |
| AspisRR161Audit.lean | rr-r161-audit-1 | 0 | 0:01.57 | 4433404 | 0 |

Out of scope: MissingTarget, OutsideTarget; transports C and D for obligation
12; the real program; any bit figure. The formula is stated without conversion
to bits. FreshKS, the real source/wallet/salt/nonce/census attachments and the
simulator-to-real step remain open. The next concrete deliverable is a
source-faithful owner-inventory connection for the unchanged Reuse event,
including its rejected-submission cases, or a compiled obstruction to that
attachment; FreshSaltInventory must also be instantiated on the client.

Status: target not yet established.

Landing review: `python3 review_landing.py HEAD origin/future-version`
was run at e223ec49de5 and **exited 0**. RR-LEAN-ROUND161-LANDING.json
retains the output: nine of nine clean exact-source X20 compiles, no
forbidden source constructs, no raised limits, no identifiers and no
trial-merge conflicts. X21 is not claimed; these are model-only X20 results.
