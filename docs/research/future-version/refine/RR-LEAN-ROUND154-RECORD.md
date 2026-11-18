# Round 154 — transport A on the consumer experiment

Consumer endpoint: **KSDomain.rr_failure_root_mass**. The composition, its
Round119 substitution, and the fixed-tape and averaged END theorems compiled.
A joint satisfier of the entire Round119/END premise conjunction was built,
including one actual honest call and the terminal verifier. The numerical
charge-necessity example is a parsed-domain local observation test; it is not
a classified campaign counterexample satisfying the END premises. Item (4)
is partial if it requires that stronger counterexample. Items (1)–(3) compile.

All results are MODEL theorems. Status: target not yet established.

## 1. Consumer, experiment, composition

Read in full: the lead reviews of rounds152 and153; round152 record section1;
Round116.accepted_E_inclusion, Round117.acceptedResidual,
Round119.accepted_residual_bound; both root-split endpoints; the five charged
event definitions. Root operating and security rules were read completely.
Fetched and merged origin/future-version first, fast-forward to
94fbeb09bd9cfe04905dc00b69c453c8fee266a3; no merge commit was created.

All Lean references below are relative to lean/refine. Full statements of
EVERY new theorem, with context and source lines, are in
RR-LEAN-ROUND154-STATEMENTS.md. Definitions below are transparent Lean defs,
not contracts containing the desired conclusion.

Write T for EXACTLY:

```lean
VisitTrace.experiment D AspisR33.dV_aspisR33
  (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
```

For a predicate E on Round56.Observation, AspisRR154Mass.lean:16 defines

```lean
mass T E = lazyMean (Round104.materialize T) emptyTable
  (fun r => if E r.2 then (1 : ℚ) else 0)
```

This is Round119's lazyMean, same Bytes-to-State oracle, same nc/pc, same
initial table and same full campaign including terminal verifier. The
materialized result includes the SAME issued log, origin tags and all
invocations. No finite full-table oracle or additional oracle draw appears.
`reused T coins z` is EXACTLY
`RootSplit.ReusedAccept (Round47.own T) (z.1,z.2.1) coins`.

AspisRR154Mass.lean:44, reused_mass_composition, proves for every T, without
any event-exclusion or budget hypothesis:

```lean
mass T (reused T coins) ≤
  mass T (Round117.acceptedResidual D iv Q T coins) +
  mass T (Round64.MissingLabelSHA2 D) + mass T (Round56.Collision iv Q) +
  mass T Round67.DuplicateHonestLeaf + mass T (Round80.Outside2 D) +
  mass T (Round56.Reuse D)
```

It integrates the Boolean inclusion directly. It does not turn a mass bound
into a pointwise exclusion. Both arms of MissingLabelSHA2 survive unchanged.
The other events retain their candidate/instance, coordinate, chronology and
origin restrictions; no producer event is substituted for any consumer event.

AspisRR154Bound.lean:15, reused_accept_bound, carries EVERY premise of
Round119.accepted_residual_bound unchanged, and then the five explicit target
hypotheses. With R defined only as notation here by

```lean
((Q_H + Q_S + 1111 : Nat) : ℚ) *
  ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22)
```

its conclusion is

```lean
mass T (reused T coins) ≤
  R + eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse
```

The premise/conclusion statement is transcribed in full in the statement
inventory. No new structural premise, trust fact, positivity requirement on
an epsilon, or replacement law was added to Round119.

## 2. END theorem and every remaining premise

The statement of record chosen here is the corrected **KSDomain** endpoint,
AspisRRKSDomainRootEvent.lean:47: it bounds `weakMass P`, the WinRR experiment
with the actual extractor coins, for ANY P. Taking P = erase T makes the
experiments meet without a density assumption. RootSplit.RR_honest_round7_split
is a different public-honest-win theorem, on a public ideal family and a real
family, with PublicHybridDensity. This round makes no claim to discharge that
density premise or to transport the present bound back to its real family.

The smallest required bridge is PROVED, not assumed:

- AspisRR154Mass.lean:65, materialized_score: every score of the complete log
  and outcome has exactly the same lazyMean under materialization and erasure.
  It uses Round104.materialize_eval and VisitTrace.run_projection.
- :73, reused_coinScore: ReusedAccept is independent of extractor coins, so
  its coinScore is its indicator for ANY fixed coins.
- :81, endpoint_reused_mass: the endpoint's reused coinScore mass equals the
  mass used by the residual consumer, exactly.

There is therefore no failed type/measure identification to hide, and no
additional measure/tape/density transport premise in the chosen endpoint.
AspisRR154Bound.lean:56, **RR_end**, states, with the whole premise list of
reused_accept_bound:

```lean
weakMass (erase T) ≤
  lazyMean (erase T) emptyTable
    (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
  R + eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse
```

The fresh-root mass is RETAINED. In particular FreshKS here is the existing
`KSFailure ∧ ¬ Reused`, with the whole-log extractor. No uniform-oracle KS
bound is presumed for a different programmed distribution.

### Outer tapes

AspisRR154Average.lean:17 defines
`averageMass T E = mean (fun t => mass (T t) (E t))`.
The family is EXACTLY the preceding T with nc t, pc t. Tape is Fintype and
Nonempty. :40 proves the six-term union under this SAME outer mean. :52,
**RR_end_average**, bounds

```lean
mean (fun t => weakMass (erase (T t))) ≤
  mean (fun t => lazyMean (erase (T t)) emptyTable
    (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T t))))) +
  R + eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse
```

Round119's premises are retained FOR EVERY t; the five new hypotheses bound
the averaged charged masses, not each tape separately. No independence
between nc and pc, or between distinct campaign invocations, is asserted.
The produced-root observer is Round47.own of that same T t. Extractor coins
inside weakMass and FreshKS are unchanged; fixed coins in the residual are
harmless only because reused_coinScore proves independence for ReusedAccept.

### Complete premise classification

| Binder/premise of RR_end (and its tape-wise averaged form) | Class and justification |
| --- | --- |
| x0, iv, n, c, Q, K, Q_H, Q_S | Parameters: original Round119 anchor, collision initial state and bounds. No special numerical value or K=1 is asserted. |
| sample, runs, code, nc, pc, adv, D, coins | Parameters: exactly the original public sampler, structured-run law, code, tapes, adaptive adversary, decoder, extractor-coin datum. No source instance is inferred from a type. |
| provider : ChronologicalProviderFixed n c code | Structural premise, unchanged: n>0; on every seed/public/history/oracle, evaluated call log matches issued log, table matches finalTable, issued length≤c. Real source attachment is open. |
| law : ConditionalTableLawFixed (Round47.simulator runs) n code | Structural joint-law premise, unchanged: normalized law of the entire JointCall, tested by every score, under the current history table and the Fin n mean. It is not a new independent-oracle claim. Concrete source/law attachment is open. |
| sourceBudget : Round71.SourceOpeningBudget code | Structural premise of obligation7: at most22*3 opening occurrences in the whole returned SRun, including refusal. Generic propagation is proved elsewhere in Round71; the concrete source instance is open. |
| ∀H, Round95.HonestRunsClassified code (run H T).2.2.2 | Structural source/wallet premise. Includes Round89's universal corrected well-formed code and read classification, SourceHeights=18, and Round95.InstancePerCall on the actual chronological inventory. Its real instance and obligation10 census join are open. |
| ∀H, firstReads emptyTable (eval H (erase T)).1 ≤ Q | Structural whole-campaign budget, including terminal verifier. Q remains the SAME parameter of Collision. |
| ∀H, (eval H (erase T)).2.1.hashCalls ≤ Q_H | Structural adversary hash-call budget, unchanged. |
| ∀H, Round75.samplerReads H T = Q_S | Structural EXACT sampler-read accounting, including repeated/cached reads, unchanged. |
| ∀H j f s, cuts[j]?=some f → selector(prefixOfCut f)=some s → Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K | Structural selected-owner saving-CALL bound, unchanged. It is not an assumed opened-position cardinality; generic m≤264*k is proved elsewhere (7), the concrete wallet/census instance for10 is open. |
| Five eps values | Parameters, separately named rational numbers. |
| MissingTarget / AverageMissingTarget | Open obligation12 on THIS experiment; target below. |
| CollisionTarget / AverageCollisionTarget | Named parameter hypothesis; candidate generic collision estimate proved elsewhere, not instantiated in this round. |
| DuplicateTarget / AverageDuplicateTarget | Open obligation10 on THIS experiment. |
| OutsideTarget / AverageOutsideTarget | Open obligation11 on THIS experiment. |
| ReuseTarget / AverageReuseTarget | Open obligation10 on THIS experiment. |
| Tape, Fintype Tape, Nonempty Tape (averaged theorem only) | Structural finite outer sampling carrier, not a Fintype Bytes assumption. |

Proved elsewhere and USED rather than assumed: Round119.accepted_residual_bound
(obligation9); KSDomain.rr_failure_root_mass (corrected split); the Round104
and VisitTrace interpreter identities. None is a hypothesis carrying the
requested composition. The earlier accepted conditional results1–8 remain
inside Round119's proof dependencies, with their original source preconditions.
All the above structural premises are simultaneously satisfied in section4.
The remaining fresh-root mass is an unestimated conclusion term, not a hidden
new premise. A full small bound for it and the public-hybrid/real attachment
remain beyond this conditional END theorem.

## 3. Five producer targets on this exact experiment

These are Lean Props, NOT proved epsilon estimates. With the T of section1,
the exact fixed-tape definitions in AspisRR154Mass.lean:24–41 are:

```lean
MissingTarget T D eps_missing :=
  mass T (Round64.MissingLabelSHA2 D) ≤ eps_missing
CollisionTarget T iv Q eps_collision :=
  mass T (Round56.Collision iv Q) ≤ eps_collision
DuplicateTarget T eps_duplicate :=
  mass T Round67.DuplicateHonestLeaf ≤ eps_duplicate
OutsideTarget T D eps_outside :=
  mass T (Round80.Outside2 D) ≤ eps_outside
ReuseTarget T D eps_reuse :=
  mass T (Round56.Reuse D) ≤ eps_reuse
```

The corresponding **Average** targets at AspisRR154Average.lean:21–38 replace
each left side by
`mean (fun t => lazyMean (Round104.materialize (T t)) emptyTable
  (fun r => if event r.2 then (1:ℚ) else 0))`.
Thus a producer must supply precisely the actual chronological lazy-oracle
campaign event, with the same outer tape law when used in RR_end_average.

| Epsilon and exact consumer event | Candidate producer; missing transport |
| --- | --- |
| eps_missing: Round64.MissingLabelSHA2 D, BOTH stored-window and terminal-preimage arms | Round153.composed_label_window_bound (AspisRR153LabelBound.lean:20) is the finite-experiment candidate. It retains PathCertificate and adds event cover, offset candidates and selected-answer inventory. Round153.consumer_included/consumer_visibility and terminal_arm/stored_arm give only the conditional pointwise direction. The stored arm still needs issued-input routing; both arms need owning inventory, visibility and selection attachment. Transport C must identify the adaptive finite experiment with this lazy Bytes oracle on ALL branches. D must cover ALL campaign calls on this same oracle, via a joint inventory/program or a same-measure union. No last-call or independent-session substitution. Round153's unfinished fixtures also remain owed. |
| eps_collision: Round56.Collision iv Q = BinCombinedMerkleCollision.Coll iv Q of the observation's run projection | Candidate BinCombinedMerkleCollision.mass, using the SAME universal Q first-read budget. Round56.collision_actual is the pointwise identification. materialized_score proves the log/outcome law needed to lift that projection; outer mean linearity preserves it. No finite/lazy or session mismatch is needed for this generic collision event. This round does not instantiate its numerical bound. |
| eps_duplicate: Round67.DuplicateHonestLeaf, distinct (instance,tree,position) saves with identical leaf input | Round124.duplicateHonestLeaf_bound, AspisRR124IdealMass.lean:167, under SaveInventory for EVERY salt vector, is the candidate. Its mean over Fin(honestLeaves S_h)→State is not the above campaign mean. Need the executed coordinate/save census, injective logical inventory, shared seed/salt/oracle hop and the actual salt law, then transport to the same observation/tapes. The older16*S_h inventory is not an enforced campaign cap; corrected calls/attempts, including at most8*C_h when applicable, must be proved. Round149 Addressing is not this census. Obligation10 stays open. |
| eps_outside: Round80.Outside2 D, prior FIRST adversary OR sampler definition before actual owning leaf read, with the unchanged semantic candidate | Round120's entropy/guessing kernels and Round121's law diagnostics are candidate tools only. Round121's pointwise conditional-entropy obstruction remains in force. Need obligation11's correct chronological salt/seed law with the actual filtration and source/owner attachment, then integrate on this exact lazy campaign. Neither a static query list nor the finite Alias/PreAny bound supplies it. |
| eps_reuse: Round56.Reuse D, semantic cross-INSTANCE first-definer alias | Round120.reuseAt_owner_duplicate (:79), Round123.ledger_salt_inputs_distinct (:62 of LedgerBridge), actual_bad_eq_ideal_bad (:252 of SeedHop), and ledger_seedGuess_bound (:85 of LedgerBridge) are candidates. Need the actual selected owner LeafRead and coordinate/origin census, durable nonce/ledger attachment, seed law and SAME campaign hop. A semantic alias is not Round146's non-shared renewing Alias; Round152.addressing_not_old_alias already distinguishes them. No event or mass renaming is supplied. Obligation10 stays open. |

No bounds for any of these five targets are proved for a general campaign in
this round. Toy probability≤1 below is only the required satisfier's parameter
choice, not producer attachment or an estimate for the real program.

## 4. Joint satisfier, numbers, and necessity scope

No earlier joint satisfier of Round119's COMPLETE conjunction was found.
Round89/95's nonempty build satisfiers alone do not prove its joint-law,
whole-campaign budget, sampler total and selected-owner premises. A new one
is proved, rather than combining separately chosen fixtures.

AspisRR154Toy.lean:214, Toy.joint_satisfier, proves ALL fixed-tape END premises
in ONE conjunction, for the same code, runs, sample, tapes, D and f. There is
one actual prove_h call (even though its reply is bottom), its recorded visit,
and the full unchanged terminal verifier. The code returns the empty SRun;
the sampled statement is the supplied statement, and stored bytes of the
final forgery are set to []. The sampler issues no oracle reads. The provider
and joint law quantify over every history and oracle, not just this execution.
Classification and source envelope are proved for that same code. Every
verifier cut has the actual singleton call list; zero_saves proves K=0 there
WITHOUT depending on selector impossibility. The 1111 first-read cap follows
symbolically from verifier_issued and firstReads≤issued length; the verifier
is not normalized on concrete oracle answers.

Numbers: n=1, c=0, Q=1111, K=0, Q_H=0, Q_S=0, and

```text
eps_missing = 1
eps_collision = 1
eps_duplicate = 1
eps_outside = 1
eps_reuse = 1
residual expression R = 0
weakMass = 0
fresh-root mass = 0
reused-accept mass = 0
END conclusion: 0 ≤ 0 + 0 + 1 + 1 + 1 + 1 + 1 = 5
```

Toy.evaluated (:174) proves the three masses are0. The malformed stored
header rules out acceptance via accepted_paths and parseSummed_header; the
new-statement condition independently fails. Toy.END_numeric (:231) obtains
≤5 by APPLYING RR_end with all premises. Cancellation uses the symbolic
numerator choose(0,22)=0, without evaluating choose(262144,22).
Individual charged masses are not asserted equal to their chosen epsilons.
This is a low-information rejecting satisfier, not an accepting reuse example
or source attachment.

AspisRR154ToyAverage.lean:26, ToyAverage.joint_satisfier, proves the entire
AVERAGED premise conjunction on Tape=Fin1, with that SAME campaign and all
five average-target hypotheses. ToyAverage.evaluated (:45) and END_numeric
(:53) give the identical numerical masses and0≤5 by applying RR_end_average.
It is a genuine nonempty tape average, not an independently chosen law.

### Necessity of a charge in residual inclusion

AspisRR154Violator.lean:82, DuplicateCharge.numerical_violator, and :114,
dropping_duplicate_false, give a numerical deterministic observation test.
For ANY successfully parsed input f,p, choose the leaf's label as
committedRoot p0 and record two structured saves at distinct positions but
the same address. The constructed trace has no asks and returns acceptance
as test data. The produced-root observer is still the fixed Round47.own T,
not a freely chosen observer. It gives

```text
mass(ReusedAccept) = 1
mass(acceptedResidual) = 0
mass(DuplicateHonestLeaf) = 1
mass(MissingLabelSHA2) = mass(Collision) = mass(Outside2) = mass(Reuse) = 0
```

The four other zero-epsilon targets hold; DuplicateTarget T0 fails. Removing
the duplicate term from the residual inclusion yields1≤0, refuted in Lean.
Only successful parse is a Prop precondition, structurally checkable on stored
bytes; f,p,base,coins,D,iv,Q are data. The parsed domain has an earlier explicit
inhabitant, AspisRefine.Pinned.pinned_parse_summed in
AspisPinnedCanonicalParse.lean:32; that source is cited, not replayed/imported
as new evidence here.

LIMIT: this is the local inclusion counterexample, not a false claim that
these annotations implement VisitTrace.game or satisfy HonestRunsClassified.
Its acceptance is test data, not the terminal verifier's decision. A CLOSED
classified-campaign violator of RR_end with one epsilon hypothesis removed
has NOT been built. The compiled family also retains the successful-parse
precondition rather than instantiating that earlier parsed inhabitant in a
new compiled theorem. Those are exactly where the stronger reading of item4
stops. No general security theorem is refuted, restricted or weakened.

## 5. Validation, evidence, and next deliverable

Fresh evidence is RR-LEAN-ROUND154-RECEIPTS.json. Every entry records module
path/source_sha256, source git_revision, attempt, exit, wall time, peak RSS,
swap, cgroup cap, exact printed axiom output, ordered relative LEAN_PATH and
hash of RR-LEAN-ROUND154-LEAN-PATH.txt. That path-list hash is
42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614.

Final exact-source compiles (all exit0, swap0; all times wall; RSS in KiB):

| Module | Attempt | Wall | Peak RSS |
| --- | --- | --- | --- |
| AspisRR154Mass.lean | rr-r154-mass-2 | 0:02.20 | 4365548 |
| AspisRR154Bound.lean | rr-r154-bound-1 | 0:01.54 | 4364556 |
| AspisRR154Average.lean | rr-r154-average-3 | 0:01.51 | 4366908 |
| AspisRR154Toy.lean | rr-r154-toy-4 | 0:04.66 | 4375744 |
| AspisRR154ToyAverage.lean | rr-r154-toyaverage-1 | 0:03.27 | 4360396 |
| AspisRR154Violator.lean | rr-r154-violator-3 | 0:01.65 | 4368404 |

All37 final printed axiom audits contain only propext, Classical.choice,
Quot.sound. No emission external or new trust-row hypothesis is involved.
Fourteen focused attempts include seven changed-source elaboration failures;
all are retained in the short receipts. There was no resource kill, missing
object, unchanged compile rerun or raised cap. Every launch checked HOLD;
one lane scope at a time, MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0.
X20 read-only dependencies and the lane's fresh X20 overlay were reused by
reference. No package-wide, frozen-manifest, Aeneas, Rust or SBF job ran.
Free space was checked before every commit, always above5GiB.

Reused evidence, NOT rerun: RR-LEAN-ROUND119-RECEIPTS.json,
rr-r119-bound-1, source1f97312cf545640aee7d031b458afeb015d9965be0b8cf785f686cf68f56678d;
RR-LEAN-ROUND152-RECEIPTS.json, rr-r152-interfaces-3,
source32e30e11f8ec18fcbc4cb811cb65968837f7b95dda5447f8296ed892d15a2f22;
RR-LEAN-ROUND153-RECEIPTS.json, rr-r153-labelbound-1,
source84902214c1ad1e4ff5c7bb97bef4f8f75131ff582ad14d83f82768cd028f544d,
and rr-r153-arms-2 / rr-r153-consumer-2 for the pointwise arm interfaces.
The other cited older theorem statements retain their own historical evidence;
this round claims no new compilation of them.

Established: transport A and obligation13's CONDITIONAL MODEL endpoint on the
consumer's exact lazy campaign, with five explicit target Props, unchanged
Round119 premises, and the fresh-root mass retained. Both fixed and averaged
premise conjunctions have a joint toy witness. Charge omission is refuted for
the local parsed-domain residual inclusion, with the stronger item4 limitations
stated above. No consumer was changed.

Next MODEL deliverable: the producers must deliver the five target Props on
this experiment; in particular12 needs the remaining B work, C, D and then
concrete attachment;10 needs its census/hop/alias join;11 needs its chronological
law. For the stronger non-vacuity test, construct a classified campaign with
positive reused acceptance and an indispensable charged mass.

Out of scope: proving any general eps bound; transports C and D themselves;
obligation10's census join; obligation11's law; the real program and source
attachment; any bit figure. The separate public density and the remaining
fresh-root estimate are not discharged.

landing check exits 0

Status: target not yet established.
