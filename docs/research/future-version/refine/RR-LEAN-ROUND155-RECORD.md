# Round 155 — nonempty source-height campaign satisfier

Consumer: **RR_end**, and through it **KSDomain.rr_failure_root_mass**.
Answer: **not decided**.

Delivered: ONE campaign satisfying the WHOLE fixed-tape END premise
conjunction, with a nonempty returned structured run, a complete height-18
C1 tree, saved leaves, two counted opening occurrences, 524362 actual honest
oracle reads and one sampler read. The same campaign instantiates the
averaged END theorem. Its completed inventory has saving-call count exactly
one. **A verifier cut whose selector chooses that saving owner has NOT been
proved to exist.** Thus K=1 is a valid upper bound, but its necessity in the
selected-owner premise is not established. C2/folded trees and their opening
occurrences are also absent. This is the largest compiled shape delivered,
not the requested full real-shaped satisfier and not an unsatisfiability
finding.

All results are MODEL mathematics. Status: target not yet established.

## 1. Campaign and precise positive scope

Read: the complete round154 lead review; round154 record sections2 and4 and
AspisRR154Toy.lean; RR_end and every retained premise, following the
repaired JointLaw/provider, replay interpreter, classification, tree validity,
source-width grammar, opening occurrence, cut/selector and saving-call
definitions. Read the round89 and95 build satisfiers, including their actual
universal quantifiers. The old miniature has height1 and is not used here.
The source-height constant remains18.

The initial merge fast-forwarded to c4fe743c66bdfe5e7fe2f4468ad14dceedb8d9b8.
Before the evidence landing, the later origin/future-version revision
45997b85e59d14cb239ea2382bb1a4109caa0eb1 was merged as well.

All source references below are relative to
`docs/research/future-version/lean/refine/`.
RR-LEAN-ROUND155-STATEMENTS.md transcribes EVERY new theorem's full statement
and file:line, with the ambient typeclass context. No premise of an earlier
theorem or event was edited.

The closed data are `fixedBase` and `fixedPublic`
(AspisRR155Witness.lean:14–15). fixedPublic has empty pubBytes and tag2;
fixed_public_source proves exactly Round84.SourcePublic's byte-width and
first-byte conditions. No semantic public parser or spend relation is
claimed. fixedBase's tree identity is attempt0/tree0 and its salt is a
defined zero state.

The sampler makes one ordinary ask at the empty byte address, logs its
answer and returns fixedPublic. `publishedCode` then executes the actual
Round89.jointCode build, adapted only from Unit to Fin1. Its events contain:

- the complete symbolic C1 tree at height18, all its structured commits and
  buildNode receipts, and its exact treeBuilt marker;
- the source-width transcript chain through phase71;
- two opening occurrences, at positions0 and1 of that same tree.

The root is `Round89.uniformValue base H 18`, and its build is
`Round89.uniformBuild base H root 18 0 0`. Neither is evaluated. Leaves use
Round89.uniformLeaf: the C1 tag, 480-byte payload and source salt. As in the
older build satisfier, all positions deliberately share their byte input.
This is not salt freshness or duplicate-leaf exclusion.

`publish` retains every event, issued log, table, programmed entry and
conflict flag, and sets the reply and the structured run's result to
`some (proofInput x root)`. The proof function has an initial root/defined
zero word and source-width payload messages. Its stored byte list is empty;
no well-serialized or accepting honest proof is asserted. `valid_result`
and `wellformed_result` prove that changing the result preserves the
complete existing tree-validity predicate, rather than assuming that fact.
The adversary returns this reply. The unchanged complete terminal verifier
runs and rejects it.

AspisRR155Witness.lean:27, **actual_source_call**, is on the actual campaign's
invocation list, for EVERY H. It proves the singleton visit, Some reply,
height18 marker, genuine saved leaf, exact two openings, exact replay log
and the factorization of the complete log into sampler read, honest reads
and the actual verifier suffix. :58, honest_issued_length, proves524362
honest issued reads. No annotation-only query is substituted for an ask.

AspisRR155Saving.lean:62, **actual_saving_count**, proves

```lean
Round71.k (run H (campaign base D fixedPublic)).2.2.2 1 base.instanceId = 1
```

for every H and D. It derives the actual completion-trace save from the
structured commit and counts the singleton saving CALL, not the number of
leaf positions. This is a completed-inventory statement, not a statement
about a selected verifier cut.

## 2. The exact law, provider, and conjunction

AspisRR155FiniteLaw.lean defines `outputs P tab` by the finite query tree:
a done result has weight1; a cached ask follows the cached branch; a fresh
ask sums all State answers with their uniform rational weights and updates
the SAME table. The enumeration is a defined term and is never evaluated.
outputs_score proves its expectation is the existing lazyMean for every
output score; outputs_nonnegative and outputs_isLaw prove normalization.

AspisRR155ReplayLaw.lean:16, outputs_witness, proves that every enumerated
output is an actual evaluation on an oracle extending its starting table.
The run distribution is the privateRun projection of precisely those
outputs. The simulator is EXACTLY Round47.simulator of that distribution.
`lawAt` and published_law prove equality of the entire joint call law,
including private execution, tables, logs, reply and conflict. There is no
independent-oracle assumption or arbitrary choice of a law matching only
public replies.

The provider proof first proves events_final at symbolic height and then
instantiates it at18. It identifies replay's table with finalTable of the
actual issued log, including duplicates/cache hits. `providerAt` and
published_provider quantify over every tape, public input, history and
oracle. Invalid SourcePublic inputs use the existing empty-run branch;
that branch is explicitly vacuous for saves/reads/height markers.

AspisRR155Satisfier.lean:15, **joint_satisfier**, proves the complete
conjunction. AspisRR155Average.lean:45, **closed_joint_satisfier**, specializes
it to the closed public/leaf data. No Prop hypothesis is retained by these
statements. D and iv are data, and coins are data for the END applications.

The numerical parameters, derived from the program, are:

```text
n = 1
c = cellCount(18)+75 = 524362
Q = cellCount(18)+1187 = 525474
Q_H = 0
Q_S = 1
K = 1 (proved upper bound; selected-owner necessity unresolved)
eps_missing = eps_collision = eps_duplicate = eps_outside = eps_reuse = 1
```

The whole-campaign Q bound follows from firstReads≤issued length, the
provider's honest bound, the one sampler occurrence and the existing1111
terminal-verifier issued-read bound. Q_H follows from the actual outcome;
Q_S follows by counting the cut origins, including cached occurrences.
These are proved universal budgets, not unexplained parameter choices.

## 3. Every END premise, including vacuity

| Premise | Campaign witness and exact nontrivial/vacuous scope |
| --- | --- |
| Positive finite tape, ChronologicalProviderFixed | n=1, actual asks and exact replay table/log. Nontrivial on the closed campaign's524362 honest reads. Universal invalid-public branch has empty read list. |
| ConditionalTableLawFixed (Round47.simulator runs) | published_law derives the normalized complete joint law from outputs of the SAME code on the current table. Nontrivial: it covers fresh and cached branching and private runs, not just a deterministic bottom call. |
| SourceOpeningBudget | openings_eq/joint_openings identify exactly two occurrences in the returned run, so2≤22*3. Nonempty on the campaign; empty on invalid-public branches. No claim of22 openings per tree or three trees. |
| Round95.HonestRunsClassified, universal code part | published_classified uses Round89.joint_satisfier at18 and proves result-publication preservation. WellFormedCommit checks received labels; WellFormedTree checks complete indexed build validity, all child links/answers, all saves and completion markers; corrected CompletedRootsBody, structured-save-only rule and TranscriptChained are retained. Nontrivial for the C1 build, its reads, chain and marker. C2/folded marker cases and unused frame kinds have no witnesses here. |
| SourceHeights and EveryReadExactlyOne | Every actual honest read has a unique source-width Frame and its ownership/body; all treeBuilt heights are18. The exact C1 marker makes height non-vacuous. The ordinary sampler read is not reclassified as an honest-code read. |
| Round95.InstancePerCall | Actual inventory is a singleton. VACUOUS for the requirement that two DISTINCT call occurrences have different attempt components. It does not demonstrate repeated-call wallet freshness. |
| Universal firstReads≤Q | Proven for the entire campaign, sampler, honest code and terminal verifier together. Nonempty logs; conservative issued-read upper bound rather than exact distinct-read count. |
| Universal hashCalls≤Q_H | Q_H=0; the adversary issues no hash calls. Zero-work case, explicitly trivial for this origin. |
| Exact samplerReads=Q_S | Q_S=1. One executed, logged sampler read; nontrivial exact occurrence accounting. |
| Selected-owner bound at Round72.cuts / Round110.selector / Selection | ownerBound derives k≤beforeCalls.length≤1 from the actual singleton inventory and cut_prefix, for ALL selections if any. Selector existence at a verifier cut is UNRESOLVED; this implication may still be vacuous there. actual_saving_count=1 does not discharge that missing existence. |
| MissingTarget, both MissingLabelSHA2 arms | Formal bound≤1 from indicator normalization. The candidate's parseSummed [] requirement has no witness, and the terminal-preimage arm also requires acceptance; this example does not exercise a successful semantic candidate. No general producer estimate. |
| CollisionTarget, same Q and iv | Formal bound≤1 on the actual lazy campaign; no empty-log justification or collision exclusion. The collision event is not removed or estimated sharply. |
| DuplicateTarget | Formal bound≤1. The actual complete tree has repeated leaf byte inputs; distinct positions are not excluded. This is not an off-Duplicate witness or a birthday estimate. |
| OutsideTarget, including sampler-origin first definitions | Formal bound≤1; its semantic candidate again requires parseSummed []. Candidate scope is vacuous here. The sampler's real read is still present in the shared log. No chronological entropy estimate. |
| ReuseTarget | Formal bound≤1; semantic candidate scope is vacuous on stored[]. Singleton calls also do not exercise cross-call freshness. No alias/hop estimate. |
| Averaged form | Tape=Fin1, SAME campaign and tapes. averaged_targets and END_average_instantiated prove the five averaged bounds and apply RR_end_average with all structural clauses. No independence assumption. |

Bottom definitions used in this audit: replay erases commits into a leaf
query followed by a save, nodes into queries and markers into no reads;
execute memoizes every event read. SourceOpeningBudget counts erased opening
OCCURRENCES. Classification's leaf body demands a structured save, its node
body an indexed buildNode with the received answer, and its transcript body
a source-payload chain under a C1 marker. InstancePerCall ranges over indexed
call occurrences and all carried structured identities. cuts retains every
ask and its strict prior log/calls. Selection is data only. Eligible requires
current-input freshness, decodeRootAt and selectOwner; Eligible' additionally
requires a logged non-advance-to-advance PrefixChain. Round71.k is the card
of the saving-call filter on range(min cut calls.length). No field of any
new structure carries these conclusions.

## 4. Masses, and the exact remaining obstruction

AspisRR155Satisfier.lean:67, **evaluated**, proves, exactly:

```text
weakMass = 0
fresh-root mass = 0
reused-accept mass = 0
acceptedResidual mass = 0
```

The terminal verifier rejects the empty stored header. The final statement
also equals the sampled/queried statement, so NewStatement fails
independently. The residual EXPRESSION in END, with the proved budgets, is

```text
R = 1112 * C(264,22) / C(262144,22) > 0
```

residual_positive proves positivity using choose_pos, without computing
EITHER binomial. END_instantiated applies RR_end and yields0≤R+5.
END_average_instantiated gives the same conclusion over Fin1. The actual
residual mass being0 is compatible with a positive upper expression; it
does not prove K is necessary at a selected cut.

The exact missing lemma can be named `actual_source_selected_verifier_cut`.
For the closed campaign, fixing for example D to the decoder returning none,
it must prove the following EXISTENTIAL, without assuming its conjuncts:

```lean
∃ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
  (Round72.cuts H (campaign fixedBase D fixedPublic) [] [])[j]? = some f ∧
  f.origin = .verifier ∧
  Round110.selector (Round105.prefixOfCut f) = some s ∧
  Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1
```

What is missing is the actual source-to-terminal prefix/root route: exhibit
a fresh verifier Q22 cut, show decodeRootAt recovers the built root from
that exact prefix, show selectOwner returns a completing owner there, and
join that selection to the saving call. Round103.accepted_decoder_at needs
acceptance and cannot be used on this rejecting campaign. The generic
traceBack_build and prefix-chain lemmas are ingredients, not that
instantiation. No compiled contradiction at this boundary is asserted.
The completed inventory has already been shown to save once, so removing
that missing selector join by simply declaring K=1 would be incorrect.

Assessment of the requested shape:

- (a) PARTIAL: full height18 C1 build, actual saved leaf and two openings,
  real issued reads, and Some proof Input are proved. No C2/folded build,
  their openings, or correctly serialized honest proof is delivered.
- (b) NOT ESTABLISHED: actual completed-inventory k=1 and the universal K=1
  upper bound are proved, but no selected verifier saving-owner cut.
- (c) ESTABLISHED: Q_S=1 and all three budgets are proved.
- (d) ESTABLISHED: exact zero residual/fresh/reused masses and explicit
  positive R above.

The existing nonempty source-height campaign refutes an UNSAT claim for ALL
nonempty honest runs or ALL campaigns with real reads. It does not settle
UNSAT versus SAT for the stronger selected-owner requirement. Extending the
one-tree syntax to three kinds needs symbolic kind/offset composition and
its classification proof; that is additional construction work, not an
identified contradiction. The selected-cut question remains undecided,
rather than being attributed to tree size.

Out of scope: proving any of the five general targets; transports C and D;
the simulator-to-real step; the real program; any bit figure. No source or
security refinement is claimed.

## 5. Hypotheses, evidence and continuation

Every final satisfier and END instantiation has only data parameters and
built-in finite/typeclass data; it has NO Prop hypothesis. fixedPublic and
fixedBase close the public/leaf inputs. Generic helper hypotheses are fully
transcribed in the statement inventory: output membership, recorded-answer
consistency, table agreement, source-public grammar and structured-save
membership, plus finite-carrier instances. They are structural
preconditions of helper lemmas and are discharged in the campaign by the
interpreter, fixed_public_source, sampled_agrees and imported build lemmas.
No contract, new trust fact or assertion of selector existence is assumed.
All results are model theorems, not local emitted-source refinements.

Fresh evidence: RR-LEAN-ROUND155-RECEIPTS.json. Its25 attempts have distinct
(module,source_sha256) pairs:10 final exit0 compiles and15 exit1 attempts.
All68 new theorem names have printed axiom evidence, with final audits
containing only propext, Classical.choice and Quot.sound (or subsets).
There is no emission external or additional trust row.

| Final module | Attempt | Exit | Wall | Peak RSS KiB |
| --- | --- | --- | --- | --- |
| AspisRR155FiniteLaw.lean | rr-r155-finitelaw-3 | 0 | 0:01.52 | 4368732 |
| AspisRR155ReplayLaw.lean | rr-r155-replaylaw-2 | 0 | 0:01.55 | 4360944 |
| AspisRR155Envelope.lean | rr-r155-envelope-2 | 0 | 0:02.01 | 4363788 |
| AspisRR155Published.lean | rr-r155-published-4 | 0 | 0:01.90 | 4377288 |
| AspisRR155Campaign.lean | rr-r155-campaign-4 | 0 | 0:01.80 | 4360392 |
| AspisRR155SourceShape.lean | rr-r155-sourceshape-3 | 0 | 0:01.53 | 4358696 |
| AspisRR155Satisfier.lean | rr-r155-satisfier-3 | 0 | 0:01.94 | 4370292 |
| AspisRR155Witness.lean | rr-r155-witness-1 | 0 | 0:01.50 | 4366340 |
| AspisRR155Saving.lean | rr-r155-saving-2 | 0 | 0:01.52 | 4359616 |
| AspisRR155Average.lean | rr-r155-average-1 | 0 | 0:01.58 | 4366392 |

Every attempt records its committed source revision/hash, ordered relative
LEAN_PATH, path-list hash, wall time, RSS, exit, swap, cap and printed axioms.
Swap is0 throughout; MemoryHigh=6442450944, MemoryMax=8589934592,
MemorySwapMax=0. RR-LEAN-ROUND155-LEAN-PATH.txt has sha256
42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614.
All launches checked HOLD and used one capped slot at a time in X20.

Failure retained and replaced: rr-r155-replaylaw-1, peak7168592KiB, exit1,
encountered the Lean memory guard in the concrete-height provider join.
The replacement proved providerAt at symbolic height before instantiating18;
rr-r155-replaylaw-2 used4360944KiB. The cap was not increased. A premature
dependent Satisfier launch failed because this round's SourceShape object
was not yet produced; its next launch used changed source after that local
module compiled. Other failures were focused elaboration/projection
repairs. No unchanged compile, full regression, generated certificate,
Aeneas, Rust or SBF job was run. Mac free space was checked before EVERY
commit, including the merge, and stayed above150GiB.

Reused without replay: the X20 dependency closure, the round89/95 symbolic
build/classification results, Round71's source envelope consumers,
Round119.accepted_residual_bound and round154's mass composition/END
results and generic indicator bound. Their earlier receipts remain the
evidence for those unchanged objects. Only this round's source files were
compiled anew.

Next concrete deliverable: the closed existential selected verifier cut
above; then the C2/folded symbolic build/classification composition and
explicit nonempty serialized honest reply if the full shape requires it.
No premise should be changed to bypass those obligations.

Status: target not yet established.

landing check exits 0
