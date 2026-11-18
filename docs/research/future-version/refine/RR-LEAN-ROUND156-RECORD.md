# Round 156 — derived K and two-call campaign extension

Consumer: **RR_end**, and through it **KSDomain.rr_failure_root_mass**.
Answer: **not decided** for the requested real-shaped satisfier.

K is settled at the model statement boundary. InstancePerCall ALONE does
not imply k≤1: the compiled counterexample has two ordinary observer saves,
no carried structured identity, and k=2. Adding the EXISTING
RunSavesStructured clause gives k≤1 for every cut and every commitment id.
RR_end already requires that clause through HonestRunsClassified; its new
corollary removes the selected-owner K premise and fixes the binomial at
C(264,22). No earlier premise or theorem changes.

The reused round155 code now runs TWICE, with distinct attempt components,
two actual carrying/saving witnesses, different salts BETWEEN calls, and
one actual adversary hash call at the first call's honest leaf address.
The complete RR_end premise conjunction is proved on that same campaign.
The requested all-leaf distinct salts and selected saving-owner verifier
cut remain OPEN. In fact, the reused uniform tree has duplicate mass EXACTLY
1, so this particular extension cannot satisfy DuplicateTarget with any
eps_duplicate<1. That is a compiled obstruction for this construction,
not an unsatisfiability theorem for all campaigns of the requested shape.

All results are MODEL mathematics. Status: target not yet established.

## 1. Statement boundary and attachment target

Read in full: the round155 lead review at the end of RR-LEAN-ROUND21.md;
round155's record, including its premise table, and all ten Lean files;
Round95.InstancePerCall and saved_carries; Round71.k and
Round42.savingCalls; Round72.cuts; Round105.Selection and Eligible;
Round110.selector; Round96.selectOwner. The security/proof operating rules
and RR_end's complete statement were also read.

The initial merge fast-forwarded to
55593e02446b4f73a2bf16381096be84a650affc. Before landing, the current lead
revision c00813e58975223db96a03d99be8f1e47c64cbf9 was merged as well.
Its added Pool/deposit modules are outside this model dependency closure.

Source references below are relative to
`docs/research/future-version/lean/refine/`.
RR-LEAN-ROUND156-STATEMENTS.md transcribes all33 new theorem statements,
including every binder, with file:line references. Every new theorem has
printed axioms in RR-LEAN-ROUND156-RECEIPTS.json.

The requested standalone implication is refuted by
**instance_alone_counterexample**, AspisRR156K.lean:14:

```lean
∀ (x : Public) (l : Leaf),
  Round95.InstancePerCall [Round67.observer x l,Round67.observer x l] ∧
  Round71.k [Round67.observer x l,Round67.observer x l] 2 l.instanceId = 2
```

Each observer run contains an ordinary save and opening. Carries examines
only commit, buildNode and treeBuilt identities, so there is no carried id
in either call. The completion observer DOES execute the ordinary saves.
Thus saved_carries cannot be applied to an arbitrary completion save:
it requires Round49.Saved, an actual structured commit.

The corrected statement is **k_le_one**, AspisRR156K.lean:60:

```lean
∀ (calls : List (Invocation SRun)),
  Round95.InstancePerCall calls →
  (∀ v ∈ calls, Round68.RunSavesStructured v.call.privateRun) →
  ∀ (cut : Nat) (id : CommitmentId), Round71.k calls cut id ≤ 1
```

The structured-save hypothesis is exactly the named existing clause,
not a fact about k packaged into a new field. trace_save_carries first
recovers an erased save with Round69.events_save, then a structured commit
with Round68.erased_save, then applies Round95.saved_carries. Two saving
indices for one id would carry equal attempt components, contradicting
InstancePerCall. The Finset of saving indices therefore has card≤1.
instance_prefix transports the original freshness clause to a cut prefix.

**RR_end_one**, AspisRR156End.lean:16, has the SAME experiment, fixed law,
provider, source-opening budget, classification, Q/Q_H/Q_S budgets, five
targets, fresh-root term and conclusion as RR_end, except:

- K is no longer a parameter;
- the selected-owner k≤K premise is removed;
- C(264*K,22) becomes C(264,22).

Its full before statement is Round154.RR_end; the full after statement is
in the statement inventory and Lean file. It derives the structured-save
clause on actual visits from the retained universal code classification,
restricts freshness to each actual cut prefix, proves k≤1 for ALL ids and
then applies RR_end with1. Selection need not exist for this derivation.
There is no new Prop hypothesis or change of event, quantifier or carrier.

**Attempt attachment target:** in the MODEL, id.attempt is a Nat field of
CommitmentId. InstancePerCall binds it to distinctness ACROSS INDEXED honest
call occurrences: any carried identities of distinct calls must have
unequal attempt components. It is not intrinsically bound to the call
index, tape, public input, witness, signature, root or tree kind. Attaching
that property to actual wallet allocation remains the client requirement:
distinct commitment ids across honest calls, with the stronger distinct
attempt components required here. No nonce-generator conformance is proved.
The extension below chooses the completed-reply ledger length as its
allocator, and proves it yields attempts0 and1 on its two actual calls.

## 2. One reused campaign and its exact positive scope

AspisRR156Code.lean reuses Round155.publishedCode, its finite program law,
replay, symbolic height18 tree and publication unchanged. The base leaf is
chosen from h.replies.length. The two chosen identities are (attempt0,tree0)
and (attempt1,tree0); their salts are defined constant states0 and1.
Neither a state space nor a height18 tree is enumerated or evaluated.

provider, law, sourceBudget and classified instantiate the old universally
quantified proofs at that history-dependent base. The law is still the
complete call law obtained from the SAME program on the current table,
then passed through Round47.simulator. It does not assume independent
oracles or discard private execution, tables, logs, replies or conflict.

AspisRR156Campaign.lean invokes the same sampled public input twice. Each
sampler executes one ask at[]. Both calls return a Some proof Input, with
complete C1 height18 builds, saves and two opening occurrences per run.
The adversary then executes ONE .hash at probe, the first call's actual
honest leaf address, and submits the second reply. The full unchanged
terminal verifier follows. actual proves the complete log and exact two
invocation records, including their actual suffixes. firstTrack and
secondTrack are executions of track, not invented call data.

honest proves InstancePerCall on that actual two-call inventory for EVERY H.
uniform_ids and joint_ids establish that every structured identity in each
run is its chosen base id; code_ids and ledger_lengths identify attempts0
and1. This is not a singleton/vacuous freshness proof.

**nonvacuous**, AspisRR156Witness.lean:40, supplies both actual calls,
structured carries, genuine saves, unequal attempt components, unequal
BETWEEN-CALL salts and probe=(leaf H 0 0).address. **hash_calls** proves
hashCalls=1 for every H, including cache hits. hashBudget proves both
1≤hashCalls and hashCalls≤1. No verifier-origin or sampler-origin read is
substituted for the adversary's hash call.

The numerical parameters are:

```text
n = 1                       (tape cardinality; honest calls = 2)
c = cellCount(18)+75 = 524362 (per-call honest issued-read bound)
Q = 2*cellCount(18)+1264 = 1049838
Q_H = 1                     (attained)
Q_S = 2                     (exact executed sampler occurrences)
K = 1                       (derived from the retained classification)
eps_missing = eps_collision = eps_duplicate = eps_outside = eps_reuse = 1
```

The global Q proof bounds firstReads by the actual issued length and sums
the two honest bounds, two sampler reads, one adversary read and1111
terminal-verifier reads. histories_agree proves agreement of both actual
call histories with H, so completion of the history table is justified.
The explicit residual expression is

```text
R = 1114 * C(264,22) / C(262144,22) > 0.
```

residual_positive proves positivity symbolically using choose_pos.
END_instantiated applies RR_end_one to this same campaign, yielding
weakMass≤fresh-root mass+R+5. The coefficient1114 includes the actual
Q_H=1; it is not the zero-adversary-hash case. No general event estimate or
accepting honest proof is claimed.

## 3. Every RR_end premise on this campaign

| Premise | What makes it true; nontrivial scope and limits |
| --- | --- |
| Positive finite tape and ChronologicalProviderFixed | Fin1; provider specializes round155's exact replay log/table and c bound at each actual ledger-selected base. Nontrivial on TWO real height18 C1 programs, each with524362 honest reads. |
| ConditionalTableLawFixed for Round47.simulator runs | law reuses the exact finite program-output law at that same history-dependent base and table, including cached/fresh branches and private data. Nontrivial; no independently selected law. |
| SourceOpeningBudget | Two syntactic opening occurrences per returned honest run, so2≤66; sourceBudget retains the universal invalid-public empty branch. Nonempty on BOTH actual calls. |
| HonestRunsClassified: full universal code part | classified retains complete indexed tree validity, received labels/links, corrected completed-root body, structured-save-only syntax and transcript chain. Nontrivial for C1 and its full run. No C2/folded witnesses. |
| SourceHeights and EveryReadExactlyOne | Reused source-width classification covers every honest issued read and height18 marker. Nontrivial on both C1 builds. Sampler/adversary reads keep their actual origins. |
| Round95.InstancePerCall | honest, code_ids, ledger_lengths and nonvacuous prove two actual carrying calls with unequal attempts0/1. NON-VACUOUS. It is a model allocator example, not wallet-source attachment. |
| Universal firstReads≤Q | budget covers the entire combined experiment, both samplers/calls, adversary hash and terminal verifier. Nonempty logs; conservative issued-read upper bound. |
| Universal hashCalls≤Q_H | hash_calls/hashBudget prove EXACTLY1 and the attained budget1. NONZERO actual .hash at an honest leaf address. |
| Exact samplerReads=Q_S | samplerTotal proves2 on actual cut origins, retaining cached occurrences. Nontrivial exact count. |
| Selected-owner k≤K | ownerBound is derived from k_le_one and actual-prefix freshness/structured visits. It works for every id, independent of selection. Existence of a selected saving-owner VERIFIER cut remains UNPROVED, so selected-owner necessity is not claimed. |
| MissingTarget, BOTH MissingLabelSHA2 arms | Generic indicator mass≤1 on this exact campaign. No sharp estimate or positive semantic-candidate witness. Stored bytes remain[]; no accepted parse is claimed. |
| CollisionTarget at the same Q/iv | Generic indicator mass≤1, with no collision exclusion or empty-log justification. Nonempty shared log; no general producer estimate. |
| DuplicateTarget | Generic≤1 is EXACT here: duplicate_mass=1 and duplicate_target_iff prove the target iff1≤eps. DISTINCT WITHIN-TREE salts are absent. This is an identified obstruction to this reuse, not a small duplicate bound. |
| OutsideTarget, including sampler-origin first definitions | Generic indicator mass≤1 on the same materialized observation. The real sampler reads remain present. No chronological entropy estimate. |
| ReuseTarget | Generic indicator mass≤1 on the same campaign. Cross-call attempt distinctness is exercised, but no general alias/hop estimate is proved. |

joint_satisfier, AspisRR156Satisfier.lean:15, proves this whole conjunction
without any Prop hypothesis. D and iv are data; END_instantiated also takes
coins as data. The classifier's invalid-public empty branch is retained
universally; the actual closed campaign uses Round155.fixed_public_source.

## 4. Exact obstruction and work still owed

**duplicate**, AspisRR156Witness.lean:55, proves DuplicateHonestLeaf on
EVERY actual execution of the extension. It takes the first call's genuine
saved positions0 and1, whose coordinates differ but whose addresses agree.
The proof uses actual saved leaves of the reused full height18 tree.

**duplicate_mass**, :67, proves mass=1; **duplicate_target_iff**, :78,
proves the exact statement

```lean
∀ (D : LiteralByteProtocol.Decoder) (eps : ℚ),
  Round154.DuplicateTarget (campaign D) eps ↔ 1 ≤ eps
```

Consequently the named shape "this two-call uniform-tree extension AND
eps_duplicate<1" is unsatisfiable. In particular eps_duplicate=0 cannot be
proved by changing only the cross-call salt or attempt allocator. This is
not a contradiction in RR_end's premises: joint_satisfier establishes them
with eps_duplicate=1. It is also not a contradiction for an indexed-salt
extension of the campaign.

The requested shape therefore remains undecided at two exact obligations:

1. Replace the uniform leaf-address construction by an indexed salt family
   and carry it through the REAL asks, complete indexed build/received-label
   validity, replay law and every-read classification, preserving the old
   campaign interfaces. Prove equal saved addresses identify the SAME
   (instance,tree,position), hence DuplicateTarget0 on that actual campaign.
   Merely declaring an injective salt function does not discharge this join.
2. Exhibit H,j,f,s for that same campaign with an actual cut at indexj,
   f.origin=.verifier, Round110.selector(prefixOfCut f)=some s and
   k f.beforeCalls f.beforeCalls.length s.owner.2.1=1. The proof must establish
   strict-prefix freshness, decodeRootAt, a completing drawn owner and
   PrefixChain at that exact verifier cut. The new k≤1 theorem does not
   supply the existential. No selector/output/coverage conjunct is assumed.

No compiled contradiction for the broader requested shape is claimed.
C2/folded remain absent; their construction was optional if cheap.

Out of scope: proving any of the five targets beyond what the satisfier
needs; transports C and D; the real program; any bit figure. Source
refinement, real wallet nonce allocation and simulator-to-real transport
are not established.

## 5. Hypotheses, receipts and validation

The counterexample and final campaign/END instances retain NO Prop
hypotheses. The corrected generic k lemma takes only the named
InstancePerCall and RunSavesStructured preconditions. Helper hypotheses
are structural save membership, carried-id membership, list lookup,
indexed-prefix inclusion and table agreement. Their complete statements
are in the inventory; they are discharged at the actual campaign by the
interpreter, retained classification, ledger lengths and histories_agree.
RR_end_one retains exactly the listed original structural/law/budget/five
target premises; it adds none. All results are model theorems.

Fresh evidence: RR-LEAN-ROUND156-RECEIPTS.json. Twelve distinct
(module,source_sha256) attempts, seven final exit0 compiles and five exit1
elaboration attempts. All33 final theorem audits use only propext,
Classical.choice and Quot.sound, or subsets. No emitted external axiom is
used. Each attempt records module/hash, exact git revision, unique attempt,
exit, wall, peak RSS, swap, cgroup cap, printed axioms, path-list hash and
ordered relative LEAN_PATH.

| Final module | Attempt | Exit | Wall | Peak RSS KiB |
| --- | --- | --- | --- | --- |
| AspisRR156K.lean | rr-r156-k-2 | 0 | 0:01.46 | 4359324 |
| AspisRR156End.lean | rr-r156-end-2 | 0 | 0:01.53 | 4356496 |
| AspisRR156Code.lean | rr-r156-code-2 | 0 | 0:02.47 | 4541948 |
| AspisRR156Campaign.lean | rr-r156-campaign-2 | 0 | 0:01.59 | 4365520 |
| AspisRR156Budgets.lean | rr-r156-budgets-2 | 0 | 0:02.67 | 4359572 |
| AspisRR156Witness.lean | rr-r156-witness-1 | 0 | 0:01.43 | 4361796 |
| AspisRR156Satisfier.lean | rr-r156-satisfier-1 | 0 | 0:01.47 | 4370912 |

Every compile used one capped X20 slot at a time after checking HOLD.
MemoryHigh=6442450944, MemoryMax=8589934592, MemorySwapMax=0; measured swap0
throughout. The path-list hash is
42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614.
The five failed attempts were replaced by changed source: membership
normalization, target namespace qualification, explicit symbolic law
rewrites/record syntax, list association and Boolean-origin filtering.
No memory-pressure kill occurred. No unchanged compile or regression was
repeated; no package-wide, generated-certificate, Rust, Aeneas or SBF job ran.

Reused without replay: the X20 dependency closure; round89/95 symbolic
build/classification results; all ten round155 objects and their recorded
receipts; RR_end and its mass-composition dependencies. The later lead
merge did not change these imported modules. Mac free space was checked
before every commit, including the merge, and remained above150GiB.

Next deliverable: the indexed-salt tree/read/classification join, followed
by the actual selected saving-owner verifier-cut existential, on ONE
campaign with these non-vacuous call/hash budgets.

Status: target not yet established.

landing check exits 0
