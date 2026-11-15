# Lane R33 phase 2b — derived checks and causal experiment

Status: target not yet established.

15 November 2026, Stream A / zk-11 handoff. Model only: deployed packed
`verify_hooked`, Merkle last, two-fold schedule. `verify_with_certificate` and
one-fold variants remain excluded. Base revision
`8066cacb632962bc7e42add081c606a53c8dd961`, branch
`aspis/r33-model-20261115`; this record's commit pins the listed source hashes.
No Rust, existing Lean, Final*/Follow*/FinalAddr/FinalDecoding, Charge,
ChargedWeight, HitMass weighting, FailureBound, join or top theorem was edited.
No push, merge, wallet/key operation, deletion or manifest replay occurred.

## Established and limits

The new acceptance decision is `AspisR33.dV_aspisR33`; the complete NEW verifier
is `AspisR33.Decision.verifier D stored (dV_aspisR33 stored) pub pf`.
The phase-2a `verifierR33` is retained exactly as historical phase-2a evidence
and still names the old decision. It is not silently relabelled as the new one.

`FinalPartR33` keeps the old existential m33/claimS/rhs2 and adds
`m33 = claimsMessage claimS rhs2`. This is the section-3 permitted messageDef
form: the existing claim/rhs2 definitions and six-round conjunct remain.
`AspisChecksR33` extends OLD checks with the same explicit messageDef.
`Checks.toAspisChecks` constructs that field from the strengthened decision;
it is not assumed by ProtocolR33 or hidden in a new correctness class.
`FinalPartR33.toOld` proves that dropping the literal equality gives OLD
FinalPart. There is no claim that arbitrary-list OLD acceptance implies NEW
acceptance. Execution and experiment statements refer explicitly to NEW.

The complete accepted NEW-run statement is `accepted_run_pair33`
(AspisR33Acceptance.lean:19): acceptance supplies p,q,i from this decision's
parseReachedS, ordered queries and input; row 33 contains exactly
`claimsMessage (i.data.p1.eval i.data.alpha1)
(rhs2Of eK (rhoOf i.rho) (values i.data q))` and its pair decoder returns those
values. `accepted_derived33` uses 2a's read33Bytes_typed_agreement on those
same p,q,i and read33_end. No decoder, stored-proof correctness or prover-query
hypothesis is added. The accepted_detailsSR33 projection supplies its domain
facts. Word-enrichment transport retains the exact equality because the message
is a payload; rhs2 transports using the same existing selected observations.

The chain is NEW Decision → Checks.ofTypedS → Checks.transportS →
Checks.toAspisChecks → Run.accepted_checks40 →
Checked.accepted_checks_canon40 / checked_acceptance40 →
Checked.fibre_checks40. The last theorem supplies the new
Checked.CheckedAcceptance40 D s (dV_aspisR33 s) interface with the same
Q+1111 collision argument, and explicitly threads the already supplied stored
proof through the pair-prover/recorded-run wrappers. It closes the acceptance
portion of the clean interface, not no-hit/follow/weighting or a clean failure
probability theorem. The new root-frame replay comparisons are deliberately
restricted to below 33 (frame prefix ≤33), sufficient for roots at 0,2,30;
OLD all-row comparison theorems remain under their OLD names.

The experiment is DEFINED, not merely proposed:
`exp D P = HitMass.projected D dV_aspisR33 P` in AspisR33.
Its operational runner sequentially binds rowsR33 and the new decision. There
is no FS2.Protocol coercion, H-dependent executable prover adapter or transcript
replay in the runner. The stored-input prover, raw output carrier, Q and hq
retain their OLD types. The recording compiler enriches words using the existing
binary builder; verifier_enrich is Program equality. first_reads proves the
repeat suffix adds no distinct read. verifier_issued gives 136+975=1111;
projected_first_reads gives Q+1111 for every P and H under exactly OLD hq.
No collision term or numeric constant changes, and no probability theorem is
claimed for the NEW experiment.

`exp_replaceSlot33` and `exp_replaceSlot33_extractor` quantify over every D,P,H
and every replacement literal m, with NO hypotheses about P's oracle queries,
message validity or acceptance. They prove equal whole-experiment traces and
acceptance, equal output off 33, and equal public input plus initial/final
recovered words consumed by the actual recorded extractor. The raw output still
retains the unused submitted slot: full raw proof equality is neither asserted
nor needed. SameInput33 / SameView33 express relational equality for helper
proofs; the unconditional replaceSlot33 corollaries discharge those relations
by pure output postprocessing without an oracle call. The compiler builder uses
only commitment frames below 33; executable extractor replay uses only cuts
0,2,30. Both are proved invariant even on malformed/rejected executions.

These are model, codec, causal execution and acceptance statements. They do not
prove Rust parser/field codec/trace refinement, artifact correspondence, final
first-read follow with arbitrary prior P queries, no-third-route charging,
weighted hit mass, either top bound or the release security contract.
No such obligation is repackaged as a new premise.

## Validation and reuse

All compilation was on the dedicated host, through fv_slot.sh, 8 GiB max,
6 GiB high, MemorySwapMax=0, per-module
`lake env lean -j1 -M7000 -DElab.async=false`. New objects are only in
W/r33/out first on LEAN_PATH; r6 objects were read only. No raw L187 objs path
was used. No process-control command acted on a foreign PID. No limit was
raised. Smallest changed target compiled first; dependent targets followed.
The only deterministic-heartbeat failures were elaborator reduction/unification
issues. The replacement marked transcriptR33 locally irreducible and supplied
explicit parser/namespace/constructor information; no theorem, hypothesis,
constant, resource cap or heartbeat allowance was weakened/raised.
All final focused targets and the final statement/axiom audit exit 0.

New evidence is the final focused objects, exact declaration/axiom audit and
receipts. Reused unchanged: 2a codec/reader/causal runner and budgets; R1
canonical codec, stored parser, typedRows/input, binary recovery,
semantic/matching readers, selected observation and pair transport,
merged authentication/budget, generic recording/repeat-suffix and replay laws.
Checks/Run/Checked copied proofs reinstantiate those same unchanged generic
lemmas in the new environment; imported r6 closure evidence is historical cache
evidence, not a new coherent release replay. No runtime/adversarial/Rust/Aeneas/
SBF/dense-arithmetic suite was run because its covered artifacts did not change.

Exact host receipts, all stderr/stdout, argv, timing, admission reservations,
limits, scope wall, memory events and hashes are retained in
[evidence/r33-phase2b/host-evidence.json](evidence/r33-phase2b/host-evidence.json).
The declaration index is
[evidence/r33-phase2b/declarations.json](evidence/r33-phase2b/declarations.json).
Every listed target's revision is the base above plus its SHA-256 in its stdout;
failed variants are distinguished by their own hashes. The successful final
sources and reused direct-import sources were hash-compared with local files.
The host evidence includes source and object hashes and the exact compile/slot
script text and hashes. This records what was compiled against rather than
claiming a rebuild of the cached dependency closure.

Every receipt command was exactly:
`bash $W/fv_slot.sh <attempt> 180 bash $W/r33/compile.sh <target>`;
launch was nohup in a separate ssh call; short jobs completed before subsequent
polls. W=/home/dombarker/project-offloads/future-version-20261111 and
L=/home/dombarker/project-offloads/codex-cx-replay-l187-20261109.
The pinned Lean is 4.32.0, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35.
LEAN_PATH is `$W/r33/out:$W/x3/map4-old/out:$W/x3/l187-carried4:$L/base_ref`.
r6 SOURCE_COMMIT remains 8a493a87b55966aa2bcc16ec0348d874dbd14f15, as in 2a.
The mandatory slot wrapper creates its receipts under W/receipts; every task
source/object/launch write on the host was under W/r33. No multi-gigabyte write
occurred. No full manifest replay or unchanged full regression was run.

### Every attempt, including failed elaborations

Axioms shown in failed compiler outputs can include sorryAx from Lean's error
recovery; those outputs are retained failure evidence and are not accepted
proofs. The final successful audit prints every new named declaration and its
axioms: only propext, Classical.choice, Quot.sound (or a subset/none).

| Attempt | Target | Source SHA-256 | Exit | Wall | Peak RSS kB | Swap | Cgroup peak bytes | Memory events |
|---|---|---|---:|---|---:|---:|---:|---|
| R33-2b-acceptance-1 | AspisR33Acceptance | `89902b1291a7e2c19da2d7d00aa5a4f5f45ed051383dda2083317359529de141` | 0 | 0:04.37 | 4180860 | 0 | 441425920 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-audit-1 | AspisR33Phase2BAudit | `3bf89ac053742766b81d21bb087cf817f71835d5f3a9b961b78f2c7245bf515c` | 1 | 0:03.96 | 4164544 | 0 | 443207680 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-audit-2 | AspisR33Phase2BAudit | `04d4f10d2ed5b99207c37bf8bb9b311e815d3a3b59b1d60f9e782ec6ecdad7af` | 0 | 0:03.15 | 4173556 | 0 | 449957888 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-checked-1 | AspisR33CheckedAcceptance | `56c7b6d17605130fff6f410417b67b6e24d14b794d32d5fa16ce6dfc0f3fab7c` | 0 | 0:03.97 | 4197736 | 0 | 458051584 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-checked-2 | AspisR33CheckedAcceptance | `5d8ba5dad3942056fa4c08715c8a9739caefde6a060726c98710015982586c38` | 1 | 0:04.94 | 4181720 | 0 | 457101312 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-checked-3 | AspisR33CheckedAcceptance | `571f5e631a4f9b4fed780d79d21fcccbdb556bce87029f128eb0e4d4498b3e19` | 1 | 0:05.47 | 4162696 | 0 | 419749888 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-checked-4 | AspisR33CheckedAcceptance | `d28945713926637ce57bf5df09d898d9255248398025b5e775033685e7dd9096` | 0 | 0:04.51 | 4184072 | 0 | 430731264 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-checks-1 | AspisR33Checks | `ffb9b6d0acef8dc776e99446421930d0b4af11d507a30f54c547e218639c754e` | 1 | 0:17.66 | 4188672 | 0 | 456536064 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-checks-2 | AspisR33Checks | `2b68bb41f3be0d50586933209b4006144552d3c0f229e33a534efa7b6409ba08` | 0 | 0:17.59 | 4211012 | 0 | 467148800 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-decision-1 | AspisR33Decision | `6346aedda91b11efac7ef50234a61202deb1ad1d3112cc0b25e4462b47e4a967` | 0 | 0:10.96 | 4199104 | 0 | 462745600 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-execution-1 | AspisR33Execution | `0d8959a8573b93d844d304a54099240a4eaf22813762bc655f4b634b73d92720` | 1 | 0:03.50 | 4170604 | 0 | 437514240 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-execution-2 | AspisR33Execution | `aa1c42b1eb60b32b1a5b3a2b56f1a9b68af36a995f198d9dd62a494769256a64` | 0 | 0:05.99 | 4175400 | 0 | 424833024 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-execution-3 | AspisR33Execution | `0d85b49287656a79b408d155ecf6b94379443216621b1b012d678815fd268837` | 0 | 0:04.67 | 4190852 | 0 | 449593344 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-experiment-1 | AspisR33Experiment | `68271c422d4c60a100f5bc0744034b5574ffefeecdf19cea0771a7a9e37f6581` | 1 | 0:51.78 | 4170884 | 0 | 439492608 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-experiment-2 | AspisR33Experiment | `0f56a7c5160ba383627d215a260f0856c4c4cebd6304e5ff121e80af20083c23` | 1 | 0:05.94 | 4174568 | 0 | 452358144 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-experiment-3 | AspisR33Experiment | `fff6ee532a943904a56b1478aa58ba800b28683365d9781e8aebb39d01ec98c4` | 1 | 0:05.95 | 4172620 | 0 | 447746048 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-experiment-4 | AspisR33Experiment | `47b78ca8d2d34707956fe5911d62adc40225c2e3d95903c74e6a1cbcd1fa9f27` | 0 | 0:07.69 | 4192148 | 0 | 454111232 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-ignored-1 | AspisR33IgnoredSlot | `a2f9d312861b324d84da544b7a83a4bf3d8cd16097ed2330a3f3440f4bd2a49c` | 1 | 0:29.53 | 4171916 | 0 | 450162688 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-ignored-2 | AspisR33IgnoredSlot | `0be535a07ca5f6169f385a744afd9e8649e8c8424513b42a49406335c1e8c352` | 1 | 0:03.08 | 4172944 | 0 | 443932672 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-ignored-3 | AspisR33IgnoredSlot | `23e368460050f41d3040bf2f4699903eba7ad12f3fb689af00adb5caf3ced32f` | 0 | 0:03.81 | 4192776 | 0 | 461119488 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-run-1 | AspisR33Run | `59318e2975280af1667855673aafc9600915a22ad701d12b489b0098451801b5` | 1 | 0:48.56 | 4191120 | 0 | 466702336 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |
| R33-2b-run-2 | AspisR33Run | `2d5a5bb1cc3092aaac4cc16e7a0265051adbc2e1a0fae158479363389375d0bc` | 0 | 0:06.83 | 4207564 | 0 | 472756224 | low 0; high 0; max 0; oom 0; oom_kill 0; oom_group_kill 0 |

Peak observed RSS across all attempts: 4,211,012 kB. Every scope recorded zero swaps and zero memory events. No OOM, timeout kill or ten-minute no-target review point occurred.

Failure/replacement history: checks-1 needed the explicit AspisOneTx namespace;
execution-1 needed explicit if simplification, sampler projection equality and
a proved Program-bind associativity helper; experiment-1 needed explicit
namespaces and opaque transcript unification, experiment-2/3 supplied the query
namespace and explicit challenge witness; run-1 needed the stored verifier
argument, a projected extractor simplification and qualified typedRows_take;
ignored-1/2 needed explicit chain projection/congruence and view simplification;
checked-2/3 adjusted the stored annotated wrapper rewriting; audit-1 used an
unsupported pretty-print option, corrected to format.width. checked-1 and
execution-2 passed smaller versions; checked-4 and execution-3 added and checked
the remaining view/fibre and compiler evaluation interfaces. All changes were
local proof/elaboration corrections. No false needed fact or budget change was
encountered. Full diagnostics and hashes remain in the JSON receipt artifact.

### Final source hashes and direct-import provenance

| Module | Host source | SHA-256 |
|---|---|---|
| AspisOneTxChecks | `/home/dombarker/project-offloads/future-version-20261111/x3/chain4-trimmed/AspisOneTxChecks.lean` | `1f26406edc33660defb9785d500ec677726c73dfc2d8540209ff57dfcb2f04d2` |
| AspisOneTxDecision | `/home/dombarker/project-offloads/future-version-20261111/x3/chain4-trimmed/AspisOneTxDecision.lean` | `0390bca5c7ea73d4347392e0cee2fb0d78d4713200b965d9051b97a7f1eff5e6` |
| AspisR33Acceptance | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33Acceptance.lean` | `89902b1291a7e2c19da2d7d00aa5a4f5f45ed051383dda2083317359529de141` |
| AspisR33CheckedAcceptance | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33CheckedAcceptance.lean` | `d28945713926637ce57bf5df09d898d9255248398025b5e775033685e7dd9096` |
| AspisR33Checks | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33Checks.lean` | `2b68bb41f3be0d50586933209b4006144552d3c0f229e33a534efa7b6409ba08` |
| AspisR33Claims | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33Claims.lean` | `cc1daa52aa2a7ad079168c1508a88b98db33c5f6594028b3141da1e0b3ccb31c` |
| AspisR33Decision | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33Decision.lean` | `6346aedda91b11efac7ef50234a61202deb1ad1d3112cc0b25e4462b47e4a967` |
| AspisR33Execution | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33Execution.lean` | `0d85b49287656a79b408d155ecf6b94379443216621b1b012d678815fd268837` |
| AspisR33Experiment | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33Experiment.lean` | `47b78ca8d2d34707956fe5911d62adc40225c2e3d95903c74e6a1cbcd1fa9f27` |
| AspisR33IgnoredSlot | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33IgnoredSlot.lean` | `23e368460050f41d3040bf2f4699903eba7ad12f3fb689af00adb5caf3ced32f` |
| AspisR33Protocol | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33Protocol.lean` | `e657bc5a703e370180fa323e98e3362eee883a4692d83a86081386721f3ac315` |
| AspisR33Reader | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33Reader.lean` | `a62c7a155edb2a4896854f79fa01e1c06b7105d4bbdc9a7661bf1651990137f7` |
| AspisR33Run | `/home/dombarker/project-offloads/future-version-20261111/r33/src/AspisR33Run.lean` | `2d5a5bb1cc3092aaac4cc16e7a0265051adbc2e1a0fae158479363389375d0bc` |
| AspisRec40CallBudget | `/home/dombarker/project-offloads/future-version-20261111/x3/chain4-trimmed/AspisRec40CallBudget.lean` | `ec324a479209efb443b6a7f123c3eb74463adc7e9ae629f00932ffbc312d8340` |
| OraclePortActualAcceptanceC6 | `/home/dombarker/project-offloads/future-version-20261111/x3/trimmed4/OraclePortActualAcceptanceC6.lean` | `ba82d4cd7d0fb86a064b19690b3dbc0f0d4fed7d71db80908a60541ea171c34a` |
| OraclePortReachedRootsC6 | `/home/dombarker/project-offloads/future-version-20261111/x3/trimmed4/OraclePortReachedRootsC6.lean` | `38152e83a0646387eb198f3c3485ce5e03f6ef3f0a96c9259f2ba61daf45b5c2` |
| OraclePortStoredReductionC7 | `/home/dombarker/project-offloads/future-version-20261111/x3/trimmed4/OraclePortStoredReductionC7.lean` | `a6b48745643b6436e6eab898d673fa2f66819411b4cb6f6684ed61d9f2c976b2` |
| OracleProgramReplay | `/home/dombarker/project-offloads/codex-cx-replay-l187-20261109/src/OracleProgramReplay.lean` | `cccb453c0f881505f44644e361e456541a182b66810a3329ac707fab27c14a0b` |
| RawRecordedPublicSpendExtractorCompletenessBin | `/home/dombarker/project-offloads/codex-cx-replay-l187-20261109/src/RawRecordedPublicSpendExtractorCompletenessBin.lean` | `78fd866ed02421980c1ee8936bea6d32432bf66fb0f1a237a4a5103e8c96122a` |

## Before/after statement table

OLD means the unchanged original definition environment. NEW means the new
AspisR33 definitions, including expansion under recorded/compiled/rows/checks
abbreviations. Equal printed carriers do not assert experiment identity. No
existing Lean source changed. Every new named definition/theorem is listed,
including copied generic helper statements; complete exact source contracts
follow in the numbered inventory, and complete elaborated NEW types with all
section/implicit parameters and #print axioms follow in the audit appendix.
For fresh helpers there is no OLD constant. This is not premise removal from
an OLD security theorem. Broad decoder/first-read classifier definitions were
not modified or filtered by the derived pair.

| ID; NEW source | OLD contract | NEW contract / logical classification |
|---|---|---|
| 1; [AspisR33Decision:20](lean/AspisR33Decision.lean#L20) | `AspisOneTx.FinalPart`; exact before B1 below | `AspisR33.FinalPartR33`; exact after A1 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 2; [AspisR33Decision:39](lean/AspisR33Decision.lean#L39) | `AspisOneTx.verifyS`; exact before B2 below | `AspisR33.verifySR33`; exact after A2 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 3; [AspisR33Decision:50](lean/AspisR33Decision.lean#L50) | `AspisOneTx.verifyS_accepted`; exact before B3 below | `AspisR33.verifySR33_accepted`; exact after A3 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 4; [AspisR33Decision:68](lean/AspisR33Decision.lean#L68) | `AspisOneTx.arithmeticS`; exact before B4 below | `AspisR33.arithmeticSR33`; exact after A4 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 5; [AspisR33Decision:74](lean/AspisR33Decision.lean#L74) | `AspisOneTx.dV_aspis`; exact before B5 below | `AspisR33.dV_aspisR33`; exact after A5 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 6; [AspisR33Decision:83](lean/AspisR33Decision.lean#L83) | `AspisOneTx.accepted_detailsS`; exact before B6 below | `AspisR33.accepted_detailsSR33`; exact after A6 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 7; [AspisR33Decision:106](lean/AspisR33Decision.lean#L106) | `AspisOneTx.decision_budgetS`; exact before B7 below | `AspisR33.decision_budgetSR33`; exact after A7 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 8; [AspisR33Decision:119](lean/AspisR33Decision.lean#L119) | `AspisOneTx.decision_budget_r1`; exact before B8 below | `AspisR33.decision_budget_r1R33`; exact after A8 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 9; [AspisR33Decision:124](lean/AspisR33Decision.lean#L124) | None (new local helper/interface) | `AspisR33.FinalPartR33.toOld`; exact after A9 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 10; [AspisR33Decision:132](lean/AspisR33Decision.lean#L132) | `AspisAcceptance.AspisChecks`; exact before B10 below | `AspisR33.AspisChecksR33`; exact after A10 below. Strengthens row-33 acceptance with literal message equality; retains six rounds, all other arithmetic and the 975 bound. Does not prove source refinement. |
| 11; [AspisR33Checks:28](lean/AspisR33Checks.lean#L28) | `AspisOneTx.SelChecks`; exact before B11 below | `AspisR33.Checks.SelChecks`; exact after A11 below. NEW derived-message selected checks / canonical AspisChecksR33, with the same authentication, observation and clean-log premises. No first-read follow or probability bound. |
| 12; [AspisR33Checks:55](lean/AspisR33Checks.lean#L55) | `AspisOneTx.ofTypedS`; exact before B12 below | `AspisR33.Checks.ofTypedS`; exact after A12 below. NEW derived-message selected checks / canonical AspisChecksR33, with the same authentication, observation and clean-log premises. No first-read follow or probability bound. |
| 13; [AspisR33Checks:88](lean/AspisR33Checks.lean#L88) | `AspisOneTx.f_ww`; exact before B13 below | `AspisR33.Checks.f_ww`; exact after A13 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 14; [AspisR33Checks:89](lean/AspisR33Checks.lean#L89) | `AspisOneTx.p0_ww`; exact before B14 below | `AspisR33.Checks.p0_ww`; exact after A14 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 15; [AspisR33Checks:90](lean/AspisR33Checks.lean#L90) | `AspisOneTx.p1_ww`; exact before B15 below | `AspisR33.Checks.p1_ww`; exact after A15 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 16; [AspisR33Checks:91](lean/AspisR33Checks.lean#L91) | `AspisOneTx.alpha0_ww`; exact before B16 below | `AspisR33.Checks.alpha0_ww`; exact after A16 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 17; [AspisR33Checks:92](lean/AspisR33Checks.lean#L92) | `AspisOneTx.alpha1_ww`; exact before B17 below | `AspisR33.Checks.alpha1_ww`; exact after A17 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 18; [AspisR33Checks:93](lean/AspisR33Checks.lean#L93) | `AspisOneTx.Y_ww`; exact before B18 below | `AspisR33.Checks.Y_ww`; exact after A18 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 19; [AspisR33Checks:94](lean/AspisR33Checks.lean#L94) | `AspisOneTx.c0_ww`; exact before B19 below | `AspisR33.Checks.c0_ww`; exact after A19 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 20; [AspisR33Checks:95](lean/AspisR33Checks.lean#L95) | `AspisOneTx.gamma_ww`; exact before B20 below | `AspisR33.Checks.gamma_ww`; exact after A20 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 21; [AspisR33Checks:96](lean/AspisR33Checks.lean#L96) | `AspisOneTx.kappa_ww`; exact before B21 below | `AspisR33.Checks.kappa_ww`; exact after A21 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 22; [AspisR33Checks:97](lean/AspisR33Checks.lean#L97) | `AspisOneTx.F_ww`; exact before B22 below | `AspisR33.Checks.F_ww`; exact after A22 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 23; [AspisR33Checks:98](lean/AspisR33Checks.lean#L98) | `AspisOneTx.F0_ww`; exact before B23 below | `AspisR33.Checks.F0_ww`; exact after A23 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 24; [AspisR33Checks:100](lean/AspisR33Checks.lean#L100) | `AspisOneTx.observe_second`; exact before B24 below | `AspisR33.Checks.observe_second`; exact after A24 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 25; [AspisR33Checks:104](lean/AspisR33Checks.lean#L104) | `AspisOneTx.bnd_ww`; exact before B25 below | `AspisR33.Checks.bnd_ww`; exact after A25 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 26; [AspisR33Checks:108](lean/AspisR33Checks.lean#L108) | `AspisOneTx.fin_ww`; exact before B26 below | `AspisR33.Checks.fin_ww`; exact after A26 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 27; [AspisR33Checks:116](lean/AspisR33Checks.lean#L116) | `AspisOneTx.values_ww`; exact before B27 below | `AspisR33.Checks.values_ww`; exact after A27 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 28; [AspisR33Checks:128](lean/AspisR33Checks.lean#L128) | `AspisOneTx.firstBatch_congr`; exact before B28 below | `AspisR33.Checks.firstBatch_congr`; exact after A28 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 29; [AspisR33Checks:137](lean/AspisR33Checks.lean#L137) | `AspisOneTx.firstBatch_ww`; exact before B29 below | `AspisR33.Checks.firstBatch_ww`; exact after A29 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 30; [AspisR33Checks:145](lean/AspisR33Checks.lean#L145) | `AspisOneTx.finalPart_ww`; exact before B30 below | `AspisR33.Checks.finalPart_ww`; exact after A30 below. NEW derived-message selected checks / canonical AspisChecksR33, with the same authentication, observation and clean-log premises. No first-read follow or probability bound. |
| 31; [AspisR33Checks:166](lean/AspisR33Checks.lean#L166) | `AspisOneTx.late_rows`; exact before B31 below | `AspisR33.Checks.late_rows`; exact after A31 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 32; [AspisR33Checks:184](lean/AspisR33Checks.lean#L184) | `AspisOneTx.transport_core`; exact before B32 below | `AspisR33.Checks.transport_core`; exact after A32 below. NEW derived-message selected checks / canonical AspisChecksR33, with the same authentication, observation and clean-log premises. No first-read follow or probability bound. |
| 33; [AspisR33Checks:216](lean/AspisR33Checks.lean#L216) | `AspisOneTx.transportS`; exact before B33 below | `AspisR33.Checks.transportS`; exact after A33 below. NEW derived-message selected checks / canonical AspisChecksR33, with the same authentication, observation and clean-log premises. No first-read follow or probability bound. |
| 34; [AspisR33Checks:236](lean/AspisR33Checks.lean#L236) | `AspisOneTx.toAspisChecks`; exact before B34 below | `AspisR33.Checks.toAspisChecks`; exact after A34 below. NEW derived-message selected checks / canonical AspisChecksR33, with the same authentication, observation and clean-log premises. No first-read follow or probability bound. |
| 35; [AspisR33Checks:269](lean/AspisR33Checks.lean#L269) | `AspisOneTx.typedRows_take`; exact before B35 below | `AspisR33.Checks.typedRows_take`; exact after A35 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 36; [AspisR33Checks:280](lean/AspisR33Checks.lean#L280) | `AspisOneTx.accepted_checks_aspis`; exact before B36 below | `AspisR33.Checks.accepted_checks_aspis`; exact after A36 below. NEW derived-message selected checks / canonical AspisChecksR33, with the same authentication, observation and clean-log premises. No first-read follow or probability bound. |
| 37; [AspisR33Checks:385](lean/AspisR33Checks.lean#L385) | `AspisOneTx.admitS`; exact before B37 below | `AspisR33.Checks.admitS`; exact after A37 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 38; [AspisR33Checks:388](lean/AspisR33Checks.lean#L388) | `AspisOneTx.admitted_aspis`; exact before B38 below | `AspisR33.Checks.admitted_aspis`; exact after A38 below. NEW derived-message selected checks / canonical AspisChecksR33, with the same authentication, observation and clean-log premises. No first-read follow or probability bound. |
| 39; [AspisR33Checks:393](lean/AspisR33Checks.lean#L393) | `AspisOneTx.accepted_guardS`; exact before B39 below | `AspisR33.Checks.accepted_guardS`; exact after A39 below. Same generic scalar/reader/admission statement under a new namespace; no extra execution or security conclusion. |
| 40; [AspisR33Execution:17](lean/AspisR33Execution.lean#L17) | `AspisRec40.Decision.pr`; exact before B40 below | `AspisR33.pr`; exact after A40 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 41; [AspisR33Execution:21](lean/AspisR33Execution.lean#L21) | None (new local helper/interface) | `AspisR33.enrich_derived`; exact after A41 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 42; [AspisR33Execution:26](lean/AspisR33Execution.lean#L26) | None (new local helper/interface) | `AspisR33.message_enrich`; exact after A42 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 43; [AspisR33Execution:34](lean/AspisR33Execution.lean#L34) | None (new local helper/interface) | `AspisR33.transcript_enrich`; exact after A43 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 44; [AspisR33Execution:48](lean/AspisR33Execution.lean#L48) | None (new local helper/interface) | `AspisR33.transcript_ignore33`; exact after A44 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 45; [AspisR33Execution:56](lean/AspisR33Execution.lean#L56) | None (new local helper/interface) | `AspisR33.transcript_index`; exact after A45 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 46; [AspisR33Execution:78](lean/AspisR33Execution.lean#L78) | `AspisRows40.Starts.verifier`; exact before B46 below | `AspisR33.Starts.verifier`; exact after A46 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 47; [AspisR33Execution:85](lean/AspisR33Execution.lean#L85) | None (new local helper/interface) | `AspisR33.program_bind_assoc`; exact after A47 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 48; [AspisR33Execution:98](lean/AspisR33Execution.lean#L98) | `AspisRec40.Decision.verifier`; exact before B48 below | `AspisR33.Decision.verifier`; exact after A48 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 49; [AspisR33Execution:104](lean/AspisR33Execution.lean#L104) | `AspisRec40.Decision.verifier_eval`; exact before B49 below | `AspisR33.Decision.verifier_eval`; exact after A49 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 50; [AspisR33Execution:118](lean/AspisR33Execution.lean#L118) | None (new local helper/interface) | `AspisR33.Decision.rows_terminal_enrich`; exact after A50 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 51; [AspisR33Execution:140](lean/AspisR33Execution.lean#L140) | `AspisRec40.Decision.verifier_eq`; exact before B51 below | `AspisR33.Decision.verifier_enrich`; exact after A51 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 52; [AspisR33Execution:146](lean/AspisR33Execution.lean#L146) | None (new local helper/interface) | `AspisR33.Decision.verifier_ignore33`; exact after A52 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 53; [AspisR33Execution:153](lean/AspisR33Execution.lean#L153) | `AspisRec40.Decision.original`; exact before B53 below | `AspisR33.Decision.original`; exact after A53 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 54; [AspisR33Execution:157](lean/AspisR33Execution.lean#L157) | `AspisRec40.Decision.compiled`; exact before B54 below | `AspisR33.Decision.compiled`; exact after A54 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 55; [AspisR33Execution:163](lean/AspisR33Execution.lean#L163) | `AspisRec40.Decision.annotated`; exact before B55 below | `AspisR33.Decision.annotated`; exact after A55 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 56; [AspisR33Execution:168](lean/AspisR33Execution.lean#L168) | `AspisRec40.Decision.recorded`; exact before B56 below | `AspisR33.Decision.recorded`; exact after A56 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 57; [AspisR33Execution:172](lean/AspisR33Execution.lean#L172) | `AspisRec40.Decision.eval_compiled`; exact before B57 below | `AspisR33.Decision.eval_compiled`; exact after A57 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 58; [AspisR33Execution:182](lean/AspisR33Execution.lean#L182) | `AspisRec40.Decision.compiled_experiment_eval`; exact before B58 below | `AspisR33.Decision.compiled_experiment_eval`; exact after A58 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 59; [AspisR33Execution:204](lean/AspisR33Execution.lean#L204) | `AspisRec40.Compiler.compiled`; exact before B59 below | `AspisR33.Compiler.compiled`; exact after A59 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 60; [AspisR33Execution:210](lean/AspisR33Execution.lean#L210) | `AspisRec40.Compiler.eval_compiled`; exact before B60 below | `AspisR33.Compiler.eval_compiled`; exact after A60 below. New causal execution/recording instance with explicit stored bytes. Program/transcript law only; no weighted or probabilistic transport. |
| 61; [AspisR33Experiment:17](lean/AspisR33Experiment.lean#L17) | `AspisRec40.HitMass.verifier`; exact before B61 below | `AspisR33.HitMass.verifier`; exact after A61 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 62; [AspisR33Experiment:21](lean/AspisR33Experiment.lean#L21) | `AspisRec40.HitMass.original`; exact before B62 below | `AspisR33.HitMass.original`; exact after A62 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 63; [AspisR33Experiment:25](lean/AspisR33Experiment.lean#L25) | `AspisRec40.HitMass.compiled`; exact before B63 below | `AspisR33.HitMass.compiled`; exact after A63 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 64; [AspisR33Experiment:31](lean/AspisR33Experiment.lean#L31) | `AspisRec40.HitMass.recorded`; exact before B64 below | `AspisR33.HitMass.recorded`; exact after A64 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 65; [AspisR33Experiment:36](lean/AspisR33Experiment.lean#L36) | `AspisRec40.HitMass.annotated`; exact before B65 below | `AspisR33.HitMass.annotated`; exact after A65 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 66; [AspisR33Experiment:40](lean/AspisR33Experiment.lean#L40) | `AspisRec40.HitMass.projected`; exact before B66 below | `AspisR33.HitMass.projected`; exact after A66 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 67; [AspisR33Experiment:44](lean/AspisR33Experiment.lean#L44) | `AspisRec40.HitMass.original_eval`; exact before B67 below | `AspisR33.HitMass.original_eval`; exact after A67 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 68; [AspisR33Experiment:51](lean/AspisR33Experiment.lean#L51) | `AspisRec40.HitMass.compiled_eval`; exact before B68 below | `AspisR33.HitMass.compiled_eval`; exact after A68 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 69; [AspisR33Experiment:60](lean/AspisR33Experiment.lean#L60) | `AspisRec40.HitMass.projected_trace`; exact before B69 below | `AspisR33.HitMass.projected_trace`; exact after A69 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 70; [AspisR33Experiment:69](lean/AspisR33Experiment.lean#L69) | None (new local helper/interface) | `AspisR33.HitMass.verifier_enrich`; exact after A70 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 71; [AspisR33Experiment:74](lean/AspisR33Experiment.lean#L74) | None (new local helper/interface) | `AspisR33.HitMass.recorded_eval`; exact after A71 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 72; [AspisR33Experiment:88](lean/AspisR33Experiment.lean#L88) | None (new local helper/interface) | `AspisR33.HitMass.first_reads`; exact after A72 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 73; [AspisR33Experiment:107](lean/AspisR33Experiment.lean#L107) | `AspisFailureBound.exp`; exact before B73 below | `AspisR33.exp`; exact after A73 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 74; [AspisR33Experiment:110](lean/AspisR33Experiment.lean#L110) | `AspisRec40.CallBudgetAspis.verifier_issued`; exact before B74 below | `AspisR33.verifier_issued`; exact after A74 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 75; [AspisR33Experiment:116](lean/AspisR33Experiment.lean#L116) | None (new local helper/interface) | `AspisR33.original_length`; exact after A75 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 76; [AspisR33Experiment:123](lean/AspisR33Experiment.lean#L123) | `AspisRec40.CallBudgetAspis.projected_first_reads`; exact before B76 below | `AspisR33.projected_first_reads`; exact after A76 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 77; [AspisR33Experiment:136](lean/AspisR33Experiment.lean#L136) | None (new local helper/interface) | `AspisR33.fallback_rejectsR33`; exact after A77 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 78; [AspisR33Experiment:151](lean/AspisR33Experiment.lean#L151) | None (new local helper/interface) | `AspisR33.accepted_derived33`; exact after A78 below. NEW stored causal experiment or its all-input law. Numeric bounds unchanged. No bound on hit or failure probability. |
| 79; [AspisR33Run:24](lean/AspisR33Run.lean#L24) | `AspisOneTx.Run.input`; exact before B79 below | `AspisR33.Run.input`; exact after A79 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 80; [AspisR33Run:25](lean/AspisR33Run.lean#L25) | `AspisOneTx.Run.reached40`; exact before B80 below | `AspisR33.Run.reached40`; exact after A80 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 81; [AspisR33Run:28](lean/AspisR33Run.lean#L28) | `AspisOneTx.Run.terminal40`; exact before B81 below | `AspisR33.Run.terminal40`; exact after A81 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 82; [AspisR33Run:29](lean/AspisR33Run.lean#L29) | `AspisOneTx.Run.run40`; exact before B82 below | `AspisR33.Run.run40`; exact after A82 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 83; [AspisR33Run:35](lean/AspisR33Run.lean#L35) | `AspisOneTx.Run.reached_take33`; exact before B83 below | `AspisR33.Run.reached_take33`; exact after A83 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 84; [AspisR33Run:45](lean/AspisR33Run.lean#L45) | `AspisOneTx.Run.accepted40`; exact before B84 below | `AspisR33.Run.accepted40`; exact after A84 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 85; [AspisR33Run:55](lean/AspisR33Run.lean#L55) | `AspisOneTx.Run.decision_read40`; exact before B85 below | `AspisR33.Run.decision_read40`; exact after A85 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 86; [AspisR33Run:67](lean/AspisR33Run.lean#L67) | `AspisOneTx.Run.slots_read40`; exact before B86 below | `AspisR33.Run.slots_read40`; exact after A86 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 87; [AspisR33Run:82](lean/AspisR33Run.lean#L82) | `AspisOneTx.Run.consistent40`; exact before B87 below | `AspisR33.Run.consistent40`; exact after A87 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 88; [AspisR33Run:86](lean/AspisR33Run.lean#L86) | `AspisOneTx.Run.distinct_bound40`; exact before B88 below | `AspisR33.Run.distinct_bound40`; exact after A88 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 89; [AspisR33Run:104](lean/AspisR33Run.lean#L104) | `AspisOneTx.Run.chain_reads40`; exact before B89 below | `AspisR33.Run.chain_reads40`; exact after A89 below. R1 comparison restricted to j<33 / n≤33 / row<33, respectively; weakening of comparison range, now in NEW run. Sufficient for roots 0,2,30; no final-row follow claim. |
| 90; [AspisR33Run:128](lean/AspisR33Run.lean#L128) | `AspisOneTx.Run.transcript_eq_of_chains`; exact before B90 below | `AspisR33.Run.transcript_eq_of_chains`; exact after A90 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 91; [AspisR33Run:152](lean/AspisR33Run.lean#L152) | `AspisOneTx.Run.view_run40`; exact before B91 below | `AspisR33.Run.view_run40`; exact after A91 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 92; [AspisR33Run:158](lean/AspisR33Run.lean#L158) | `AspisOneTx.Run.frame_eq40`; exact before B92 below | `AspisR33.Run.frame_eq40`; exact after A92 below. R1 comparison restricted to j<33 / n≤33 / row<33, respectively; weakening of comparison range, now in NEW run. Sufficient for roots 0,2,30; no final-row follow claim. |
| 93; [AspisR33Run:168](lean/AspisR33Run.lean#L168) | `AspisOneTx.Run.firstCell_mem40`; exact before B93 below | `AspisR33.Run.firstCell_mem40`; exact after A93 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 94; [AspisR33Run:184](lean/AspisR33Run.lean#L184) | `AspisOneTx.Run.frame_read40`; exact before B94 below | `AspisR33.Run.frame_read40`; exact after A94 below. R1 comparison restricted to j<33 / n≤33 / row<33, respectively; weakening of comparison range, now in NEW run. Sufficient for roots 0,2,30; no final-row follow claim. |
| 95; [AspisR33Run:214](lean/AspisR33Run.lean#L214) | `AspisOneTx.Run.frames40`; exact before B95 below | `AspisR33.Run.frames40`; exact after A95 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 96; [AspisR33Run:217](lean/AspisR33Run.lean#L217) | `AspisOneTx.Run.targets40`; exact before B96 below | `AspisR33.Run.targets40`; exact after A96 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 97; [AspisR33Run:298](lean/AspisR33Run.lean#L298) | `AspisOneTx.Run.maps_eq_builder40`; exact before B97 below | `AspisR33.Run.maps_eq_builder40`; exact after A97 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 98; [AspisR33Run:322](lean/AspisR33Run.lean#L322) | `AspisOneTx.Run.accepted_checks40`; exact before B98 below | `AspisR33.Run.accepted_checks40`; exact after A98 below. NEW actual-run containing-log, root and checks instance. Retains budget and collision/authentication premises; does not discharge final-row follow. |
| 99; [AspisR33CheckedAcceptance:24](lean/AspisR33CheckedAcceptance.lean#L24) | `AspisOneTx.Checked.output40`; exact before B99 below | `AspisR33.Checked.output40`; exact after A99 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 100; [AspisR33CheckedAcceptance:26](lean/AspisR33CheckedAcceptance.lean#L26) | `AspisOneTx.Checked.rows40`; exact before B100 below | `AspisR33.Checked.rows40`; exact after A100 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 101; [AspisR33CheckedAcceptance:32](lean/AspisR33CheckedAcceptance.lean#L32) | `AspisOneTx.Checked.verifier_enrich40`; exact before B101 below | `AspisR33.Checked.verifier_enrich40`; exact after A101 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 102; [AspisR33CheckedAcceptance:36](lean/AspisR33CheckedAcceptance.lean#L36) | `AspisOneTx.Checked.recorded_eval40`; exact before B102 below | `AspisR33.Checked.recorded_eval40`; exact after A102 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 103; [AspisR33CheckedAcceptance:50](lean/AspisR33CheckedAcceptance.lean#L50) | `AspisOneTx.Checked.original_view40`; exact before B103 below | `AspisR33.Checked.original_view40`; exact after A103 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 104; [AspisR33CheckedAcceptance:58](lean/AspisR33CheckedAcceptance.lean#L58) | `AspisOneTx.Checked.recorded_view40`; exact before B104 below | `AspisR33.Checked.recorded_view40`; exact after A104 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 105; [AspisR33CheckedAcceptance:71](lean/AspisR33CheckedAcceptance.lean#L71) | `AspisOneTx.Checked.original_fixed40`; exact before B105 below | `AspisR33.Checked.original_fixed40`; exact after A105 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 106; [AspisR33CheckedAcceptance:78](lean/AspisR33CheckedAcceptance.lean#L78) | `AspisOneTx.Checked.annotated_fixed40`; exact before B106 below | `AspisR33.Checked.annotated_fixed40`; exact after A106 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 107; [AspisR33CheckedAcceptance:87](lean/AspisR33CheckedAcceptance.lean#L87) | `AspisOneTx.Checked.message_idem`; exact before B107 below | `AspisR33.Checked.message_idem`; exact after A107 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 108; [AspisR33CheckedAcceptance:92](lean/AspisR33CheckedAcceptance.lean#L92) | `AspisOneTx.Checked.canonical_valid40`; exact before B108 below | `AspisR33.Checked.canonical_valid40`; exact after A108 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 109; [AspisR33CheckedAcceptance:108](lean/AspisR33CheckedAcceptance.lean#L108) | `AspisOneTx.Checked.restore_canon_late`; exact before B109 below | `AspisR33.Checked.restore_canon_late`; exact after A109 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 110; [AspisR33CheckedAcceptance:117](lean/AspisR33CheckedAcceptance.lean#L117) | `AspisOneTx.Checked.rows_gen`; exact before B110 below | `AspisR33.Checked.rows_gen`; exact after A110 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 111; [AspisR33CheckedAcceptance:133](lean/AspisR33CheckedAcceptance.lean#L133) | `AspisOneTx.Checked.ok_gen`; exact before B111 below | `AspisR33.Checked.ok_gen`; exact after A111 below. NEW causal rows; explicit stored argument; submitted late shape starts at 34. Internal 33 is unconditionally payload. Different execution theorem with weaker submitted validity. |
| 112; [AspisR33CheckedAcceptance:160](lean/AspisR33CheckedAcceptance.lean#L160) | `AspisOneTx.Checked.rows_eq40`; exact before B112 below | `AspisR33.Checked.rows_eq40`; exact after A112 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 113; [AspisR33CheckedAcceptance:185](lean/AspisR33CheckedAcceptance.lean#L185) | `AspisOneTx.Checked.output_statement40`; exact before B113 below | `AspisR33.Checked.output_statement40`; exact after A113 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 114; [AspisR33CheckedAcceptance:197](lean/AspisR33CheckedAcceptance.lean#L197) | `AspisOneTx.Checked.accepted_checks_canon40`; exact before B114 below | `AspisR33.Checked.accepted_checks_canon40`; exact after A114 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 115; [AspisR33CheckedAcceptance:215](lean/AspisR33CheckedAcceptance.lean#L215) | `AspisOneTx.Checked.CheckedAcceptanceC4_40`; exact before B115 below | `AspisR33.Checked.CheckedAcceptanceC4_40`; exact after A115 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 116; [AspisR33CheckedAcceptance:221](lean/AspisR33CheckedAcceptance.lean#L221) | `AspisOneTx.Checked.original_clean40`; exact before B116 below | `AspisR33.Checked.original_clean40`; exact after A116 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 117; [AspisR33CheckedAcceptance:234](lean/AspisR33CheckedAcceptance.lean#L234) | `AspisOneTx.Checked.checked_acceptance40`; exact before B117 below | `AspisR33.Checked.checked_acceptance40`; exact after A117 below. NEW canonical recorded-run acceptance/checks law. No added security premise; no classifier or final-follow closure. |
| 118; [AspisR33CheckedAcceptance:243](lean/AspisR33CheckedAcceptance.lean#L243) | `AspisRec40.CleanStatement.compiledRows40`; exact before B118 below | `AspisR33.Checked.compiledRows40`; exact after A118 below. NEW clean acceptance interface explicitly threads s; collision size Q+1111 unchanged. No CleanAcceptedModel/no-hit or FailureBound join. |
| 119; [AspisR33CheckedAcceptance:250](lean/AspisR33CheckedAcceptance.lean#L250) | `AspisRec40.CleanStatement.CheckedAcceptance40`; exact before B119 below | `AspisR33.Checked.CheckedAcceptance40`; exact after A119 below. NEW clean acceptance interface explicitly threads s; collision size Q+1111 unchanged. No CleanAcceptedModel/no-hit or FailureBound join. |
| 120; [AspisR33CheckedAcceptance:258](lean/AspisR33CheckedAcceptance.lean#L258) | `AspisOneTx.Checked.fibre_checks40`; exact before B120 below | `AspisR33.Checked.fibre_checks40`; exact after A120 below. NEW clean acceptance interface explicitly threads s; collision size Q+1111 unchanged. No CleanAcceptedModel/no-hit or FailureBound join. |
| 121; [AspisR33IgnoredSlot:20](lean/AspisR33IgnoredSlot.lean#L20) | None (new local helper/interface) | `AspisR33.SameInput33`; exact after A121 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 122; [AspisR33IgnoredSlot:23](lean/AspisR33IgnoredSlot.lean#L23) | None (new local helper/interface) | `AspisR33.SameView33`; exact after A122 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 123; [AspisR33IgnoredSlot:27](lean/AspisR33IgnoredSlot.lean#L27) | None (new local helper/interface) | `AspisR33.r1_chain_ignore33`; exact after A123 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 124; [AspisR33IgnoredSlot:43](lean/AspisR33IgnoredSlot.lean#L43) | None (new local helper/interface) | `AspisR33.builder_congr`; exact after A124 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 125; [AspisR33IgnoredSlot:54](lean/AspisR33IgnoredSlot.lean#L54) | None (new local helper/interface) | `AspisR33.extractor_words_congr`; exact after A125 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 126; [AspisR33IgnoredSlot:73](lean/AspisR33IgnoredSlot.lean#L73) | None (new local helper/interface) | `AspisR33.extractor_input_congr`; exact after A126 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 127; [AspisR33IgnoredSlot:86](lean/AspisR33IgnoredSlot.lean#L86) | None (new local helper/interface) | `AspisR33.verifier_input_congr`; exact after A127 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 128; [AspisR33IgnoredSlot:94](lean/AspisR33IgnoredSlot.lean#L94) | None (new local helper/interface) | `AspisR33.original_ignore33`; exact after A128 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 129; [AspisR33IgnoredSlot:104](lean/AspisR33IgnoredSlot.lean#L104) | None (new local helper/interface) | `AspisR33.recorded_ignore33`; exact after A129 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 130; [AspisR33IgnoredSlot:128](lean/AspisR33IgnoredSlot.lean#L128) | None (new local helper/interface) | `AspisR33.exp_ignore33`; exact after A130 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 131; [AspisR33IgnoredSlot:140](lean/AspisR33IgnoredSlot.lean#L140) | None (new local helper/interface) | `AspisR33.exp_extractor_input_ignore33`; exact after A131 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 132; [AspisR33IgnoredSlot:151](lean/AspisR33IgnoredSlot.lean#L151) | None (new local helper/interface) | `AspisR33.replaceSlot33`; exact after A132 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 133; [AspisR33IgnoredSlot:154](lean/AspisR33IgnoredSlot.lean#L154) | None (new local helper/interface) | `AspisR33.exp_replaceSlot33`; exact after A133 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 134; [AspisR33IgnoredSlot:166](lean/AspisR33IgnoredSlot.lean#L166) | None (new local helper/interface) | `AspisR33.exp_replaceSlot33_extractor`; exact after A134 below. New all-view/relational or unconditional all-prover ignored-slot law. Preserves trace, acceptance and actual extractor arguments; full output proof may differ at 33. No restriction on oracle queries. |
| 135; [AspisR33Acceptance:19](lean/AspisR33Acceptance.lean#L19) | None (new local helper/interface) | `AspisR33.accepted_run_pair33`; exact after A135 below. NEW accepted-run own-parser pair and canonical decoder result. No source or security bound. |

## Complete source contracts

The Checks scalar helper headers in source notation use section parameters
`dd : MatchingSupport.Data EW`, `W : Fin 29 → InitialWord EW`,
`V : FinalWord EW`. The generic firstBatch_congr section additionally has
`{K E : Type} [Field K] [Field E] [Fintype E] [DecidableEq E]
[Algebra (ZMod AspisCircleGroupOrder.P) E]`.
The elaborated NEW audit below resolves these and all open-namespace names.
Definition bodies and all structure fields below are part of the contract.
These fields are conditions established by the acceptance chain, not assumed
protocol correctness facts. The scope/limits in each table row apply to its
complete contract, not merely its name.

### 1. AspisR33.FinalPartR33

B1, OLD `AspisOneTx.FinalPart`, AspisOneTxDecision.lean:95:

```lean
def FinalPart (rs : Rounds) (data : MatchingSupport.Data EW) (q : Fin 22 → Fin 262144)
    (rho : KQ) : Prop :=
  ∃ (m33 : LiteralTranscript.Message) (lamV : EW) (state33 : State) (claimS rhs2 : EW)
    (rounds : List (KQ × EW × EW)) (roundsLen : rounds.length = 6),
    rs[33]? = some (m33, (TranscriptView.Value.ordinary lamV, state33)) ∧
    decodePairS m33 = some (claimS, rhs2) ∧
    claimS = data.p1.eval data.alpha1 ∧
    rhs2 = rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values data q) ∧
    (∀ b (hb : b < 6), ∃ mb vb sb,
      rs[34 + b]? = some (mb, (TranscriptView.Value.ordinary vb, sb)) ∧
      decodePairS mb = some ((rounds[b]'(by rw [roundsLen]; exact hb)).2.1,
        (rounds[b]'(by rw [roundsLen]; exact hb)).2.2) ∧
      (rounds[b]'(by rw [roundsLen]; exact hb)).1 = SelectedChallengeMap.rhoOf vb) ∧
    FinalCheck LiteralOpeningView.eK rounds claimS rhs2 (SelectedChallengeMap.rhoOf lamV) rho data q
```

A1, NEW AspisR33Decision.lean:20:

```lean
def FinalPartR33 (rs : Rounds) (data : MatchingSupport.Data EW) (q : Fin 22 → Fin 262144)
    (rho : KQ) : Prop :=
  ∃ (m33 : LiteralTranscript.Message) (lamV : EW) (state33 : State) (claimS rhs2 : EW)
    (rounds : List (KQ × EW × EW)) (roundsLen : rounds.length = 6),
    rs[33]? = some (m33, (TranscriptView.Value.ordinary lamV, state33)) ∧
    m33 = claimsMessage claimS rhs2 ∧
    decodePairS m33 = some (claimS, rhs2) ∧
    claimS = data.p1.eval data.alpha1 ∧
    rhs2 = rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values data q) ∧
    (∀ b (hb : b < 6), ∃ mb vb sb,
      rs[34 + b]? = some (mb, (TranscriptView.Value.ordinary vb, sb)) ∧
      decodePairS mb = some ((rounds[b]'(by rw [roundsLen]; exact hb)).2.1,
        (rounds[b]'(by rw [roundsLen]; exact hb)).2.2) ∧
      (rounds[b]'(by rw [roundsLen]; exact hb)).1 = SelectedChallengeMap.rhoOf vb) ∧
    FinalCheck LiteralOpeningView.eK rounds claimS rhs2 (SelectedChallengeMap.rhoOf lamV) rho data q
```

### 2. AspisR33.verifySR33

B2, OLD `AspisOneTx.verifyS`, AspisOneTxDecision.lean:113:

```lean
def verifyS (rs : Rounds) (i : SourceInputs) : Bool :=
  match LiteralMatchingData.read (rs.take 33) with
  | none => false
  | some data => decide (
      data = i.data ∧
      Boundaries data ∧
      R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) data ∧
      ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
        FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) data q ∧
        FinalPart rs data q (SelectedChallengeMap.rhoOf i.rho))
```

A2, NEW AspisR33Decision.lean:39:

```lean
def verifySR33 (rs : Rounds) (i : SourceInputs) : Bool :=
  match LiteralMatchingData.read (rs.take 33) with
  | none => false
  | some data => decide (
      data = i.data ∧
      Boundaries data ∧
      R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) data ∧
      ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
        FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) data q ∧
        FinalPartR33 rs data q (SelectedChallengeMap.rhoOf i.rho))
```

### 3. AspisR33.verifySR33_accepted

B3, OLD `AspisOneTx.verifyS_accepted`, AspisOneTxDecision.lean:124:

```lean
theorem verifyS_accepted (rs : Rounds) (i : SourceInputs) (h : verifyS rs i = true) :
    LiteralMatchingData.read (rs.take 33) = some i.data ∧
    Boundaries i.data ∧
    R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data ∧
    ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
      FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) i.data q ∧
      FinalPart rs i.data q (SelectedChallengeMap.rhoOf i.rho)
```

A3, NEW AspisR33Decision.lean:50:

```lean
theorem verifySR33_accepted (rs : Rounds) (i : SourceInputs) (h : verifySR33 rs i = true) :
    LiteralMatchingData.read (rs.take 33) = some i.data ∧
    Boundaries i.data ∧
    R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data ∧
    ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
      FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) i.data q ∧
      FinalPartR33 rs i.data q (SelectedChallengeMap.rhoOf i.rho)
```

### 4. AspisR33.arithmeticSR33

B4, OLD `AspisOneTx.arithmeticS`, AspisOneTxDecision.lean:168:

```lean
def arithmeticS (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) : Bool :=
  match input p q (take33 tr) with
  | none => false
  | some i => verifyS (typedRows p q tr) i
```

A4, NEW AspisR33Decision.lean:68:

```lean
def arithmeticSR33 (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) : Bool :=
  match input p q (take33 tr) with
  | none => false
  | some i => verifySR33 (typedRows p q tr) i
```

### 5. AspisR33.dV_aspisR33

B5, OLD `AspisOneTx.dV_aspis`, AspisOneTxDecision.lean:174:

```lean
def dV_aspis : OraclePortStoredExperimentC4.Decision := fun stored tr _ =>
  if OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 then
    match parseReachedS stored tr, queries (take33 tr) with
    | some p, some q =>
        bind (verifyMergedAll p q) fun ok => .done (ok && arithmeticS p q tr)
    | _, _ => .done false
  else .done false
```

A5, NEW AspisR33Decision.lean:74:

```lean
def dV_aspisR33 : OraclePortStoredExperimentC4.Decision := fun stored tr _ =>
  if OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 then
    match parseReachedS stored tr, queries (take33 tr) with
    | some p, some q =>
        bind (verifyMergedAll p q) fun ok => .done (ok && arithmeticSR33 p q tr)
    | _, _ => .done false
  else .done false
```

### 6. AspisR33.accepted_detailsSR33

B6, OLD `AspisOneTx.accepted_detailsS`, AspisOneTxDecision.lean:183:

```lean
theorem accepted_detailsS (stored : Bytes) (tr : ErasedPrefix) (m : ErasedMessage)
    (H : Bytes → State) (ha : (eval H (dV_aspis stored tr m)).2 = true) :
    OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 ∧ ∃ p q i,
      parseReachedS stored tr = some p ∧ queries (take33 tr) = some q ∧
      (eval H (verifyMergedAll p q)).2 = true ∧
      input p q (take33 tr) = some i ∧ verifyS (typedRows p q tr) i = true
```

A6, NEW AspisR33Decision.lean:83:

```lean
theorem accepted_detailsSR33 (stored : Bytes) (tr : ErasedPrefix) (m : ErasedMessage)
    (H : Bytes → State) (ha : (eval H (dV_aspisR33 stored tr m)).2 = true) :
    OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 ∧ ∃ p q i,
      parseReachedS stored tr = some p ∧ queries (take33 tr) = some q ∧
      (eval H (verifyMergedAll p q)).2 = true ∧
      input p q (take33 tr) = some i ∧ verifySR33 (typedRows p q tr) i = true
```

### 7. AspisR33.decision_budgetSR33

B7, OLD `AspisOneTx.decision_budgetS`, AspisOneTxDecision.lean:206:

```lean
theorem decision_budgetS (stored : Bytes) (H : Bytes → State) (tr : ErasedPrefix) (m : ErasedMessage) :
    (eval H (dV_aspis stored tr m)).1.length ≤ 975
```

A7, NEW AspisR33Decision.lean:106:

```lean
theorem decision_budgetSR33 (stored : Bytes) (H : Bytes → State) (tr : ErasedPrefix) (m : ErasedMessage) :
    (eval H (dV_aspisR33 stored tr m)).1.length ≤ 975
```

### 8. AspisR33.decision_budget_r1R33

B8, OLD `AspisOneTx.decision_budget_r1`, AspisOneTxDecision.lean:219:

```lean
theorem decision_budget_r1 : OraclePortStoredExperimentC4.Budget dV_aspis
```

A8, NEW AspisR33Decision.lean:119:

```lean
theorem decision_budget_r1R33 : OraclePortStoredExperimentC4.Budget dV_aspisR33
```

### 9. AspisR33.FinalPartR33.toOld

B9: no OLD constant.

A9, NEW AspisR33Decision.lean:124:

```lean
theorem FinalPartR33.toOld {rs : Rounds} {data : MatchingSupport.Data EW}
    {q : Fin 22 → Fin 262144} {rho : KQ} (h : FinalPartR33 rs data q rho) :
    FinalPart rs data q rho
```

### 10. AspisR33.AspisChecksR33

B10, OLD `AspisAcceptance.AspisChecks`, AspisAcceptanceLink.lean:103:

```lean
structure AspisChecks (decodePair : Codec) (pub : LiteralTranscript.Public) (rs : Rounds) where
  len : rs.length = 40
  decoded : R0P.Public SemanticPublicWire.M31
  view : LiteralOpeningView.View
  data : MatchingSupport.Data EW
  publicParsed : SemanticPublicWire.parsePublic pub.pubBytes = some decoded
  matchingRead : LiteralMatchingData.read (rs.take 33) = some data
  openingRead : LiteralOpeningView.read (rs.take 33) = some view
  m31 : LiteralTranscript.Message
  queryBytes : List Nat
  state31 : State
  m32 : LiteralTranscript.Message
  rho : EW
  state32 : State
  entry31 : (rs.take 33)[31]? = some (m31,
    (TranscriptView.Value.queries (.ok queryBytes), state31))
  entry32 : (rs.take 33)[32]? = some (m32,
    (TranscriptView.Value.ordinary rho, state32))
  valid31 : LiteralTranscript.valid 31 m31
  valid32 : LiteralTranscript.valid 32 m32
  queries : Fin 22 → Fin 262144
  queryDecode : LiteralQueryRead.decode queryBytes = some queries
  claim : EW
  polynomials : Fin 10 → Polynomial EW
  claimParse : claimOf (SelectedSemanticPrefixFacts.lift view.semantic) = some claim
  polynomialParse : semPolysZ (SelectedSemanticPrefixFacts.lift view.semantic) =
    some polynomials
  semanticChecks : sumcheckChecksZ (maskClaimsR0 ConcretePackBasis.basis)
    (SpendDataMap.mapPublic ExactBaseProjection.embed decoded)
    ConcretePackBasis.basis
    (fun j => (view.semantic.map Prod.snd).getD j.val 0)
    ((view.semantic.map Prod.snd).getD 14 0) claim
    (fun j => (view.semantic.map Prod.snd).getD (15 + j.val) 0) polynomials
    (fun j l => data.Y ⟨j.val, by omega⟩ l) (data.Y 3)
  -- Aspis in place of R1's per-query and pairing checks
  roundBoundaries :
    AspisR1.TwoRoundComparison.boundary data.p1 =
        AspisR1.RoundPairing.quarter * data.p0.eval data.alpha0 ∧
      AspisR1.TwoRoundComparison.boundary data.p0 =
        AspisR1.RoundPairing.quarter *
          AspisR1.JointFunctionalBinding.claimedValue data.Y data.c0 data.gamma data.kappa
  firstBatch : FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf rho) data queries
  m33 : LiteralTranscript.Message
  lamV : EW
  state33 : State
  entry33 : rs[33]? = some (m33, (TranscriptView.Value.ordinary lamV, state33))
  claimS : EW
  rhs2 : EW
  decode33 : decodePair m33 = some (claimS, rhs2)
  claimDef : claimS = data.p1.eval data.alpha1
  rhs2Def : rhs2 = rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf rho)
    (QueryResidualBridge.values data queries)
  rounds : List (KQ × EW × EW)
  roundsLen : rounds.length = 6
  entryRound : ∀ b (hb : b < 6), ∃ mb vb sb,
    rs[34 + b]? = some (mb, (TranscriptView.Value.ordinary vb, sb)) ∧
    decodePair mb = some ((rounds[b]'(by rw [roundsLen]; exact hb)).2.1,
      (rounds[b]'(by rw [roundsLen]; exact hb)).2.2) ∧
    (rounds[b]'(by rw [roundsLen]; exact hb)).1 = SelectedChallengeMap.rhoOf vb
  finalCheck : FinalCheck LiteralOpeningView.eK rounds claimS rhs2
    (SelectedChallengeMap.rhoOf lamV) (SelectedChallengeMap.rhoOf rho) data queries
```

A10, NEW AspisR33Decision.lean:132:

```lean
structure AspisChecksR33 (pub : LiteralTranscript.Public) (rs : Rounds)
    extends AspisAcceptance.AspisChecks decodePairS pub rs where
  messageDef : m33 = claimsMessage claimS rhs2
```

### 11. AspisR33.Checks.SelChecks

B11, OLD `AspisOneTx.SelChecks`, AspisOneTxChecks.lean:51:

```lean
structure SelChecks (pub : LiteralTranscript.Public) (rs : Rounds) where
  len : rs.length = 40
  decoded : R0P.Public SemanticPublicWire.M31
  data : MatchingSupport.Data EW
  view : LiteralOpeningView.View
  publicParsed : SemanticPublicWire.parsePublic pub.pubBytes = some decoded
  matchingRead : LiteralMatchingData.read (rs.take 33) = some data
  openingRead : LiteralOpeningView.read (rs.take 33) = some view
  m31 : LiteralTranscript.Message
  queryBytes : List Nat
  state31 : State
  m32 : LiteralTranscript.Message
  rho : EW
  state32 : State
  entry31 : (rs.take 33)[31]? = some (m31,(TranscriptView.Value.queries (.ok queryBytes),state31))
  entry32 : (rs.take 33)[32]? = some (m32,(TranscriptView.Value.ordinary rho,state32))
  valid31 : LiteralTranscript.valid 31 m31
  valid32 : LiteralTranscript.valid 32 m32
  queries : Fin 22 → Fin 262144
  queryDecode : LiteralQueryRead.decode queryBytes = some queries
  boundaries : Boundaries data
  firstBatch : FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf rho) data queries
  semantic : OraclePortSelectedConsumerC6.Semantic decoded (observe data queries)
    (OraclePortSemanticProjectionC6.observe view.semantic)
  final : FinalPart rs data queries (SelectedChallengeMap.rhoOf rho)
```

A11, NEW AspisR33Checks.lean:28:

```lean
structure SelChecks (pub : LiteralTranscript.Public) (rs : Rounds) where
  len : rs.length = 40
  decoded : R0P.Public SemanticPublicWire.M31
  data : MatchingSupport.Data EW
  view : LiteralOpeningView.View
  publicParsed : SemanticPublicWire.parsePublic pub.pubBytes = some decoded
  matchingRead : LiteralMatchingData.read (rs.take 33) = some data
  openingRead : LiteralOpeningView.read (rs.take 33) = some view
  m31 : LiteralTranscript.Message
  queryBytes : List Nat
  state31 : State
  m32 : LiteralTranscript.Message
  rho : EW
  state32 : State
  entry31 : (rs.take 33)[31]? = some (m31,(TranscriptView.Value.queries (.ok queryBytes),state31))
  entry32 : (rs.take 33)[32]? = some (m32,(TranscriptView.Value.ordinary rho,state32))
  valid31 : LiteralTranscript.valid 31 m31
  valid32 : LiteralTranscript.valid 32 m32
  queries : Fin 22 → Fin 262144
  queryDecode : LiteralQueryRead.decode queryBytes = some queries
  boundaries : Boundaries data
  firstBatch : FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf rho) data queries
  semantic : OraclePortSelectedConsumerC6.Semantic decoded (observe data queries)
    (OraclePortSemanticProjectionC6.observe view.semantic)
  final : FinalPartR33 rs data queries (SelectedChallengeMap.rhoOf rho)
```

### 12. AspisR33.Checks.ofTypedS

B12, OLD `AspisOneTx.ofTypedS`, AspisOneTxChecks.lean:78:

```lean
theorem ofTypedS (pub : LiteralTranscript.Public) (rs : Rounds) (i : SourceInputs)
    (q : Fin 22 → Fin 262144) (hlen : rs.length = 40)
    (publicParsed : SemanticPublicWire.parsePublic pub.pubBytes = some i.decoded)
    (row31 : (rs.take 33)[31]? = some (i.m31,(TranscriptView.Value.queries (.ok i.queryBytes),i.state31)))
    (row32 : (rs.take 33)[32]? = some (i.m32,(TranscriptView.Value.ordinary i.rho,i.state32)))
    (valid31 : LiteralTranscript.valid 31 i.m31) (valid32 : LiteralTranscript.valid 32 i.m32)
    (decoded : LiteralQueryRead.decode i.queryBytes = some q)
    (accepted : verifyS rs i = true) :
    Nonempty (SelChecks pub rs)
```

A12, NEW AspisR33Checks.lean:55:

```lean
theorem ofTypedS (pub : LiteralTranscript.Public) (rs : Rounds) (i : SourceInputs)
    (q : Fin 22 → Fin 262144) (hlen : rs.length = 40)
    (publicParsed : SemanticPublicWire.parsePublic pub.pubBytes = some i.decoded)
    (row31 : (rs.take 33)[31]? = some (i.m31,(TranscriptView.Value.queries (.ok i.queryBytes),i.state31)))
    (row32 : (rs.take 33)[32]? = some (i.m32,(TranscriptView.Value.ordinary i.rho,i.state32)))
    (valid31 : LiteralTranscript.valid 31 i.m31) (valid32 : LiteralTranscript.valid 32 i.m32)
    (decoded : LiteralQueryRead.decode i.queryBytes = some q)
    (accepted : verifySR33 rs i = true) :
    Nonempty (SelChecks pub rs)
```

### 13. AspisR33.Checks.f_ww

B13, OLD `AspisOneTx.f_ww`, AspisOneTxChecks.lean:111:

```lean
theorem f_ww : (withWords dd W V).f = dd.f
```

A13, NEW AspisR33Checks.lean:88:

```lean
theorem f_ww : (withWords dd W V).f = dd.f
```

### 14. AspisR33.Checks.p0_ww

B14, OLD `AspisOneTx.p0_ww`, AspisOneTxChecks.lean:112:

```lean
theorem p0_ww : (withWords dd W V).p0 = dd.p0
```

A14, NEW AspisR33Checks.lean:89:

```lean
theorem p0_ww : (withWords dd W V).p0 = dd.p0
```

### 15. AspisR33.Checks.p1_ww

B15, OLD `AspisOneTx.p1_ww`, AspisOneTxChecks.lean:113:

```lean
theorem p1_ww : (withWords dd W V).p1 = dd.p1
```

A15, NEW AspisR33Checks.lean:90:

```lean
theorem p1_ww : (withWords dd W V).p1 = dd.p1
```

### 16. AspisR33.Checks.alpha0_ww

B16, OLD `AspisOneTx.alpha0_ww`, AspisOneTxChecks.lean:114:

```lean
theorem alpha0_ww : (withWords dd W V).alpha0 = dd.alpha0
```

A16, NEW AspisR33Checks.lean:91:

```lean
theorem alpha0_ww : (withWords dd W V).alpha0 = dd.alpha0
```

### 17. AspisR33.Checks.alpha1_ww

B17, OLD `AspisOneTx.alpha1_ww`, AspisOneTxChecks.lean:115:

```lean
theorem alpha1_ww : (withWords dd W V).alpha1 = dd.alpha1
```

A17, NEW AspisR33Checks.lean:92:

```lean
theorem alpha1_ww : (withWords dd W V).alpha1 = dd.alpha1
```

### 18. AspisR33.Checks.Y_ww

B18, OLD `AspisOneTx.Y_ww`, AspisOneTxChecks.lean:116:

```lean
theorem Y_ww : (withWords dd W V).Y = dd.Y
```

A18, NEW AspisR33Checks.lean:93:

```lean
theorem Y_ww : (withWords dd W V).Y = dd.Y
```

### 19. AspisR33.Checks.c0_ww

B19, OLD `AspisOneTx.c0_ww`, AspisOneTxChecks.lean:117:

```lean
theorem c0_ww : (withWords dd W V).c0 = dd.c0
```

A19, NEW AspisR33Checks.lean:94:

```lean
theorem c0_ww : (withWords dd W V).c0 = dd.c0
```

### 20. AspisR33.Checks.gamma_ww

B20, OLD `AspisOneTx.gamma_ww`, AspisOneTxChecks.lean:118:

```lean
theorem gamma_ww : (withWords dd W V).gamma = dd.gamma
```

A20, NEW AspisR33Checks.lean:95:

```lean
theorem gamma_ww : (withWords dd W V).gamma = dd.gamma
```

### 21. AspisR33.Checks.kappa_ww

B21, OLD `AspisOneTx.kappa_ww`, AspisOneTxChecks.lean:119:

```lean
theorem kappa_ww : (withWords dd W V).kappa = dd.kappa
```

A21, NEW AspisR33Checks.lean:96:

```lean
theorem kappa_ww : (withWords dd W V).kappa = dd.kappa
```

### 22. AspisR33.Checks.F_ww

B22, OLD `AspisOneTx.F_ww`, AspisOneTxChecks.lean:120:

```lean
theorem F_ww : (withWords dd W V).F = dd.F
```

A22, NEW AspisR33Checks.lean:97:

```lean
theorem F_ww : (withWords dd W V).F = dd.F
```

### 23. AspisR33.Checks.F0_ww

B23, OLD `AspisOneTx.F0_ww`, AspisOneTxChecks.lean:121:

```lean
theorem F0_ww : (withWords dd W V).F0 = dd.F0
```

A23, NEW AspisR33Checks.lean:98:

```lean
theorem F0_ww : (withWords dd W V).F0 = dd.F0
```

### 24. AspisR33.Checks.observe_second

B24, OLD `AspisOneTx.observe_second`, AspisOneTxChecks.lean:123:

```lean
theorem observe_second (q : Fin 22 → Fin 262144) :
    (observe dd q).second = QueryResidualBridge.values dd q
```

A24, NEW AspisR33Checks.lean:100:

```lean
theorem observe_second (q : Fin 22 → Fin 262144) :
    (observe dd q).second = QueryResidualBridge.values dd q
```

### 25. AspisR33.Checks.bnd_ww

B25, OLD `AspisOneTx.bnd_ww`, AspisOneTxChecks.lean:127:

```lean
theorem bnd_ww : Boundaries (withWords dd W V) = Boundaries dd
```

A25, NEW AspisR33Checks.lean:104:

```lean
theorem bnd_ww : Boundaries (withWords dd W V) = Boundaries dd
```

### 26. AspisR33.Checks.fin_ww

B26, OLD `AspisOneTx.fin_ww`, AspisOneTxChecks.lean:131:

```lean
theorem fin_ww (rounds : List (KQ × EW × EW)) (claimS rhs2 : EW) (lam rho : KQ)
    (q : Fin 22 → Fin 262144) :
    FinalCheck LiteralOpeningView.eK rounds claimS rhs2 lam rho (withWords dd W V) q =
      FinalCheck LiteralOpeningView.eK rounds claimS rhs2 lam rho dd q
```

A26, NEW AspisR33Checks.lean:108:

```lean
theorem fin_ww (rounds : List (KQ × EW × EW)) (claimS rhs2 : EW) (lam rho : KQ)
    (q : Fin 22 → Fin 262144) :
    FinalCheck LiteralOpeningView.eK rounds claimS rhs2 lam rho (withWords dd W V) q =
      FinalCheck LiteralOpeningView.eK rounds claimS rhs2 lam rho dd q
```

### 27. AspisR33.Checks.values_ww

B27, OLD `AspisOneTx.values_ww`, AspisOneTxChecks.lean:139:

```lean
theorem values_ww (dd : MatchingSupport.Data EW)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144)
    (same : observe dd q = observe (withWords dd W V) q) :
    QueryResidualBridge.values dd q = QueryResidualBridge.values (withWords dd W V) q
```

A27, NEW AspisR33Checks.lean:116:

```lean
theorem values_ww (dd : MatchingSupport.Data EW)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144)
    (same : observe dd q = observe (withWords dd W V) q) :
    QueryResidualBridge.values dd q = QueryResidualBridge.values (withWords dd W V) q
```

### 28. AspisR33.Checks.firstBatch_congr

B28, OLD `AspisOneTx.firstBatch_congr`, AspisOneTxChecks.lean:151:

```lean
theorem firstBatch_congr (iota : K →+* E) (rho : K) (d d' : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144)
    (h0 : AspisPairResidual.firstResiduals d q = AspisPairResidual.firstResiduals d' q)
    (h : FirstBatch iota rho d q) : FirstBatch iota rho d' q
```

A28, NEW AspisR33Checks.lean:128:

```lean
theorem firstBatch_congr (iota : K →+* E) (rho : K) (d d' : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144)
    (h0 : AspisPairResidual.firstResiduals d q = AspisPairResidual.firstResiduals d' q)
    (h : FirstBatch iota rho d q) : FirstBatch iota rho d' q
```

### 29. AspisR33.Checks.firstBatch_ww

B29, OLD `AspisOneTx.firstBatch_ww`, AspisOneTxChecks.lean:160:

```lean
theorem firstBatch_ww (dd : MatchingSupport.Data EW)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144) (rho : KQ)
    (pair1 : AspisPairResidual.firstResiduals dd q = AspisPairResidual.firstResiduals (withWords dd W V) q)
    (h : FirstBatch LiteralOpeningView.eK rho dd q) :
    FirstBatch LiteralOpeningView.eK rho (withWords dd W V) q
```

A29, NEW AspisR33Checks.lean:137:

```lean
theorem firstBatch_ww (dd : MatchingSupport.Data EW)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144) (rho : KQ)
    (pair1 : AspisPairResidual.firstResiduals dd q = AspisPairResidual.firstResiduals (withWords dd W V) q)
    (h : FirstBatch LiteralOpeningView.eK rho dd q) :
    FirstBatch LiteralOpeningView.eK rho (withWords dd W V) q
```

### 30. AspisR33.Checks.finalPart_ww

B30, OLD `AspisOneTx.finalPart_ww`, AspisOneTxChecks.lean:168:

```lean
theorem finalPart_ww (rs : Rounds) (w : CanonicalCutEnrichedTranscript.Words)
    (dd : MatchingSupport.Data EW)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144) (rho : KQ)
    (hv : QueryResidualBridge.values dd q = QueryResidualBridge.values (withWords dd W V) q)
    (h : FinalPart rs dd q rho) : FinalPart (reword w rs) (withWords dd W V) q rho
```

A30, NEW AspisR33Checks.lean:145:

```lean
theorem finalPart_ww (rs : Rounds) (w : CanonicalCutEnrichedTranscript.Words)
    (dd : MatchingSupport.Data EW)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW) (q : Fin 22 → Fin 262144) (rho : KQ)
    (hv : QueryResidualBridge.values dd q = QueryResidualBridge.values (withWords dd W V) q)
    (h : FinalPartR33 rs dd q rho) : FinalPartR33 (reword w rs) (withWords dd W V) q rho
```

### 31. AspisR33.Checks.late_rows

B31, OLD `AspisOneTx.late_rows`, AspisOneTxChecks.lean:188:

```lean
theorem late_rows (w : CanonicalCutEnrichedTranscript.Words) (rs : Rounds)
    (m31 m32 : LiteralTranscript.Message) (queryBytes : List Nat) (state31 state32 : State) (rho : EW)
    (entry31 : (rs.take 33)[31]? = some (m31,(TranscriptView.Value.queries (.ok queryBytes),state31)))
    (entry32 : (rs.take 33)[32]? = some (m32,(TranscriptView.Value.ordinary rho,state32)))
    (valid31 : LiteralTranscript.valid 31 m31) (valid32 : LiteralTranscript.valid 32 m32) :
    ((reword w rs).take 33)[31]? = some (m31,(TranscriptView.Value.queries (.ok queryBytes),state31)) ∧
    ((reword w rs).take 33)[32]? = some (m32,(TranscriptView.Value.ordinary rho,state32))
```

A31, NEW AspisR33Checks.lean:166:

```lean
theorem late_rows (w : CanonicalCutEnrichedTranscript.Words) (rs : Rounds)
    (m31 m32 : LiteralTranscript.Message) (queryBytes : List Nat) (state31 state32 : State) (rho : EW)
    (entry31 : (rs.take 33)[31]? = some (m31,(TranscriptView.Value.queries (.ok queryBytes),state31)))
    (entry32 : (rs.take 33)[32]? = some (m32,(TranscriptView.Value.ordinary rho,state32)))
    (valid31 : LiteralTranscript.valid 31 m31) (valid32 : LiteralTranscript.valid 32 m32) :
    ((reword w rs).take 33)[31]? = some (m31,(TranscriptView.Value.queries (.ok queryBytes),state31)) ∧
    ((reword w rs).take 33)[32]? = some (m32,(TranscriptView.Value.ordinary rho,state32))
```

### 32. AspisR33.Checks.transport_core

B32, OLD `AspisOneTx.transport_core`, AspisOneTxChecks.lean:206:

```lean
theorem transport_core (pub : LiteralTranscript.Public) (rs : Rounds) (c : SelChecks pub rs)
    (w : CanonicalCutEnrichedTranscript.Words)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW)
    (matching : LiteralMatchingData.read ((reword w rs).take 33) = some (withWords c.data W V))
    (v : LiteralOpeningView.View)
    (hopen : LiteralOpeningView.read ((reword w rs).take 33) = some v)
    (semantic : OraclePortSemanticProjectionC6.observe v.semantic =
      OraclePortSemanticProjectionC6.observe c.view.semantic)
    (same : observe c.data c.queries = observe (withWords c.data W V) c.queries)
    (pair1 : AspisPairResidual.firstResiduals c.data c.queries =
      AspisPairResidual.firstResiduals (withWords c.data W V) c.queries) :
    Nonempty (SelChecks pub (reword w rs))
```

A32, NEW AspisR33Checks.lean:184:

```lean
theorem transport_core (pub : LiteralTranscript.Public) (rs : Rounds) (c : SelChecks pub rs)
    (w : CanonicalCutEnrichedTranscript.Words)
    (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord EW)
    (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord EW)
    (matching : LiteralMatchingData.read ((reword w rs).take 33) = some (withWords c.data W V))
    (v : LiteralOpeningView.View)
    (hopen : LiteralOpeningView.read ((reword w rs).take 33) = some v)
    (semantic : OraclePortSemanticProjectionC6.observe v.semantic =
      OraclePortSemanticProjectionC6.observe c.view.semantic)
    (same : observe c.data c.queries = observe (withWords c.data W V) c.queries)
    (pair1 : AspisPairResidual.firstResiduals c.data c.queries =
      AspisPairResidual.firstResiduals (withWords c.data W V) c.queries) :
    Nonempty (SelChecks pub (reword w rs))
```

### 33. AspisR33.Checks.transportS

B33, OLD `AspisOneTx.transportS`, AspisOneTxChecks.lean:238:

```lean
theorem transportS (pub : LiteralTranscript.Public) (rs : Rounds) (c : SelChecks pub rs)
    (w : CanonicalCutEnrichedTranscript.Words)
    (initial : ∀ j lane, FirstFold.fibre (c.data.W lane) (c.queries j) =
      FirstFold.fibre ((LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK w.c1 w.c2) lane)
        (c.queries j))
    (opened : ∀ j, c.data.V (c.queries j) = w.final (c.queries j))
    (folded : ∀ j slot, c.data.V (childIndex (n
```

A33, NEW AspisR33Checks.lean:216:

```lean
theorem transportS (pub : LiteralTranscript.Public) (rs : Rounds) (c : SelChecks pub rs)
    (w : CanonicalCutEnrichedTranscript.Words)
    (initial : ∀ j lane, FirstFold.fibre (c.data.W lane) (c.queries j) =
      FirstFold.fibre ((LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK w.c1 w.c2) lane)
        (c.queries j))
    (opened : ∀ j, c.data.V (c.queries j) = w.final (c.queries j))
    (folded : ∀ j slot, c.data.V (childIndex (n
```

### 34. AspisR33.Checks.toAspisChecks

B34, OLD `AspisOneTx.toAspisChecks`, AspisOneTxChecks.lean:258:

```lean
theorem toAspisChecks {pub : LiteralTranscript.Public} {rs : Rounds} (c : SelChecks pub rs) :
    Nonempty (AspisChecks decodePairS pub rs)
```

A34, NEW AspisR33Checks.lean:236:

```lean
theorem toAspisChecks {pub : LiteralTranscript.Public} {rs : Rounds} (c : SelChecks pub rs) :
    Nonempty (AspisChecksR33 pub rs)
```

### 35. AspisR33.Checks.typedRows_take

B35, OLD `AspisOneTx.typedRows_take`, AspisOneTxChecks.lean:290:

```lean
theorem typedRows_take (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) :
    (typedRows p q tr).take 33 = typedRows p q (take33 tr)
```

A35, NEW AspisR33Checks.lean:269:

```lean
theorem typedRows_take (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) :
    (typedRows p q tr).take 33 = typedRows p q (take33 tr)
```

### 36. AspisR33.Checks.accepted_checks_aspis

B36, OLD `AspisOneTx.accepted_checks_aspis`, AspisOneTxChecks.lean:301:

```lean
theorem accepted_checks_aspis (H : Bytes → State) (stored : Bytes)
    (tr : ErasedPrefix) (m : ErasedMessage)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS stored tr = some p)
    (query : queries (take33 tr) = some q)
    (accepted : (eval H (dV_aspis stored tr m)).2 = true)
    (log : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ a ∈ log, a.2 = H a.1)
    (contains : ∀ a, Read (eval H (verifyMergedAll p q)).1 a → Read log a)
    (bound : firstReads emptyTable log ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable log)
    (frames : Fin 3 → Bytes) (selectors : Fin 3 → Fin 5)
    (frameRead : ∀ k, Read log (frames k))
    (rootRead : ∀ k, BinRawByteCollisionTargets.pred (selectors k) (frames k) =
      some (committedRoot p k.val)) :
    Nonempty (AspisChecks decodePairS tr.statement
      (reword (OraclePortFrozenOrderChecks.maps log frames p) (typedRows p q tr)))
```

A36, NEW AspisR33Checks.lean:280:

```lean
theorem accepted_checks_aspis (H : Bytes → State) (stored : Bytes)
    (tr : ErasedPrefix) (m : ErasedMessage)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS stored tr = some p)
    (query : queries (take33 tr) = some q)
    (accepted : (eval H (dV_aspisR33 stored tr m)).2 = true)
    (log : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ a ∈ log, a.2 = H a.1)
    (contains : ∀ a, Read (eval H (verifyMergedAll p q)).1 a → Read log a)
    (bound : firstReads emptyTable log ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable log)
    (frames : Fin 3 → Bytes) (selectors : Fin 3 → Fin 5)
    (frameRead : ∀ k, Read log (frames k))
    (rootRead : ∀ k, BinRawByteCollisionTargets.pred (selectors k) (frames k) =
      some (committedRoot p k.val)) :
    Nonempty (AspisChecksR33 tr.statement
      (reword (OraclePortFrozenOrderChecks.maps log frames p) (typedRows p q tr)))
```

### 37. AspisR33.Checks.admitS

B37, OLD `AspisOneTx.admitS`, AspisOneTxChecks.lean:406:

```lean
def admitS (core : OraclePortExperiment.Decision) : OraclePortExperiment.Decision := fun tr m =>
  if OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 then core tr m else .done false
```

A37, NEW AspisR33Checks.lean:385:

```lean
def admitS (core : OraclePortExperiment.Decision) : OraclePortExperiment.Decision := fun tr m =>
  if OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 then core tr m else .done false
```

### 38. AspisR33.Checks.admitted_aspis

B38, OLD `AspisOneTx.admitted_aspis`, AspisOneTxChecks.lean:409:

```lean
theorem admitted_aspis (stored : Bytes) : admitS (dV_aspis stored) = dV_aspis stored
```

A38, NEW AspisR33Checks.lean:388:

```lean
theorem admitted_aspis (stored : Bytes) : admitS (dV_aspisR33 stored) = dV_aspisR33 stored
```

### 39. AspisR33.Checks.accepted_guardS

B39, OLD `AspisOneTx.accepted_guardS`, AspisOneTxChecks.lean:414:

```lean
theorem accepted_guardS (core : OraclePortExperiment.Decision) (H : Bytes → State)
    (tr : ErasedPrefix) (m : ErasedMessage) (ha : (eval H (admitS core tr m)).2 = true) :
    OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40
```

A39, NEW AspisR33Checks.lean:393:

```lean
theorem accepted_guardS (core : OraclePortExperiment.Decision) (H : Bytes → State)
    (tr : ErasedPrefix) (m : ErasedMessage) (ha : (eval H (admitS core tr m)).2 = true) :
    OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40
```

### 40. AspisR33.pr

B40, OLD `AspisRec40.Decision.pr`, AspisRec40Decision.lean:28:

```lean
abbrev pr (D : LiteralByteProtocol.Decoder) := AspisRows40.Protocol.protocol D
```

A40, NEW AspisR33Execution.lean:17:

```lean
abbrev pr (D : LiteralByteProtocol.Decoder) :=
  protocolR33 D (AspisRows40.Protocol.protocol D).extract
```

### 41. AspisR33.enrich_derived

B41: no OLD constant.

A41, NEW AspisR33Execution.lean:21:

```lean
theorem enrich_derived (w : Words) (stored : Bytes) (P : LiteralTranscript.Prefix) :
    enrichMessage w (derived33 stored P) = derived33 stored P
```

### 42. AspisR33.message_enrich

B42: no OLD constant.

A42, NEW AspisR33Execution.lean:26:

```lean
theorem message_enrich (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (w : Words) (pf : LiteralByteProtocol.Proof) (i : Nat) (P : LiteralTranscript.Prefix) :
    (pr D).msg stored (RawCutTranscriptRun.proof w pf) i (enrichPrefix w P) =
      enrichMessage w ((pr D).msg stored pf i P)
```

### 43. AspisR33.transcript_enrich

B43: no OLD constant.

A43, NEW AspisR33Execution.lean:34:

```lean
theorem transcript_enrich (D : LiteralByteProtocol.Decoder) (stored : Bytes) (w : Words)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n : Nat) :
    transcriptR33 (pr D) stored H pub (RawCutTranscriptRun.proof w pf) n =
      enrichPrefix w (transcriptR33 (pr D) stored H pub pf n)
```

### 44. AspisR33.transcript_ignore33

B44: no OLD constant.

A44, NEW AspisR33Execution.lean:48:

```lean
theorem transcript_ignore33 (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (n : Nat) :
    transcriptR33 (pr D) stored H pub pf n = transcriptR33 (pr D) stored H pub pf' n
```

### 45. AspisR33.transcript_index

B45: no OLD constant.

A45, NEW AspisR33Execution.lean:56:

```lean
theorem transcript_index (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (k n : Nat) (hn : n < k) :
    (transcriptR33 (pr D) stored H pub pf k).rounds[n]? =
      some ((pr D).msg stored pf n (transcriptR33 (pr D) stored H pub pf n),
        (eval H (chainR33 (pr D) stored H pub pf n).toProgram).2)
```

### 46. AspisR33.Starts.verifier

B46, OLD `AspisRows40.Starts.verifier`, AspisRows40Starts.lean:267:

```lean
def verifier (D : LiteralByteProtocol.Decoder)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) :
    LiteralTranscript.Public → RawCutProverCompiler.Proof → Program Bytes State Bool :=
  FS2.verifier (Protocol.protocol D) (RawCutTranscriptRun.decisionOnBytes d)
```

A46, NEW AspisR33Execution.lean:78:

```lean
def verifier (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : ErasedPrefix → ErasedMessage → Bool)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) : Program Bytes State Bool :=
  bind (rowsR33 (pr D) stored pf 40 0 ⟨pub, []⟩) fun P =>
    .done (d (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase (pf 40)))
```

### 47. AspisR33.program_bind_assoc

B47: no OLD constant.

A47, NEW AspisR33Execution.lean:85:

```lean
theorem program_bind_assoc {A B C : Type} (p : Program Bytes State A)
    (f : A → Program Bytes State B) (g : B → Program Bytes State C) :
    bind (bind p f) g = bind p (fun a => bind (f a) g)
```

### 48. AspisR33.Decision.verifier

B48, OLD `AspisRec40.Decision.verifier`, AspisRec40Decision.lean:38:

```lean
def verifier (D : LiteralByteProtocol.Decoder) (dO : Decision)
    (pub : Public) (pf : Proof) : Program Bytes State Bool :=
  verifierFrom D dO pf 40 (emptyPrefix pub)
```

A48, NEW AspisR33Execution.lean:98:

```lean
def verifier (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : ErasedPrefix → ErasedMessage → Bool)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) : Program Bytes State Bool :=
  bind (rowsR33 (pr D) stored pf 40 0 ⟨pub, []⟩) fun P =>
    .done (d (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase (pf 40)))
```

### 49. AspisR33.Decision.verifier_eval

B49, OLD `AspisRec40.Decision.verifier_eval`, AspisRec40Decision.lean:86:

```lean
theorem verifier_eval (D : LiteralByteProtocol.Decoder) (dO : Decision)
    (H : Bytes → State) (pub : Public) (pf : Proof) :
    eval H (verifier D dO pub pf) =
      let final
```

A49, NEW AspisR33Execution.lean:104:

```lean
theorem verifier_eval (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    eval H (verifier D stored d pub pf) =
      let P
```

### 50. AspisR33.Decision.rows_terminal_enrich

B50: no OLD constant.

A50, NEW AspisR33Execution.lean:118:

```lean
theorem rows_terminal_enrich (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (w : Words)
    (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    bind (rowsR33 (pr D) stored (RawCutTranscriptRun.proof w pf) k i (enrichPrefix w P))
      (fun Q => d (LiteralTranscript.erasePrefix Q)
        (LiteralTranscript.erase (enrichMessage w (pf 40)))) =
    bind (rowsR33 (pr D) stored pf k i P)
      (fun Q => d (LiteralTranscript.erasePrefix Q) (LiteralTranscript.erase (pf 40)))
```

### 51. AspisR33.Decision.verifier_enrich

B51, OLD `AspisRec40.Decision.verifier_eq`, AspisRec40Decision.lean:118:

```lean
theorem verifier_eq (D : LiteralByteProtocol.Decoder) (d : Decision) (w : Words)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) :
    verifier D d pub (proof w pf) = verifier D d pub pf
```

A51, NEW AspisR33Execution.lean:140:

```lean
theorem verifier_enrich (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (w : Words)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    verifier D stored d pub (RawCutTranscriptRun.proof w pf) = verifier D stored d pub pf
```

### 52. AspisR33.Decision.verifier_ignore33

B52: no OLD constant.

A52, NEW AspisR33Execution.lean:146:

```lean
theorem verifier_ignore33 (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (pub : LiteralTranscript.Public)
    (pf pf' : LiteralByteProtocol.Proof) (hpf : ∀ i, i ≠ 33 → pf i = pf' i) :
    verifier D stored d pub pf = verifier D stored d pub pf'
```

### 53. AspisR33.Decision.original

B53, OLD `AspisRec40.Decision.original`, AspisRec40Decision.lean:42:

```lean
def original (D : LiteralByteProtocol.Decoder) (dO : Decision) (P : Prover) :=
  experiment P (verifier D dO)
```

A53, NEW AspisR33Execution.lean:153:

```lean
def original (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) :=
  RawCutProverCompiler.experiment P (verifier D stored d)
```

### 54. AspisR33.Decision.compiled

B54, OLD `AspisRec40.Decision.compiled`, AspisRec40Decision.lean:124:

```lean
def compiled (D : LiteralByteProtocol.Decoder) (d : Decision)
    (buildWords : RunView → Words) (P : Prover) : Prover :=
  bind (OracleProgramRecording.record (experiment P (verifier D d))) fun v =>
    Program.done (v.2.1.1, RawCutTranscriptRun.proof (buildWords v) v.2.1.2)
```

A54, NEW AspisR33Execution.lean:157:

```lean
def compiled (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover) :=
  bind (OracleProgramRecording.record (original D stored d P)) fun v =>
    Program.done (v.2.1.1, RawCutTranscriptRun.proof (build v) v.2.1.2)
```

### 55. AspisR33.Decision.annotated

B55, OLD `AspisRec40.Decision.annotated`, AspisRec40Decision.lean:158:

```lean
def annotated (D : LiteralByteProtocol.Decoder) (dO : Decision)
    (words : RunView → Words) (P : Prover) :=
  experiment (compiled D dO words P) (verifier D dO)
```

A55, NEW AspisR33Execution.lean:163:

```lean
def annotated (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover) :=
  original D stored d (compiled D stored d build P)
```

### 56. AspisR33.Decision.recorded

B56, OLD `AspisRec40.Decision.recorded`, AspisRec40Decision.lean:163:

```lean
abbrev recorded (D : LiteralByteProtocol.Decoder) (dO : Decision) (P : Prover) :=
  annotated D dO (BinCompiledRunWordStability.wordsFromRun D) P
```

A56, NEW AspisR33Execution.lean:168:

```lean
abbrev recorded (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) :=
  annotated D stored d (BinCompiledRunWordStability.wordsFromRun D) P
```

### 57. AspisR33.Decision.eval_compiled

B57, OLD `AspisRec40.Decision.eval_compiled`, AspisRec40Decision.lean:129:

```lean
theorem eval_compiled (D : LiteralByteProtocol.Decoder) (d : Decision)
    (buildWords : RunView → Words) (P : Prover) (H : Bytes → State) :
    eval H (compiled D d buildWords P) =
      let v
```

A57, NEW AspisR33Execution.lean:172:

```lean
theorem eval_compiled (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover)
    (H : Bytes → State) :
    eval H (compiled D stored d build P) =
      let v
```

### 58. AspisR33.Decision.compiled_experiment_eval

B58, OLD `AspisRec40.Decision.compiled_experiment_eval`, AspisRec40Decision.lean:138:

```lean
theorem compiled_experiment_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (buildWords : RunView → Words) (P : Prover) (H : Bytes → State) :
    eval H (experiment (compiled D d buildWords P) (verifier D d)) =
      let v
```

A58, NEW AspisR33Execution.lean:182:

```lean
theorem compiled_experiment_eval (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover)
    (H : Bytes → State) :
    eval H (annotated D stored d build P) =
      let v
```

### 59. AspisR33.Compiler.compiled

B59, OLD `AspisRec40.Compiler.compiled`, AspisRec40Compiler.lean:22:

```lean
def compiled (decoder : LiteralByteProtocol.Decoder)
    (d : ErasedPrefix → ErasedMessage → Bool)
    (buildWords : RunView → Words) (P : Prover) : Prover :=
  bind (OracleProgramRecording.record (experiment P (AspisRows40.Starts.verifier decoder d))) fun v =>
    Program.done (v.2.1.1, RawCutTranscriptRun.proof (buildWords v) v.2.1.2)
```

A59, NEW AspisR33Execution.lean:204:

```lean
def compiled (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover) :=
  bind (OracleProgramRecording.record (original D stored d P)) fun v =>
    Program.done (v.2.1.1, RawCutTranscriptRun.proof (build v) v.2.1.2)
```

### 60. AspisR33.Compiler.eval_compiled

B60, OLD `AspisRec40.Compiler.eval_compiled`, AspisRec40Compiler.lean:29:

```lean
theorem eval_compiled (decoder : LiteralByteProtocol.Decoder)
    (d : ErasedPrefix → ErasedMessage → Bool)
    (buildWords : RunView → Words) (P : Prover) (H : Bytes → State) :
    eval H (compiled decoder d buildWords P) =
      let v
```

A60, NEW AspisR33Execution.lean:210:

```lean
theorem eval_compiled (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover)
    (H : Bytes → State) :
    eval H (compiled D stored d build P) =
      let v
```

### 61. AspisR33.HitMass.verifier

B61, OLD `AspisRec40.HitMass.verifier`, AspisRec40HitMass.lean:37:

```lean
def verifier (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Input) :
    Program Bytes State Bool :=
  AspisRec40.Decision.verifier D (d i.stored) i.statement i.proof
```

A61, NEW AspisR33Experiment.lean:17:

```lean
def verifier (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Input) :
    Program Bytes State Bool :=
  AspisR33.Decision.verifier D i.stored (d i.stored) i.statement i.proof
```

### 62. AspisR33.HitMass.original

B62, OLD `AspisRec40.HitMass.original`, AspisRec40HitMass.lean:41:

```lean
def original (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) :
    Program Bytes State (Input × Bool) :=
  bind P fun i => bind (verifier D d i) fun ok => .done (i,ok)
```

A62, NEW AspisR33Experiment.lean:21:

```lean
def original (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) :
    Program Bytes State (Input × Bool) :=
  bind P fun i => bind (verifier D d i) fun ok => .done (i,ok)
```

### 63. AspisR33.HitMass.compiled

B63, OLD `AspisRec40.HitMass.compiled`, AspisRec40HitMass.lean:45:

```lean
def compiled (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover) :
    Prover :=
  bind (OracleProgramRecording.record (original D d P)) fun v =>
    .done (enrich (build (view v)) v.2.1)
```

A63, NEW AspisR33Experiment.lean:25:

```lean
def compiled (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover) :
    Prover :=
  bind (OracleProgramRecording.record (original D d P)) fun v =>
    .done (enrich (build (view v)) v.2.1)
```

### 64. AspisR33.HitMass.recorded

B64, OLD `AspisRec40.HitMass.recorded`, AspisRec40HitMass.lean:51:

```lean
def recorded (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover) :=
  original D d (compiled D d build P)
```

A64, NEW AspisR33Experiment.lean:31:

```lean
def recorded (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover) :=
  original D d (compiled D d build P)
```

### 65. AspisR33.HitMass.annotated

B65, OLD `AspisRec40.HitMass.annotated`, AspisRec40HitMass.lean:56:

```lean
abbrev annotated (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) :=
  recorded D d (BinCompiledRunWordStability.wordsFromRun D) P
```

A65, NEW AspisR33Experiment.lean:36:

```lean
abbrev annotated (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) :=
  recorded D d (BinCompiledRunWordStability.wordsFromRun D) P
```

### 66. AspisR33.HitMass.projected

B66, OLD `AspisRec40.HitMass.projected`, AspisRec40HitMass.lean:60:

```lean
def projected (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment :=
  bind (annotated D d (canon P)) fun v => .done ((v.1.statement,v.1.proof),v.2)
```

A66, NEW AspisR33Experiment.lean:40:

```lean
def projected (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment :=
  bind (annotated D d (canon P)) fun v => .done ((v.1.statement,v.1.proof),v.2)
```

### 67. AspisR33.HitMass.original_eval

B67, OLD `AspisRec40.HitMass.original_eval`, AspisRec40HitMass.lean:64:

```lean
theorem original_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    eval H (original D d P) =
      ((eval H P).1 ++ (eval H (verifier D d (eval H P).2)).1,
        ((eval H P).2,(eval H (verifier D d (eval H P).2)).2))
```

A67, NEW AspisR33Experiment.lean:44:

```lean
theorem original_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    eval H (original D d P) =
      ((eval H P).1 ++ (eval H (verifier D d (eval H P).2)).1,
        ((eval H P).2,(eval H (verifier D d (eval H P).2)).2))
```

### 68. AspisR33.HitMass.compiled_eval

B68, OLD `AspisRec40.HitMass.compiled_eval`, AspisRec40HitMass.lean:71:

```lean
theorem compiled_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words)
    (P : Prover) (H : Bytes → State) :
    eval H (compiled D d build P) =
      let v
```

A68, NEW AspisR33Experiment.lean:51:

```lean
theorem compiled_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words)
    (P : Prover) (H : Bytes → State) :
    eval H (compiled D d build P) =
      let v
```

### 69. AspisR33.HitMass.projected_trace

B69, OLD `AspisRec40.HitMass.projected_trace`, AspisRec40HitMass.lean:80:

```lean
theorem projected_trace (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (projected D d P)).1 = (eval H (original D d (canon P))).1 ++ tail
```

A69, NEW AspisR33Experiment.lean:60:

```lean
theorem projected_trace (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (projected D d P)).1 = (eval H (original D d (canon P))).1 ++ tail
```

### 70. AspisR33.HitMass.verifier_enrich

B70: no OLD constant.

A70, NEW AspisR33Experiment.lean:69:

```lean
theorem verifier_enrich (D : LiteralByteProtocol.Decoder) (d : Decision)
    (w : CanonicalCutEnrichedTranscript.Words) (i : Input) :
    verifier D d (enrich w i) = verifier D d i
```

### 71. AspisR33.HitMass.recorded_eval

B71: no OLD constant.

A71, NEW AspisR33Experiment.lean:74:

```lean
theorem recorded_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words)
    (P : Prover) (H : Bytes → State) :
    eval H (recorded D d build P) =
      let v
```

### 72. AspisR33.HitMass.first_reads

B72: no OLD constant.

A72, NEW AspisR33Experiment.lean:88:

```lean
theorem first_reads (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words)
    (P : Prover) (H : Bytes → State) :
    firstReads emptyTable (eval H (recorded D d build P)).1 =
      firstReads emptyTable (eval H (original D d P)).1
```

### 73. AspisR33.exp

B73, OLD `AspisFailureBound.exp`, AspisFailureBound.lean:48:

```lean
abbrev exp (D : LiteralByteProtocol.Decoder) (P : Prover) :=
  AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P
```

A73, NEW AspisR33Experiment.lean:107:

```lean
def exp (D : LiteralByteProtocol.Decoder) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment := HitMass.projected D dV_aspisR33 P
```

### 74. AspisR33.verifier_issued

B74, OLD `AspisRec40.CallBudgetAspis.verifier_issued`, AspisRec40CallBudgetAspis.lean:27:

```lean
theorem verifier_issued (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof) :
    (eval H (AspisRec40.Decision.verifier D (AspisOneTx.dV_aspis s) pub pf)).1.length ≤ 1111
```

A74, NEW AspisR33Experiment.lean:110:

```lean
theorem verifier_issued (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    (eval H (Decision.verifier D s (dV_aspisR33 s) pub pf)).1.length ≤ 1111
```

### 75. AspisR33.original_length

B75: no OLD constant.

A75, NEW AspisR33Experiment.lean:116:

```lean
theorem original_length (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    (eval H (HitMass.original D dV_aspisR33 P)).1.length ≤ Q+1111
```

### 76. AspisR33.projected_first_reads

B76, OLD `AspisRec40.CallBudgetAspis.projected_first_reads`, AspisRec40CallBudgetAspis.lean:20:

```lean
theorem projected_first_reads (D : LiteralByteProtocol.Decoder)
    (P : OraclePortStoredExperimentC4.Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    firstReads emptyTable (eval H (AspisRec40.HitMass.projected D AspisOneTx.dV_aspis P)).1 ≤
      Q + 1111
```

A76, NEW AspisR33Experiment.lean:123:

```lean
theorem projected_first_reads (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    firstReads emptyTable (eval H (exp D P)).1 ≤ Q+1111
```

### 77. AspisR33.fallback_rejectsR33

B77: no OLD constant.

A77, NEW AspisR33Experiment.lean:136:

```lean
theorem fallback_rejectsR33 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (hf : read33 s (transcriptR33 (pr D) s H pub pf 33) = none) :
    (eval H (Decision.verifier D s (dV_aspisR33 s) pub pf)).2 = false
```

### 78. AspisR33.accepted_derived33

B78: no OLD constant.

A78, NEW AspisR33Experiment.lean:151:

```lean
theorem accepted_derived33 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (hp : AspisOneTx.parseReachedS s
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) s H pub pf 40)) = some p)
    (hq : queries (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) s H pub pf 40))) = some q)
    (hi : OraclePortStoredDecisionDraftC4.input p q (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) s H pub pf 40))) = some i) :
    ∃ c, (transcriptR33 (pr D) s H pub pf 40).rounds[33]? =
      some (claimsMessage (i.data.p1.eval i.data.alpha1)
        (rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
          (QueryResidualBridge.values i.data q)), c)
```

### 79. AspisR33.Run.input

B79, OLD `AspisOneTx.Run.input`, AspisOneTxRun.lean:39:

```lean
abbrev input (P : Prover) (H : Bytes → State) := (eval H P).2
```

A79, NEW AspisR33Run.lean:24:

```lean
abbrev input (P : Prover) (H : Bytes → State) := (eval H P).2
```

### 80. AspisR33.Run.reached40

B80, OLD `AspisOneTx.Run.reached40`, AspisOneTxRun.lean:40:

```lean
abbrev reached40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  LiteralTranscript.erasePrefix
    ((AspisRows40.Protocol.protocol D).transcript H (input P H).statement (input P H).proof 40)
```

A80, NEW AspisR33Run.lean:25:

```lean
abbrev reached40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  LiteralTranscript.erasePrefix
    (transcriptR33 (pr D) (input P H).stored H (input P H).statement (input P H).proof 40)
```

### 81. AspisR33.Run.terminal40

B81, OLD `AspisOneTx.Run.terminal40`, AspisOneTxRun.lean:43:

```lean
abbrev terminal40 (P : Prover) (H : Bytes → State) := LiteralTranscript.erase ((input P H).proof 40)
```

A81, NEW AspisR33Run.lean:28:

```lean
abbrev terminal40 (P : Prover) (H : Bytes → State) := LiteralTranscript.erase ((input P H).proof 40)
```

### 82. AspisR33.Run.run40

B82, OLD `AspisOneTx.Run.run40`, AspisOneTxRun.lean:44:

```lean
abbrev run40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  eval H (AspisRec40.HitMass.original D dV_aspis P)
```

A82, NEW AspisR33Run.lean:29:

```lean
abbrev run40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  eval H (AspisR33.HitMass.original D dV_aspisR33 P)
```

### 83. AspisR33.Run.reached_take33

B83, OLD `AspisOneTx.Run.reached_take33`, AspisOneTxRun.lean:50:

```lean
theorem reached_take33 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    take33 (reached40 D P H) = OraclePortReachedRunC6.reached D P H
```

A83, NEW AspisR33Run.lean:35:

```lean
theorem reached_take33 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    take33 (reached40 D P H) = OraclePortReachedRunC6.reached D P H
```

### 84. AspisR33.Run.accepted40

B84, OLD `AspisOneTx.Run.accepted40`, AspisOneTxRun.lean:60:

```lean
theorem accepted40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (run40 D P H).2.2 = true) :
    (eval H (dV_aspis (input P H).stored (reached40 D P H) (terminal40 P H))).2 = true
```

A84, NEW AspisR33Run.lean:45:

```lean
theorem accepted40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (run40 D P H).2.2 = true) :
    (eval H (dV_aspisR33 (input P H).stored (reached40 D P H) (terminal40 P H))).2 = true
```

### 85. AspisR33.Run.decision_read40

B85, OLD `AspisOneTx.Run.decision_read40`, AspisOneTxRun.lean:70:

```lean
theorem decision_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (a : Bytes) (read : Read (eval H (dV_aspis (input P H).stored
      (reached40 D P H) (terminal40 P H))).1 a) : Read (run40 D P H).1 a
```

A85, NEW AspisR33Run.lean:55:

```lean
theorem decision_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (a : Bytes) (read : Read (eval H (dV_aspisR33 (input P H).stored
      (reached40 D P H) (terminal40 P H))).1 a) : Read (run40 D P H).1 a
```

### 86. AspisR33.Run.slots_read40

B86, OLD `AspisOneTx.Run.slots_read40`, AspisOneTxRun.lean:82:

```lean
theorem slots_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (run40 D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) :
    ∀ a, Read (eval H (verifyMergedAll p q)).1 a → Read (run40 D P H).1 a
```

A86, NEW AspisR33Run.lean:67:

```lean
theorem slots_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (run40 D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) :
    ∀ a, Read (eval H (verifyMergedAll p q)).1 a → Read (run40 D P H).1 a
```

### 87. AspisR33.Run.consistent40

B87, OLD `AspisOneTx.Run.consistent40`, AspisOneTxRun.lean:97:

```lean
theorem consistent40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    ∀ a ∈ (run40 D P H).1, a.2 = H a.1
```

A87, NEW AspisR33Run.lean:82:

```lean
theorem consistent40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    ∀ a ∈ (run40 D P H).1, a.2 = H a.1
```

### 88. AspisR33.Run.distinct_bound40

B88, OLD `AspisOneTx.Run.distinct_bound40`, AspisOneTxRun.lean:101:

```lean
theorem distinct_bound40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    firstReads emptyTable (run40 D P H).1 ≤ Q+1111
```

A88, NEW AspisR33Run.lean:86:

```lean
theorem distinct_bound40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    firstReads emptyTable (run40 D P H).1 ≤ Q+1111
```

### 89. AspisR33.Run.chain_reads40

B89, OLD `AspisOneTx.Run.chain_reads40`, AspisOneTxRun.lean:119:

```lean
theorem chain_reads40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (j : Nat) (hj : j < 40) (a : Bytes)
    (ha : a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H (input P H).statement
      (input P H).proof j).toProgram).1.map Prod.fst) :
    a ∈ (run40 D P H).1.map Prod.fst
```

A89, NEW AspisR33Run.lean:104:

```lean
theorem chain_reads40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (j : Nat) (hj : j < 33) (a : Bytes)
    (ha : a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H (input P H).statement
      (input P H).proof j).toProgram).1.map Prod.fst) :
    a ∈ (run40 D P H).1.map Prod.fst
```

### 90. AspisR33.Run.transcript_eq_of_chains

B90, OLD `AspisOneTx.Run.transcript_eq_of_chains`, AspisOneTxRun.lean:138:

```lean
theorem transcript_eq_of_chains (D : LiteralByteProtocol.Decoder) (H H' : Bytes → State)
    (x : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    ∀ n, (∀ j, j < n → ∀ a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf j).toProgram).1.map
      Prod.fst, H' a = H a) →
      (LiteralByteProtocol.protocol D).transcript H' x pf n =
        (LiteralByteProtocol.protocol D).transcript H x pf n
  | 0, _ => rfl
  | n + 1, h => by
      have hp
```

A90, NEW AspisR33Run.lean:128:

```lean
theorem transcript_eq_of_chains (D : LiteralByteProtocol.Decoder) (H H' : Bytes → State)
    (x : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    ∀ n, (∀ j, j < n → ∀ a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf j).toProgram).1.map
      Prod.fst, H' a = H a) →
      (LiteralByteProtocol.protocol D).transcript H' x pf n =
        (LiteralByteProtocol.protocol D).transcript H x pf n
  | 0, _ => rfl
  | n + 1, h => by
      have hp
```

### 91. AspisR33.Run.view_run40

B91, OLD `AspisOneTx.Run.view_run40`, AspisOneTxRun.lean:162:

```lean
theorem view_run40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    view (run40 D P H) = ((run40 D P H).1,
      (((input P H).statement,(input P H).proof),(run40 D P H).2.2))
```

A91, NEW AspisR33Run.lean:152:

```lean
theorem view_run40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    view (run40 D P H) = ((run40 D P H).1,
      (((input P H).statement,(input P H).proof),(run40 D P H).2.2))
```

### 92. AspisR33.Run.frame_eq40

B92, OLD `AspisOneTx.Run.frame_eq40`, AspisOneTxRun.lean:168:

```lean
theorem frame_eq40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (hn : n ≤ 40) :
    RawCutWordsFromView.frameFromView D (view (run40 D P H)) n =
      RawCutWordsFromView.frame D H (input P H).statement (input P H).proof n
```

A92, NEW AspisR33Run.lean:158:

```lean
theorem frame_eq40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (hn : n ≤ 33) :
    RawCutWordsFromView.frameFromView D (view (run40 D P H)) n =
      RawCutWordsFromView.frame D H (input P H).statement (input P H).proof n
```

### 93. AspisR33.Run.firstCell_mem40

B93, OLD `AspisOneTx.Run.firstCell_mem40`, AspisOneTxRun.lean:178:

```lean
theorem firstCell_mem40 (H : Bytes → State)
    (s : Sampler Bytes State LiteralTranscript.Challenge) (a : Bytes)
    (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst
```

A93, NEW AspisR33Run.lean:168:

```lean
theorem firstCell_mem40 (H : Bytes → State)
    (s : Sampler Bytes State LiteralTranscript.Challenge) (a : Bytes)
    (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst
```

### 94. AspisR33.Run.frame_read40

B94, OLD `AspisOneTx.Run.frame_read40`, AspisOneTxRun.lean:194:

```lean
theorem frame_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (row : Nat) (bound : row < 40) :
    Read (run40 D P H).1 (RawCutWordsFromView.frameFromView D (view (run40 D P H)) row)
```

A94, NEW AspisR33Run.lean:184:

```lean
theorem frame_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (row : Nat) (bound : row < 33) :
    Read (run40 D P H).1 (RawCutWordsFromView.frameFromView D (view (run40 D P H)) row)
```

### 95. AspisR33.Run.frames40

B95, OLD `AspisOneTx.Run.frames40`, AspisOneTxRun.lean:224:

```lean
abbrev frames40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (k : Fin 3) : Bytes :=
  RawCutWordsFromView.frameFromView D (view (run40 D P H)) (OraclePortReachedRootsC6.frameRow k)
```

A95, NEW AspisR33Run.lean:214:

```lean
abbrev frames40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (k : Fin 3) : Bytes :=
  RawCutWordsFromView.frameFromView D (view (run40 D P H)) (OraclePortReachedRootsC6.frameRow k)
```

### 96. AspisR33.Run.targets40

B96, OLD `AspisOneTx.Run.targets40`, AspisOneTxRun.lean:227:

```lean
theorem targets40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (run40 D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) :
    ∀ k : Fin 3, BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k)
      (frames40 D P H k) = some (committedRoot p k.val)
```

A96, NEW AspisR33Run.lean:217:

```lean
theorem targets40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (run40 D P H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) :
    ∀ k : Fin 3, BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k)
      (frames40 D P H k) = some (committedRoot p k.val)
```

### 97. AspisR33.Run.maps_eq_builder40

B97, OLD `AspisOneTx.Run.maps_eq_builder40`, AspisOneTxRun.lean:308:

```lean
theorem maps_eq_builder40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (p : Parsed) (targets : ∀ k : Fin 3, BinRawByteCollisionTargets.pred
      (OraclePortReachedRootsC6.selectors k) (frames40 D P H k) = some (committedRoot p k.val)) :
    OraclePortFrozenOrderChecks.maps (run40 D P H).1 (frames40 D P H) p =
      BinCompiledRunWordStability.wordsFromRun D (view (run40 D P H))
```

A97, NEW AspisR33Run.lean:298:

```lean
theorem maps_eq_builder40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (p : Parsed) (targets : ∀ k : Fin 3, BinRawByteCollisionTargets.pred
      (OraclePortReachedRootsC6.selectors k) (frames40 D P H k) = some (committedRoot p k.val)) :
    OraclePortFrozenOrderChecks.maps (run40 D P H).1 (frames40 D P H) p =
      BinCompiledRunWordStability.wordsFromRun D (view (run40 D P H))
```

### 98. AspisR33.Run.accepted_checks40

B98, OLD `AspisOneTx.Run.accepted_checks40`, AspisOneTxRun.lean:332:

```lean
theorem accepted_checks40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (accepted : (run40 D P H).2.2 = true)
    (clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (Q+1111)) emptyTable (run40 D P H).1) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      Nonempty (AspisChecks decodePairS (reached40 D P H).statement
        (OraclePortReaderPlumbingC6.reword
          (BinCompiledRunWordStability.wordsFromRun D (view (run40 D P H)))
          (OraclePortStoredDecisionDraftC4.typedRows p q (reached40 D P H))))
```

A98, NEW AspisR33Run.lean:322:

```lean
theorem accepted_checks40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (accepted : (run40 D P H).2.2 = true)
    (clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (Q+1111)) emptyTable (run40 D P H).1) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      Nonempty (AspisChecksR33 (reached40 D P H).statement
        (OraclePortReaderPlumbingC6.reword
          (BinCompiledRunWordStability.wordsFromRun D (view (run40 D P H)))
          (OraclePortStoredDecisionDraftC4.typedRows p q (reached40 D P H))))
```

### 99. AspisR33.Checked.output40

B99, OLD `AspisOneTx.Checked.output40`, AspisOneTxCheckedAcceptance.lean:40:

```lean
abbrev output40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) :=
  (eval H (AspisRec40.HitMass.annotated D d P)).2.1
```

A99, NEW AspisR33CheckedAcceptance.lean:24:

```lean
abbrev output40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) :=
  (eval H (AspisR33.HitMass.annotated D d P)).2.1
```

### 100. AspisR33.Checked.rows40

B100, OLD `AspisOneTx.Checked.rows40`, AspisOneTxCheckedAcceptance.lean:42:

```lean
abbrev rows40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) :=
  ((AspisRows40.Protocol.protocol D).transcript H
    (output40 D d P H).statement (output40 D d P H).proof 40).rounds
```

A100, NEW AspisR33CheckedAcceptance.lean:26:

```lean
abbrev rows40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) :=
  (transcriptR33 (pr D) (output40 D d P H).stored H
    (output40 D d P H).statement (output40 D d P H).proof 40).rounds
```

### 101. AspisR33.Checked.verifier_enrich40

B101, OLD `AspisOneTx.Checked.verifier_enrich40`, AspisOneTxCheckedAcceptance.lean:48:

```lean
theorem verifier_enrich40 (D : LiteralByteProtocol.Decoder) (d : Decision) (w : Words) (i : Input) :
    AspisRec40.HitMass.verifier D d (enrich w i) = AspisRec40.HitMass.verifier D d i
```

A101, NEW AspisR33CheckedAcceptance.lean:32:

```lean
theorem verifier_enrich40 (D : LiteralByteProtocol.Decoder) (d : Decision) (w : Words) (i : Input) :
    AspisR33.HitMass.verifier D d (enrich w i) = AspisR33.HitMass.verifier D d i
```

### 102. AspisR33.Checked.recorded_eval40

B102, OLD `AspisOneTx.Checked.recorded_eval40`, AspisOneTxCheckedAcceptance.lean:52:

```lean
theorem recorded_eval40 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : Prover) (H : Bytes → State) :
    eval H (AspisRec40.HitMass.recorded D d build P) =
      let v
```

A102, NEW AspisR33CheckedAcceptance.lean:36:

```lean
theorem recorded_eval40 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : Prover) (H : Bytes → State) :
    eval H (AspisR33.HitMass.recorded D d build P) =
      let v
```

### 103. AspisR33.Checked.original_view40

B103, OLD `AspisOneTx.Checked.original_view40`, AspisOneTxCheckedAcceptance.lean:66:

```lean
theorem original_view40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) :
    view (eval H (AspisRec40.HitMass.original D d P)) =
      eval H (AspisRec40.Decision.original D (d (eval H P).2.stored)
        (OraclePortStoredProjectionC4.project P))
```

A103, NEW AspisR33CheckedAcceptance.lean:50:

```lean
theorem original_view40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) :
    view (eval H (AspisR33.HitMass.original D d P)) =
      eval H (AspisR33.Decision.original D (eval H P).2.stored (d (eval H P).2.stored)
        (OraclePortStoredProjectionC4.project P))
```

### 104. AspisR33.Checked.recorded_view40

B104, OLD `AspisOneTx.Checked.recorded_view40`, AspisOneTxCheckedAcceptance.lean:74:

```lean
theorem recorded_view40 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : Prover) (H : Bytes → State) :
    view (eval H (AspisRec40.HitMass.recorded D d build P)) =
      eval H (AspisRec40.Decision.annotated D (d (eval H P).2.stored) build
        (OraclePortStoredProjectionC4.project P))
```

A104, NEW AspisR33CheckedAcceptance.lean:58:

```lean
theorem recorded_view40 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : Prover) (H : Bytes → State) :
    view (eval H (AspisR33.HitMass.recorded D d build P)) =
      eval H (AspisR33.Decision.annotated D (eval H P).2.stored (d (eval H P).2.stored) build
        (OraclePortStoredProjectionC4.project P))
```

### 105. AspisR33.Checked.original_fixed40

B105, OLD `AspisOneTx.Checked.original_fixed40`, AspisOneTxCheckedAcceptance.lean:90:

```lean
theorem original_fixed40 (D : LiteralByteProtocol.Decoder) (d : Decision) (s : Bytes) (P : Prover)
    (H : Bytes → State) :
    view (eval H (AspisRec40.HitMass.original D d (canon (OraclePortStoredReductionC7.fixStored s P)))) =
      eval H (AspisRec40.Decision.original D (d s) (OraclePortStoredReductionC7.pairProver s P))
```

A105, NEW AspisR33CheckedAcceptance.lean:71:

```lean
theorem original_fixed40 (D : LiteralByteProtocol.Decoder) (d : Decision) (s : Bytes) (P : Prover)
    (H : Bytes → State) :
    view (eval H (AspisR33.HitMass.original D d (canon (OraclePortStoredReductionC7.fixStored s P)))) =
      eval H (AspisR33.Decision.original D s (d s) (OraclePortStoredReductionC7.pairProver s P))
```

### 106. AspisR33.Checked.annotated_fixed40

B106, OLD `AspisOneTx.Checked.annotated_fixed40`, AspisOneTxCheckedAcceptance.lean:97:

```lean
theorem annotated_fixed40 (D : LiteralByteProtocol.Decoder) (d : Decision) (s : Bytes) (P : Prover)
    (H : Bytes → State) :
    view (eval H (AspisRec40.HitMass.annotated D d (canon (OraclePortStoredReductionC7.fixStored s P)))) =
      eval H (AspisRec40.Decision.recorded D (d s) (OraclePortStoredReductionC7.pairProver s P))
```

A106, NEW AspisR33CheckedAcceptance.lean:78:

```lean
theorem annotated_fixed40 (D : LiteralByteProtocol.Decoder) (d : Decision) (s : Bytes) (P : Prover)
    (H : Bytes → State) :
    view (eval H (AspisR33.HitMass.annotated D d (canon (OraclePortStoredReductionC7.fixStored s P)))) =
      eval H (AspisR33.Decision.recorded D s (d s) (OraclePortStoredReductionC7.pairProver s P))
```

### 107. AspisR33.Checked.message_idem

B107, OLD `AspisOneTx.Checked.message_idem`, AspisOneTxCheckedAcceptance.lean:106:

```lean
theorem message_idem (i : Nat) (m : LiteralTranscript.Message) :
    R16CanonReduction.message i (R16CanonReduction.message i m) = R16CanonReduction.message i m
```

A107, NEW AspisR33CheckedAcceptance.lean:87:

```lean
theorem message_idem (i : Nat) (m : LiteralTranscript.Message) :
    R16CanonReduction.message i (R16CanonReduction.message i m) = R16CanonReduction.message i m
```

### 108. AspisR33.Checked.canonical_valid40

B108, OLD `AspisOneTx.Checked.canonical_valid40`, AspisOneTxCheckedAcceptance.lean:111:

```lean
theorem canonical_valid40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (run40 D (canon P) H).2.2 = true) :
    ∀ row, row < 33 → LiteralTranscript.valid row ((Run.input (canon P) H).proof row)
```

A108, NEW AspisR33CheckedAcceptance.lean:92:

```lean
theorem canonical_valid40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (run40 D (canon P) H).2.2 = true) :
    ∀ row, row < 33 → LiteralTranscript.valid row ((AspisR33.Run.input (canon P) H).proof row)
```

### 109. AspisR33.Checked.restore_canon_late

B109, OLD `AspisOneTx.Checked.restore_canon_late`, AspisOneTxCheckedAcceptance.lean:127:

```lean
theorem restore_canon_late (w : Words) (n : Nat) (h2 : n ≠ 2) (h30 : n ≠ 30)
    (m : LiteralTranscript.Message) :
    restore w n (LiteralTranscript.erase (R16CanonReduction.message n m)) =
      enrichMessage w (R16CanonReduction.message n m)
```

A109, NEW AspisR33CheckedAcceptance.lean:108:

```lean
theorem restore_canon_late (w : Words) (n : Nat) (h2 : n ≠ 2) (h30 : n ≠ 30)
    (m : LiteralTranscript.Message) :
    restore w n (LiteralTranscript.erase (R16CanonReduction.message n m)) =
      enrichMessage w (R16CanonReduction.message n m)
```

### 110. AspisR33.Checked.rows_gen

B110, OLD `AspisOneTx.Checked.rows_gen`, AspisOneTxCheckedAcceptance.lean:136:

```lean
theorem rows_gen (p : Parsed) (q : Fin 22 → Fin 262144) (w : Words) (P : LiteralTranscript.Prefix)
    (ok : ∀ n (bound : n < P.rounds.length),
      restore w n (LiteralTranscript.erase (P.rounds[n]'bound).1) = enrichMessage w (P.rounds[n]'bound).1) :
    reword w (typedRows p q (LiteralTranscript.erasePrefix P)) = enrichRounds w P.rounds
```

A110, NEW AspisR33CheckedAcceptance.lean:117:

```lean
theorem rows_gen (p : Parsed) (q : Fin 22 → Fin 262144) (w : Words) (P : LiteralTranscript.Prefix)
    (ok : ∀ n (bound : n < P.rounds.length),
      restore w n (LiteralTranscript.erase (P.rounds[n]'bound).1) = enrichMessage w (P.rounds[n]'bound).1) :
    reword w (typedRows p q (LiteralTranscript.erasePrefix P)) = enrichRounds w P.rounds
```

### 111. AspisR33.Checked.ok_gen

B111, OLD `AspisOneTx.Checked.ok_gen`, AspisOneTxCheckedAcceptance.lean:152:

```lean
theorem ok_gen (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (w : Words)
    (valid : ∀ row, row < 33 → LiteralTranscript.valid row (pf row))
    (late : ∀ n, 33 ≤ n → ∃ m, pf n = R16CanonReduction.message n m) :
    ∀ n (bound : n < ((LiteralByteProtocol.protocol D).transcript H pub pf 40).rounds.length),
      restore w n (LiteralTranscript.erase
        (((LiteralByteProtocol.protocol D).transcript H pub pf 40).rounds[n]'bound).1) =
      enrichMessage w (((LiteralByteProtocol.protocol D).transcript H pub pf 40).rounds[n]'bound).1
```

A111, NEW AspisR33CheckedAcceptance.lean:133:

```lean
theorem ok_gen (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (w : Words)
    (valid : ∀ row, row < 33 → LiteralTranscript.valid row (pf row))
    (late : ∀ n, 34 ≤ n → ∃ m, pf n = R16CanonReduction.message n m) :
    ∀ n (bound : n < (transcriptR33 (pr D) stored H pub pf 40).rounds.length),
      restore w n (LiteralTranscript.erase
        ((transcriptR33 (pr D) stored H pub pf 40).rounds[n]'bound).1) =
      enrichMessage w ((transcriptR33 (pr D) stored H pub pf 40).rounds[n]'bound).1
```

### 112. AspisR33.Checked.rows_eq40

B112, OLD `AspisOneTx.Checked.rows_eq40`, AspisOneTxCheckedAcceptance.lean:174:

```lean
theorem rows_eq40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (run40 D (canon P) H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144) :
    reword (BinCompiledRunWordStability.wordsFromRun D (view (run40 D (canon P) H)))
      (typedRows p q (reached40 D (canon P) H)) = rows40 D dV_aspis (canon P) H
```

A112, NEW AspisR33CheckedAcceptance.lean:160:

```lean
theorem rows_eq40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (run40 D (canon P) H).2.2 = true) (p : Parsed) (q : Fin 22 → Fin 262144) :
    reword (BinCompiledRunWordStability.wordsFromRun D (view (run40 D (canon P) H)))
      (typedRows p q (reached40 D (canon P) H)) = rows40 D dV_aspisR33 (canon P) H
```

### 113. AspisR33.Checked.output_statement40

B113, OLD `AspisOneTx.Checked.output_statement40`, AspisOneTxCheckedAcceptance.lean:204:

```lean
theorem output_statement40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (output40 D dV_aspis (canon P) H).statement = (reached40 D (canon P) H).statement
```

A113, NEW AspisR33CheckedAcceptance.lean:185:

```lean
theorem output_statement40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (output40 D dV_aspisR33 (canon P) H).statement = (reached40 D (canon P) H).statement
```

### 114. AspisR33.Checked.accepted_checks_canon40

B114, OLD `AspisOneTx.Checked.accepted_checks_canon40`, AspisOneTxCheckedAcceptance.lean:216:

```lean
theorem accepted_checks_canon40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (accepted : (run40 D (canon P) H).2.2 = true)
    (clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (Q+1111)) emptyTable (run40 D (canon P) H).1) :
    Nonempty (AspisChecks decodePairS (output40 D dV_aspis (canon P) H).statement
      (rows40 D dV_aspis (canon P) H))
```

A114, NEW AspisR33CheckedAcceptance.lean:197:

```lean
theorem accepted_checks_canon40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (accepted : (run40 D (canon P) H).2.2 = true)
    (clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (Q+1111)) emptyTable (run40 D (canon P) H).1) :
    Nonempty (AspisChecksR33 (output40 D dV_aspisR33 (canon P) H).statement
      (rows40 D dV_aspisR33 (canon P) H))
```

### 115. AspisR33.Checked.CheckedAcceptanceC4_40

B115, OLD `AspisOneTx.Checked.CheckedAcceptanceC4_40`, AspisOneTxCheckedAcceptance.lean:234:

```lean
def CheckedAcceptanceC4_40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (Q : Nat) : Prop :=
  ∀ H : Bytes → State,
    ¬ RecordedBinaryExperimentBin.binaryCollision Q (view (eval H (AspisRec40.HitMass.annotated D d P))) →
    (eval H (AspisRec40.HitMass.original D d P)).2.2 = true →
    Nonempty (AspisChecks decodePairS (output40 D d P H).statement (rows40 D d P H))
```

A115, NEW AspisR33CheckedAcceptance.lean:215:

```lean
def CheckedAcceptanceC4_40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (Q : Nat) : Prop :=
  ∀ H : Bytes → State,
    ¬ RecordedBinaryExperimentBin.binaryCollision Q (view (eval H (AspisR33.HitMass.annotated D d P))) →
    (eval H (AspisR33.HitMass.original D d P)).2.2 = true →
    Nonempty (AspisChecksR33 (output40 D d P H).statement (rows40 D d P H))
```

### 116. AspisR33.Checked.original_clean40

B116, OLD `AspisOneTx.Checked.original_clean40`, AspisOneTxCheckedAcceptance.lean:240:

```lean
theorem original_clean40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) (Q : Nat)
    (clean : ¬ RecordedBinaryExperimentBin.binaryCollision Q
      (view (eval H (AspisRec40.HitMass.annotated D d P)))) :
    ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (eval H (AspisRec40.HitMass.original D d P)).1
```

A116, NEW AspisR33CheckedAcceptance.lean:221:

```lean
theorem original_clean40 (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) (Q : Nat)
    (clean : ¬ RecordedBinaryExperimentBin.binaryCollision Q
      (view (eval H (AspisR33.HitMass.annotated D d P)))) :
    ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (eval H (AspisR33.HitMass.original D d P)).1
```

### 117. AspisR33.Checked.checked_acceptance40

B117, OLD `AspisOneTx.Checked.checked_acceptance40`, AspisOneTxCheckedAcceptance.lean:253:

```lean
theorem checked_acceptance40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    CheckedAcceptanceC4_40 D dV_aspis (canon P) (Q+1111)
```

A117, NEW AspisR33CheckedAcceptance.lean:234:

```lean
theorem checked_acceptance40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    CheckedAcceptanceC4_40 D dV_aspisR33 (canon P) (Q+1111)
```

### 118. AspisR33.Checked.compiledRows40

B118, OLD `AspisRec40.CleanStatement.compiledRows40`, AspisRec40CleanStatement.lean:33:

```lean
abbrev compiledRows40 (D : LiteralByteProtocol.Decoder) (dO : OracleDecisionFeasibilityCore.Decision)
    (P : RawCutProverCompiler.Prover) (H : Bytes → State) :=
  ((AspisRows40.Protocol.protocol D).transcript H
    (eval H (AspisRec40.Decision.recorded D dO P)).2.1.1
    (eval H (AspisRec40.Decision.recorded D dO P)).2.1.2 40).rounds
```

A118, NEW AspisR33CheckedAcceptance.lean:243:

```lean
abbrev compiledRows40 (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover)
    (H : Bytes → State) :=
  (transcriptR33 (pr D) s H
    (eval H (Decision.recorded D s d P)).2.1.1
    (eval H (Decision.recorded D s d P)).2.1.2 40).rounds
```

### 119. AspisR33.Checked.CheckedAcceptance40

B119, OLD `AspisRec40.CleanStatement.CheckedAcceptance40`, AspisRec40CleanStatement.lean:40:

```lean
def CheckedAcceptance40 (D : LiteralByteProtocol.Decoder)
    (dO : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) (Q : Nat) : Prop :=
  ∀ H : Bytes → State,
    ¬ RecordedBinaryExperimentBin.binaryCollision Q (eval H (AspisRec40.Decision.recorded D dO P)) →
    FS2.accepts (eval H (AspisRec40.Decision.original D dO P)) →
    Nonempty (AspisAcceptance.AspisChecks AspisOneTx.decodePairS
      (eval H (AspisRec40.Decision.recorded D dO P)).2.1.1 (compiledRows40 D dO P H))
```

A119, NEW AspisR33CheckedAcceptance.lean:250:

```lean
def CheckedAcceptance40 (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) (Q : Nat) : Prop :=
  ∀ H : Bytes → State,
    ¬ RecordedBinaryExperimentBin.binaryCollision Q (eval H (Decision.recorded D s d P)) →
    FS2.accepts (eval H (Decision.original D s d P)) →
    Nonempty (AspisChecksR33 (eval H (Decision.recorded D s d P)).2.1.1
      (compiledRows40 D s d P H))
```

### 120. AspisR33.Checked.fibre_checks40

B120, OLD `AspisOneTx.Checked.fibre_checks40`, AspisOneTxCheckedAcceptance.lean:262:

```lean
theorem fibre_checks40 (D : LiteralByteProtocol.Decoder) (s : Bytes) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    AspisRec40.CleanStatement.CheckedAcceptance40 D (dV_aspis s)
      (OraclePortStoredReductionC7.pairProver s P) (Q+1111)
```

A120, NEW AspisR33CheckedAcceptance.lean:258:

```lean
theorem fibre_checks40 (D : LiteralByteProtocol.Decoder) (s : Bytes) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    CheckedAcceptance40 D s (dV_aspisR33 s)
      (OraclePortStoredReductionC7.pairProver s P) (Q+1111)
```

### 121. AspisR33.SameInput33

B121: no OLD constant.

A121, NEW AspisR33IgnoredSlot.lean:20:

```lean
def SameInput33 (i j : Input) : Prop :=
  i.stored = j.stored ∧ i.statement = j.statement ∧ ∀ n, n ≠ 33 → i.proof n = j.proof n
```

### 122. AspisR33.SameView33

B122: no OLD constant.

A122, NEW AspisR33IgnoredSlot.lean:23:

```lean
def SameView33 (v v' : RawCutProverCompiler.RunView) : Prop :=
  v.1 = v'.1 ∧ v.2.1.1 = v'.2.1.1 ∧
    (∀ n, n ≠ 33 → v.2.1.2 n = v'.2.1.2 n) ∧ v.2.2 = v'.2.2
```

### 123. AspisR33.r1_chain_ignore33

B123: no OLD constant.

A123, NEW AspisR33IgnoredSlot.lean:27:

```lean
theorem r1_chain_ignore33 (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (n : Nat) (hn : n < 33) :
    (LiteralByteProtocol.protocol D).chain H pub pf n =
      (LiteralByteProtocol.protocol D).chain H pub pf' n
```

### 124. AspisR33.builder_congr

B124: no OLD constant.

A124, NEW AspisR33IgnoredSlot.lean:43:

```lean
theorem builder_congr (D : LiteralByteProtocol.Decoder) (v v' : RawCutProverCompiler.RunView)
    (h : SameView33 v v') :
    BinCompiledRunWordStability.wordsFromRun D v = BinCompiledRunWordStability.wordsFromRun D v'
```

### 125. AspisR33.extractor_words_congr

B125: no OLD constant.

A125, NEW AspisR33IgnoredSlot.lean:54:

```lean
theorem extractor_words_congr (v v' : RawCutProverCompiler.RunView) (h : SameView33 v v') :
    RawCutWordsFromRunExecutableBin.wordsFromRun v = RawCutWordsFromRunExecutableBin.wordsFromRun v'
```

### 126. AspisR33.extractor_input_congr

B126: no OLD constant.

A126, NEW AspisR33IgnoredSlot.lean:73:

```lean
theorem extractor_input_congr (v v' : RawCutProverCompiler.RunView) (h : SameView33 v v') :
    v.2.1.1 = v'.2.1.1 ∧
    RawCutWordsFromRunExecutableBin.initialWordsFromRun v =
      RawCutWordsFromRunExecutableBin.initialWordsFromRun v' ∧
    RawCutWordsFromRunExecutableBin.finalWordFromRun v =
      RawCutWordsFromRunExecutableBin.finalWordFromRun v'
```

### 127. AspisR33.verifier_input_congr

B127: no OLD constant.

A127, NEW AspisR33IgnoredSlot.lean:86:

```lean
theorem verifier_input_congr (D : LiteralByteProtocol.Decoder) (d : Decision)
    (i j : Input) (h : SameInput33 i j) : HitMass.verifier D d i = HitMass.verifier D d j
```

### 128. AspisR33.original_ignore33

B128: no OLD constant.

A128, NEW AspisR33IgnoredSlot.lean:94:

```lean
theorem original_ignore33 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P P' : Prover) (H : Bytes → State)
    (ht : (eval H P).1 = (eval H P').1)
    (hi : SameInput33 (eval H P).2 (eval H P').2) :
    SameView33 (view (eval H (HitMass.original D d P)))
      (view (eval H (HitMass.original D d P')))
```

### 129. AspisR33.recorded_ignore33

B129: no OLD constant.

A129, NEW AspisR33IgnoredSlot.lean:104:

```lean
theorem recorded_ignore33 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P P' : Prover) (H : Bytes → State)
    (ht : (eval H P).1 = (eval H P').1)
    (hi : SameInput33 (eval H P).2 (eval H P').2) :
    SameView33 (view (eval H (HitMass.annotated D d P)))
      (view (eval H (HitMass.annotated D d P')))
```

### 130. AspisR33.exp_ignore33

B130: no OLD constant.

A130, NEW AspisR33IgnoredSlot.lean:128:

```lean
theorem exp_ignore33 (D : LiteralByteProtocol.Decoder) (P P' : Prover) (H : Bytes → State)
    (ht : (eval H P).1 = (eval H P').1)
    (hi : SameInput33 (eval H P).2 (eval H P').2) :
    SameView33 (eval H (exp D P)) (eval H (exp D P'))
```

### 131. AspisR33.exp_extractor_input_ignore33

B131: no OLD constant.

A131, NEW AspisR33IgnoredSlot.lean:140:

```lean
theorem exp_extractor_input_ignore33 (D : LiteralByteProtocol.Decoder) (P P' : Prover)
    (H : Bytes → State) (ht : (eval H P).1 = (eval H P').1)
    (hi : SameInput33 (eval H P).2 (eval H P').2) :
    (eval H (exp D P)).2.1.1 = (eval H (exp D P')).2.1.1 ∧
    RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H (exp D P)) =
      RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H (exp D P')) ∧
    RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H (exp D P)) =
      RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H (exp D P'))
```

### 132. AspisR33.replaceSlot33

B132: no OLD constant.

A132, NEW AspisR33IgnoredSlot.lean:151:

```lean
def replaceSlot33 (m : LiteralTranscript.Message) (P : Prover) : Prover :=
  bind P fun i => .done { i with proof := fun n => if n = 33 then m else i.proof n }
```

### 133. AspisR33.exp_replaceSlot33

B133: no OLD constant.

A133, NEW AspisR33IgnoredSlot.lean:154:

```lean
theorem exp_replaceSlot33 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (m : LiteralTranscript.Message) (H : Bytes → State) :
    SameView33 (eval H (exp D P)) (eval H (exp D (replaceSlot33 m P)))
```

### 134. AspisR33.exp_replaceSlot33_extractor

B134: no OLD constant.

A134, NEW AspisR33IgnoredSlot.lean:166:

```lean
theorem exp_replaceSlot33_extractor (D : LiteralByteProtocol.Decoder) (P : Prover)
    (m : LiteralTranscript.Message) (H : Bytes → State) :
    (eval H (exp D P)).2.1.1 = (eval H (exp D (replaceSlot33 m P))).2.1.1 ∧
    RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H (exp D P)) =
      RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H (exp D (replaceSlot33 m P))) ∧
    RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H (exp D P)) =
      RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H (exp D (replaceSlot33 m P)))
```

### 135. AspisR33.accepted_run_pair33

B135: no OLD constant.

A135, NEW AspisR33Acceptance.lean:19:

```lean
theorem accepted_run_pair33 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (accepted : (eval H (Decision.verifier D s (dV_aspisR33 s) pub pf)).2 = true) :
    let T
```

## Complete elaborated NEW statements and final axioms audit

Target AspisR33Phase2BAudit, receipt R33-2b-audit-2; exit 0. Imports cached
focused objects, prints types and dependency axioms; no manifest replay.
This appendix includes all named new declarations, not just the headline ones.

```text
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/r33/out:/home/dombarker/project-offloads/future-version-20261111/x3/map4-old/out:/home/dombarker/project-offloads/future-version-20261111/x3/l187-carried4:/home/dombarker/project-offloads/codex-cx-replay-l187-20261109/base_ref
Lean (version 4.32.0, x86_64-unknown-linux-gnu, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Release)
04d4f10d2ed5b99207c37bf8bb9b311e815d3a3b59b1d60f9e782ec6ecdad7af  src/AspisR33Phase2BAudit.lean
AspisR33.FinalPartR33 : AspisAcceptance.Rounds →
  AspisR1.MatchingSupport.Data AspisAcceptance.EW → (Fin 22 → Fin 262144) → AspisAcceptance.KQ → Prop
'AspisR33.FinalPartR33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.verifySR33 : AspisAcceptance.Rounds → AspisR1.RecordedBinaryExperimentBin.SourceInputs → Bool
'AspisR33.verifySR33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.verifySR33_accepted : ∀ (rs : AspisAcceptance.Rounds) (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
  AspisR33.verifySR33 rs i = true →
    AspisR1.LiteralMatchingData.read (List.take 33 rs) = some i.data ∧
      AspisOneTx.Boundaries i.data ∧
        AspisR1.R3SemanticRemainingJoins.EquationEndpoint i.decoded (List.take 33 rs) i.data ∧
          ∀ (q : Fin 22 → Fin 262144),
            AspisR1.LiteralQueryRead.decode i.queryBytes = some q →
              AspisAcceptance.FirstBatch AspisR1.LiteralOpeningView.eK (AspisR1.SelectedChallengeMap.rhoOf i.rho) i.data
                  q ∧
                AspisR33.FinalPartR33 rs i.data q (AspisR1.SelectedChallengeMap.rhoOf i.rho)
'AspisR33.verifySR33_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.arithmeticSR33 : AspisR1.OraclePortCompactDraft.Parsed →
  (Fin 22 → Fin 262144) → AspisR1.RawCutTranscriptRun.ErasedPrefix → Bool
'AspisR33.arithmeticSR33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.dV_aspisR33 : AspisR1.OraclePortStoredExperimentC4.Decision
'AspisR33.dV_aspisR33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.accepted_detailsSR33 : ∀ (stored : AspisV8R19.DuplexFrames.Bytes)
  (tr : AspisR1.RawCutTranscriptRun.ErasedPrefix) (m : AspisR1.RawCutTranscriptRun.ErasedMessage)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.dV_aspisR33 stored tr m)).2 = true →
    AspisR1.OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧
      tr.rounds.length = 40 ∧
        ∃ p q i,
          AspisOneTx.parseReachedS stored tr = some p ∧
            AspisR1.OraclePortSelectedDraft.queries (AspisOneTx.take33 tr) = some q ∧
              (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll p q)).2 = true ∧
                AspisR1.OraclePortStoredDecisionDraftC4.input p q (AspisOneTx.take33 tr) = some i ∧
                  AspisR33.verifySR33 (AspisR1.OraclePortStoredDecisionDraftC4.typedRows p q tr) i = true
'AspisR33.accepted_detailsSR33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.decision_budgetSR33 : ∀ (stored : AspisV8R19.DuplexFrames.Bytes)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (tr : AspisR1.RawCutTranscriptRun.ErasedPrefix) (m : AspisR1.RawCutTranscriptRun.ErasedMessage),
  (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.dV_aspisR33 stored tr m)).1.length ≤ 975
'AspisR33.decision_budgetSR33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.decision_budget_r1R33 : AspisR1.OraclePortStoredExperimentC4.Budget AspisR33.dV_aspisR33
'AspisR33.decision_budget_r1R33' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisR33.FinalPartR33.toOld : ∀ {rs : AspisAcceptance.Rounds} {data : AspisR1.MatchingSupport.Data AspisAcceptance.EW}
  {q : Fin 22 → Fin 262144} {rho : AspisAcceptance.KQ},
  AspisR33.FinalPartR33 rs data q rho → AspisOneTx.FinalPart rs data q rho
'AspisR33.FinalPartR33.toOld' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.AspisChecksR33 : AspisR1.LiteralTranscript.Public → AspisAcceptance.Rounds → Type
'AspisR33.AspisChecksR33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.SelChecks : AspisR1.LiteralTranscript.Public → AspisAcceptance.Rounds → Type
'AspisR33.Checks.SelChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.ofTypedS : ∀ (pub : AspisR1.LiteralTranscript.Public) (rs : AspisAcceptance.Rounds)
  (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs) (q : Fin 22 → Fin 262144),
  List.length rs = 40 →
    AspisR1.SemanticPublicWire.parsePublic pub.pubBytes = some i.decoded →
      (List.take 33 rs)[31]? = some (i.m31, AspisR1.TranscriptView.Value.queries (Except.ok i.queryBytes), i.state31) →
        (List.take 33 rs)[32]? = some (i.m32, AspisR1.TranscriptView.Value.ordinary i.rho, i.state32) →
          AspisR1.LiteralTranscript.valid 31 i.m31 →
            AspisR1.LiteralTranscript.valid 32 i.m32 →
              AspisR1.LiteralQueryRead.decode i.queryBytes = some q →
                AspisR33.verifySR33 rs i = true → Nonempty (AspisR33.Checks.SelChecks pub rs)
'AspisR33.Checks.ofTypedS' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.f_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).f = dd.f
'AspisR33.Checks.f_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.p0_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).p0 = dd.p0
'AspisR33.Checks.p0_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.p1_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).p1 = dd.p1
'AspisR33.Checks.p1_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.alpha0_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).alpha0 = dd.alpha0
'AspisR33.Checks.alpha0_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.alpha1_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).alpha1 = dd.alpha1
'AspisR33.Checks.alpha1_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.Y_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).Y = dd.Y
'AspisR33.Checks.Y_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.c0_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).c0 = dd.c0
'AspisR33.Checks.c0_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.gamma_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).gamma = dd.gamma
'AspisR33.Checks.gamma_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.kappa_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).kappa = dd.kappa
'AspisR33.Checks.kappa_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.F_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).F = dd.F
'AspisR33.Checks.F_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.F0_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V).F0 = dd.F0
'AspisR33.Checks.F0_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.observe_second : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW) (q : Fin 22 → Fin 262144),
  (AspisR1.OraclePortSelectedObservationsC6.observe dd q).second = AspisR1.QueryResidualBridge.values dd q
'AspisR33.Checks.observe_second' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.bnd_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  AspisOneTx.Boundaries (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V) = AspisOneTx.Boundaries dd
'AspisR33.Checks.bnd_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.fin_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW)
  (rounds : List (AspisAcceptance.KQ × AspisAcceptance.EW × AspisAcceptance.EW)) (claimS rhs2 : AspisAcceptance.EW)
  (lam rho : AspisAcceptance.KQ) (q : Fin 22 → Fin 262144),
  AspisAcceptance.FinalCheck AspisR1.LiteralOpeningView.eK rounds claimS rhs2 lam rho
      (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V) q =
    AspisAcceptance.FinalCheck AspisR1.LiteralOpeningView.eK rounds claimS rhs2 lam rho dd q
'AspisR33.Checks.fin_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.values_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW) (q : Fin 22 → Fin 262144),
  AspisR1.OraclePortSelectedObservationsC6.observe dd q =
      AspisR1.OraclePortSelectedObservationsC6.observe (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V) q →
    AspisR1.QueryResidualBridge.values dd q =
      AspisR1.QueryResidualBridge.values (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V) q
'AspisR33.Checks.values_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisR33.Checks.firstBatch_congr : ∀ {K E : Type} [inst : Field K] [inst_1 : Field E] [inst_2 : Fintype E]
  [inst_3 : DecidableEq E] [inst_4 : Algebra (ZMod AspisCircleGroupOrder.P) E] (iota : K →+* E) (rho : K)
  (d d' : AspisR1.MatchingSupport.Data E) (q : Fin 22 → Fin 262144),
  AspisPairResidual.firstResiduals d q = AspisPairResidual.firstResiduals d' q →
    AspisAcceptance.FirstBatch iota rho d q → AspisAcceptance.FirstBatch iota rho d' q
'AspisR33.Checks.firstBatch_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.firstBatch_ww : ∀ (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW) (q : Fin 22 → Fin 262144)
  (rho : AspisAcceptance.KQ),
  AspisPairResidual.firstResiduals dd q =
      AspisPairResidual.firstResiduals (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V) q →
    AspisAcceptance.FirstBatch AspisR1.LiteralOpeningView.eK rho dd q →
      AspisAcceptance.FirstBatch AspisR1.LiteralOpeningView.eK rho
        (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V) q
'AspisR33.Checks.firstBatch_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.finalPart_ww : ∀ (rs : AspisAcceptance.Rounds) (w : AspisR1.CanonicalCutEnrichedTranscript.Words)
  (dd : AspisR1.MatchingSupport.Data AspisAcceptance.EW)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW) (q : Fin 22 → Fin 262144)
  (rho : AspisAcceptance.KQ),
  AspisR1.QueryResidualBridge.values dd q =
      AspisR1.QueryResidualBridge.values (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V) q →
    AspisR33.FinalPartR33 rs dd q rho →
      AspisR33.FinalPartR33 (AspisR1.OraclePortReaderPlumbingC6.reword w rs)
        (AspisR1.OraclePortSelectedArithmeticC4.withWords dd W V) q rho
'AspisR33.Checks.finalPart_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.late_rows : ∀ (w : AspisR1.CanonicalCutEnrichedTranscript.Words) (rs : AspisAcceptance.Rounds)
  (m31 m32 : AspisR1.LiteralTranscript.Message) (queryBytes : List ℕ)
  (state31 state32 : AspisV8R19.SourceDuplexStep.State) (rho : AspisAcceptance.EW),
  (List.take 33 rs)[31]? = some (m31, AspisR1.TranscriptView.Value.queries (Except.ok queryBytes), state31) →
    (List.take 33 rs)[32]? = some (m32, AspisR1.TranscriptView.Value.ordinary rho, state32) →
      AspisR1.LiteralTranscript.valid 31 m31 →
        AspisR1.LiteralTranscript.valid 32 m32 →
          (List.take 33 (AspisR1.OraclePortReaderPlumbingC6.reword w rs))[31]? =
              some (m31, AspisR1.TranscriptView.Value.queries (Except.ok queryBytes), state31) ∧
            (List.take 33 (AspisR1.OraclePortReaderPlumbingC6.reword w rs))[32]? =
              some (m32, AspisR1.TranscriptView.Value.ordinary rho, state32)
'AspisR33.Checks.late_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.transport_core : ∀ (pub : AspisR1.LiteralTranscript.Public) (rs : AspisAcceptance.Rounds)
  (c : AspisR33.Checks.SelChecks pub rs) (w : AspisR1.CanonicalCutEnrichedTranscript.Words)
  (W : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialWord AspisAcceptance.EW)
  (V : AspisPool.AlgorithmicCircleDecoderV7.FinalWord AspisAcceptance.EW),
  AspisR1.LiteralMatchingData.read (List.take 33 (AspisR1.OraclePortReaderPlumbingC6.reword w rs)) =
      some (AspisR1.OraclePortSelectedArithmeticC4.withWords c.data W V) →
    ∀ (v : AspisR1.LiteralOpeningView.View),
      AspisR1.LiteralOpeningView.read (List.take 33 (AspisR1.OraclePortReaderPlumbingC6.reword w rs)) = some v →
        AspisR1.OraclePortSemanticProjectionC6.observe v.semantic =
            AspisR1.OraclePortSemanticProjectionC6.observe c.view.semantic →
          AspisR1.OraclePortSelectedObservationsC6.observe c.data c.queries =
              AspisR1.OraclePortSelectedObservationsC6.observe
                (AspisR1.OraclePortSelectedArithmeticC4.withWords c.data W V) c.queries →
            AspisPairResidual.firstResiduals c.data c.queries =
                AspisPairResidual.firstResiduals (AspisR1.OraclePortSelectedArithmeticC4.withWords c.data W V)
                  c.queries →
              Nonempty (AspisR33.Checks.SelChecks pub (AspisR1.OraclePortReaderPlumbingC6.reword w rs))
'AspisR33.Checks.transport_core' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.transportS : ∀ (pub : AspisR1.LiteralTranscript.Public) (rs : AspisAcceptance.Rounds)
  (c : AspisR33.Checks.SelChecks pub rs) (w : AspisR1.CanonicalCutEnrichedTranscript.Words),
  (∀ (j : Fin 22) (lane : Fin 29),
      AspisR1.FirstFold.fibre (c.data.W lane) (c.queries j) =
        AspisR1.FirstFold.fibre
          (AspisR1.LiteralTypedWords.word AspisR1.ExactBaseProjection.embed AspisR1.LiteralOpeningView.eK w.c1 w.c2
            lane)
          (c.queries j)) →
    (∀ (j : Fin 22), c.data.V (c.queries j) = w.final (c.queries j)) →
      (∀ (j : Fin 22) (slot : Fin 4),
          c.data.V (AspisR1.childIndex (AspisR1.parentIndex (c.queries j)) slot) =
            w.final (AspisR1.childIndex (AspisR1.parentIndex (c.queries j)) slot)) →
        Nonempty (AspisR33.Checks.SelChecks pub (AspisR1.OraclePortReaderPlumbingC6.reword w rs))
'AspisR33.Checks.transportS' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisR33.Checks.toAspisChecks : ∀ {pub : AspisR1.LiteralTranscript.Public} {rs : AspisAcceptance.Rounds}
  (c : AspisR33.Checks.SelChecks pub rs), Nonempty (AspisR33.AspisChecksR33 pub rs)
'AspisR33.Checks.toAspisChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.typedRows_take : ∀ (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
  (tr : AspisR1.RawCutTranscriptRun.ErasedPrefix),
  List.take 33 (AspisR1.OraclePortStoredDecisionDraftC4.typedRows p q tr) =
    AspisR1.OraclePortStoredDecisionDraftC4.typedRows p q (AspisOneTx.take33 tr)
'AspisR33.Checks.typedRows_take' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.accepted_checks_aspis : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (stored : AspisV8R19.DuplexFrames.Bytes) (tr : AspisR1.RawCutTranscriptRun.ErasedPrefix)
  (m : AspisR1.RawCutTranscriptRun.ErasedMessage) (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144),
  AspisOneTx.parseReachedS stored tr = some p →
    AspisR1.OraclePortSelectedDraft.queries (AspisOneTx.take33 tr) = some q →
      (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.dV_aspisR33 stored tr m)).2 = true →
        ∀ (log : List (AspisV8R19.DuplexFrames.Bytes × AspisV8R19.SourceDuplexStep.State)) (Q : ℕ),
          (∀ a ∈ log, a.2 = H a.1) →
            (∀ (a : AspisV8R19.DuplexFrames.Bytes),
                FS2.Duplex.Read (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll p q)).1 a →
                  FS2.Duplex.Read log a) →
              FS.firstReads FS.emptyTable log ≤ Q →
                ¬FS.hitsBad
                      (AspisR1.AllAddressCollision.bad AspisR1.SelectedTranscriptParams.params.iv
                        AspisR1.BinRawByteCollisionTargets.pred Q)
                      FS.emptyTable log →
                  ∀ (frames : Fin 3 → AspisV8R19.DuplexFrames.Bytes) (selectors : Fin 3 → Fin 5),
                    (∀ (k : Fin 3), FS2.Duplex.Read log (frames k)) →
                      (∀ (k : Fin 3),
                          AspisR1.BinRawByteCollisionTargets.pred (selectors k) (frames k) =
                            some (AspisR1.OraclePortBatchDraft.committedRoot p ↑k)) →
                        Nonempty
                          (AspisR33.AspisChecksR33 tr.statement
                            (AspisR1.OraclePortReaderPlumbingC6.reword
                              (AspisR1.OraclePortFrozenOrderChecks.maps log frames p)
                              (AspisR1.OraclePortStoredDecisionDraftC4.typedRows p q tr)))
'AspisR33.Checks.accepted_checks_aspis' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.admitS : AspisR1.OraclePortExperiment.Decision → AspisR1.OraclePortExperiment.Decision
'AspisR33.Checks.admitS' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.admitted_aspis : ∀ (stored : AspisV8R19.DuplexFrames.Bytes),
  AspisR33.Checks.admitS (AspisR33.dV_aspisR33 stored) = AspisR33.dV_aspisR33 stored
'AspisR33.Checks.admitted_aspis' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checks.accepted_guardS : ∀ (core : AspisR1.OraclePortExperiment.Decision)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (tr : AspisR1.RawCutTranscriptRun.ErasedPrefix) (m : AspisR1.RawCutTranscriptRun.ErasedMessage),
  (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Checks.admitS core tr m)).2 = true →
    AspisR1.OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧ tr.rounds.length = 40
'AspisR33.Checks.accepted_guardS' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.pr : AspisR1.LiteralByteProtocol.Decoder → AspisR33.ProtocolR33
'AspisR33.pr' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.enrich_derived : ∀ (w : AspisR1.CanonicalCutEnrichedTranscript.Words) (stored : AspisV8R19.DuplexFrames.Bytes)
  (P : AspisR1.LiteralTranscript.Prefix),
  AspisR1.CanonicalCutEnrichedTranscript.enrichMessage w (AspisR33.derived33 stored P) = AspisR33.derived33 stored P
'AspisR33.enrich_derived' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.message_enrich : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (stored : AspisV8R19.DuplexFrames.Bytes)
  (w : AspisR1.CanonicalCutEnrichedTranscript.Words) (pf : AspisR1.LiteralByteProtocol.Proof) (i : ℕ)
  (P : AspisR1.LiteralTranscript.Prefix),
  (AspisR33.pr D).msg stored (AspisR1.RawCutTranscriptRun.proof w pf) i
      (AspisR1.CanonicalCutEnrichedTranscript.enrichPrefix w P) =
    AspisR1.CanonicalCutEnrichedTranscript.enrichMessage w ((AspisR33.pr D).msg stored pf i P)
'AspisR33.message_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.transcript_enrich : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (stored : AspisV8R19.DuplexFrames.Bytes)
  (w : AspisR1.CanonicalCutEnrichedTranscript.Words)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof) (n : ℕ),
  AspisR33.transcriptR33 (AspisR33.pr D) stored H pub (AspisR1.RawCutTranscriptRun.proof w pf) n =
    AspisR1.CanonicalCutEnrichedTranscript.enrichPrefix w (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf n)
'AspisR33.transcript_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.transcript_ignore33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (stored : AspisV8R19.DuplexFrames.Bytes)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf pf' : AspisR1.LiteralByteProtocol.Proof),
  (∀ (i : ℕ), i ≠ 33 → pf i = pf' i) →
    ∀ (n : ℕ),
      AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf n =
        AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf' n
'AspisR33.transcript_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.transcript_index : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (stored : AspisV8R19.DuplexFrames.Bytes)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof) (k n : ℕ),
  n < k →
    (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf k).rounds[n]? =
      some
        ((AspisR33.pr D).msg stored pf n (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf n),
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.chainR33 (AspisR33.pr D) stored H pub pf n).toProgram).2)
'AspisR33.transcript_index' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Starts.verifier : AspisR1.LiteralByteProtocol.Decoder →
  AspisV8R19.DuplexFrames.Bytes →
    (AspisR1.RawCutTranscriptRun.ErasedPrefix → AspisR1.RawCutTranscriptRun.ErasedMessage → Bool) →
      AspisR1.LiteralTranscript.Public →
        AspisR1.LiteralByteProtocol.Proof →
          AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State Bool
'AspisR33.Starts.verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisR33.program_bind_assoc : ∀ {A B C : Type}
  (p : AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State A)
  (f : A → AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State B)
  (g : B → AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State C),
  AspisV8R19.OracleProgramOps.bind (AspisV8R19.OracleProgramOps.bind p f) g =
    AspisV8R19.OracleProgramOps.bind p fun a => AspisV8R19.OracleProgramOps.bind (f a) g
'AspisR33.program_bind_assoc' depends on axioms: [Quot.sound]
AspisR33.Decision.verifier : AspisR1.LiteralByteProtocol.Decoder →
  AspisV8R19.DuplexFrames.Bytes →
    AspisR1.OracleDecisionFeasibilityCore.Decision →
      AspisR1.LiteralTranscript.Public →
        AspisR1.LiteralByteProtocol.Proof →
          AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State Bool
'AspisR33.Decision.verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.verifier_eval : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (stored : AspisV8R19.DuplexFrames.Bytes)
  (d : AspisR1.OracleDecisionFeasibilityCore.Decision)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof),
  AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Decision.verifier D stored d pub pf) =
    have P := AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf 40;
    have final :=
      AspisV8R19.MemoizedProgramLaw.eval H
        (d (AspisR1.LiteralTranscript.erasePrefix P) (AspisR1.LiteralTranscript.erase (pf 40)));
    ((List.map
            (fun j =>
              (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.chainR33 (AspisR33.pr D) stored H pub pf j).toProgram).1)
            (List.range 40)).flatten ++
        final.1,
      final.2)
'AspisR33.Decision.verifier_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.rows_terminal_enrich : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (stored : AspisV8R19.DuplexFrames.Bytes) (d : AspisR1.OracleDecisionFeasibilityCore.Decision)
  (w : AspisR1.CanonicalCutEnrichedTranscript.Words) (pf : AspisR1.LiteralByteProtocol.Proof) (k i : ℕ)
  (P : AspisR1.LiteralTranscript.Prefix),
  (AspisV8R19.OracleProgramOps.bind
      (AspisR33.rowsR33 (AspisR33.pr D) stored (AspisR1.RawCutTranscriptRun.proof w pf) k i
        (AspisR1.CanonicalCutEnrichedTranscript.enrichPrefix w P))
      fun Q =>
      d (AspisR1.LiteralTranscript.erasePrefix Q)
        (AspisR1.LiteralTranscript.erase (AspisR1.CanonicalCutEnrichedTranscript.enrichMessage w (pf 40)))) =
    AspisV8R19.OracleProgramOps.bind (AspisR33.rowsR33 (AspisR33.pr D) stored pf k i P) fun Q =>
      d (AspisR1.LiteralTranscript.erasePrefix Q) (AspisR1.LiteralTranscript.erase (pf 40))
'AspisR33.Decision.rows_terminal_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.verifier_enrich : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (stored : AspisV8R19.DuplexFrames.Bytes)
  (d : AspisR1.OracleDecisionFeasibilityCore.Decision) (w : AspisR1.CanonicalCutEnrichedTranscript.Words)
  (pub : AspisR1.LiteralTranscript.Public) (pf : AspisR1.LiteralByteProtocol.Proof),
  AspisR33.Decision.verifier D stored d pub (AspisR1.RawCutTranscriptRun.proof w pf) =
    AspisR33.Decision.verifier D stored d pub pf
'AspisR33.Decision.verifier_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.verifier_ignore33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (stored : AspisV8R19.DuplexFrames.Bytes) (d : AspisR1.OracleDecisionFeasibilityCore.Decision)
  (pub : AspisR1.LiteralTranscript.Public) (pf pf' : AspisR1.LiteralByteProtocol.Proof),
  (∀ (i : ℕ), i ≠ 33 → pf i = pf' i) →
    AspisR33.Decision.verifier D stored d pub pf = AspisR33.Decision.verifier D stored d pub pf'
'AspisR33.Decision.verifier_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.original : AspisR1.LiteralByteProtocol.Decoder →
  AspisV8R19.DuplexFrames.Bytes →
    AspisR1.OracleDecisionFeasibilityCore.Decision →
      AspisR1.RawCutProverCompiler.Prover →
        AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
          ((AspisR1.RawCutProverCompiler.Public × AspisR1.RawCutProverCompiler.Proof) × Bool)
'AspisR33.Decision.original' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.compiled : AspisR1.LiteralByteProtocol.Decoder →
  AspisV8R19.DuplexFrames.Bytes →
    AspisR1.OracleDecisionFeasibilityCore.Decision →
      (AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words) →
        AspisR1.RawCutProverCompiler.Prover →
          AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
            (AspisR1.RawCutProverCompiler.Public × AspisR1.LiteralProtocol.Proof)
'AspisR33.Decision.compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.annotated : AspisR1.LiteralByteProtocol.Decoder →
  AspisV8R19.DuplexFrames.Bytes →
    AspisR1.OracleDecisionFeasibilityCore.Decision →
      (AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words) →
        AspisR1.RawCutProverCompiler.Prover →
          AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
            ((AspisR1.RawCutProverCompiler.Public × AspisR1.RawCutProverCompiler.Proof) × Bool)
'AspisR33.Decision.annotated' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.recorded : AspisR1.LiteralByteProtocol.Decoder →
  AspisV8R19.DuplexFrames.Bytes →
    AspisR1.OracleDecisionFeasibilityCore.Decision →
      AspisR1.RawCutProverCompiler.Prover →
        AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
          ((AspisR1.RawCutProverCompiler.Public × AspisR1.RawCutProverCompiler.Proof) × Bool)
'AspisR33.Decision.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.eval_compiled : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (stored : AspisV8R19.DuplexFrames.Bytes)
  (d : AspisR1.OracleDecisionFeasibilityCore.Decision)
  (build : AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words)
  (P : AspisR1.RawCutProverCompiler.Prover) (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Decision.compiled D stored d build P) =
    have v := AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Decision.original D stored d P);
    (v.1, v.2.1.1, AspisR1.RawCutTranscriptRun.proof (build v) v.2.1.2)
'AspisR33.Decision.eval_compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Decision.compiled_experiment_eval : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (stored : AspisV8R19.DuplexFrames.Bytes) (d : AspisR1.OracleDecisionFeasibilityCore.Decision)
  (build : AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words)
  (P : AspisR1.RawCutProverCompiler.Prover) (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Decision.annotated D stored d build P) =
    have v := AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Decision.original D stored d P);
    (v.1 ++ (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Decision.verifier D stored d v.2.1.1 v.2.1.2)).1,
      (v.2.1.1, AspisR1.RawCutTranscriptRun.proof (build v) v.2.1.2), v.2.2)
'AspisR33.Decision.compiled_experiment_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Compiler.compiled : AspisR1.LiteralByteProtocol.Decoder →
  AspisV8R19.DuplexFrames.Bytes →
    (AspisR1.RawCutTranscriptRun.ErasedPrefix → AspisR1.RawCutTranscriptRun.ErasedMessage → Bool) →
      (AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words) →
        AspisR1.RawCutProverCompiler.Prover →
          AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
            (AspisR1.RawCutProverCompiler.Public × AspisR1.LiteralProtocol.Proof)
'AspisR33.Compiler.compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Compiler.eval_compiled : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (stored : AspisV8R19.DuplexFrames.Bytes)
  (d : AspisR1.RawCutTranscriptRun.ErasedPrefix → AspisR1.RawCutTranscriptRun.ErasedMessage → Bool)
  (build : AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words)
  (P : AspisR1.RawCutProverCompiler.Prover) (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Compiler.compiled D stored d build P) =
    have v :=
      AspisV8R19.MemoizedProgramLaw.eval H
        (AspisR1.RawCutProverCompiler.experiment P (AspisR33.Starts.verifier D stored d));
    (v.1, v.2.1.1, AspisR1.RawCutTranscriptRun.proof (build v) v.2.1.2)
'AspisR33.Compiler.eval_compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.verifier : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Decision →
    AspisR1.OraclePortStoredExperimentC4.Input →
      AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State Bool
'AspisR33.HitMass.verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.original : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Decision →
    AspisR1.OraclePortStoredExperimentC4.Prover →
      AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
        (AspisR1.OraclePortStoredExperimentC4.Input × Bool)
'AspisR33.HitMass.original' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.compiled : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Decision →
    (AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words) →
      AspisR1.OraclePortStoredExperimentC4.Prover → AspisR1.OraclePortStoredExperimentC4.Prover
'AspisR33.HitMass.compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.recorded : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Decision →
    (AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words) →
      AspisR1.OraclePortStoredExperimentC4.Prover →
        AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
          (AspisR1.OraclePortStoredExperimentC4.Input × Bool)
'AspisR33.HitMass.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.annotated : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Decision →
    AspisR1.OraclePortStoredExperimentC4.Prover →
      AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
        (AspisR1.OraclePortStoredExperimentC4.Input × Bool)
'AspisR33.HitMass.annotated' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.projected : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Decision →
    AspisR1.OraclePortStoredExperimentC4.Prover → AspisR1.RawRecordedOracleExtractionMassBin.Experiment
'AspisR33.HitMass.projected' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.original_eval : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D d P) =
    ((AspisV8R19.MemoizedProgramLaw.eval H P).1 ++
        (AspisV8R19.MemoizedProgramLaw.eval H
            (AspisR33.HitMass.verifier D d (AspisV8R19.MemoizedProgramLaw.eval H P).2)).1,
      (AspisV8R19.MemoizedProgramLaw.eval H P).2,
      (AspisV8R19.MemoizedProgramLaw.eval H
          (AspisR33.HitMass.verifier D d (AspisV8R19.MemoizedProgramLaw.eval H P).2)).2)
'AspisR33.HitMass.original_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.compiled_eval : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision)
  (build : AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.compiled D d build P) =
    have v := AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D d P);
    (v.1, AspisR1.OraclePortStoredExperimentC4.enrich (build (AspisR1.OraclePortStoredExperimentC4.view v)) v.2.1)
'AspisR33.HitMass.compiled_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.projected_trace : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  ∃ tail,
    (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.projected D d P)).1 =
      (AspisV8R19.MemoizedProgramLaw.eval H
            (AspisR33.HitMass.original D d (AspisR1.OraclePortStoredAdmissionC4.canon P))).1 ++
        tail
'AspisR33.HitMass.projected_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.verifier_enrich : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (w : AspisR1.CanonicalCutEnrichedTranscript.Words)
  (i : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisR33.HitMass.verifier D d (AspisR1.OraclePortStoredExperimentC4.enrich w i) = AspisR33.HitMass.verifier D d i
'AspisR33.HitMass.verifier_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.recorded_eval : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision)
  (build : AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.recorded D d build P) =
    have v := AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D d P);
    (v.1 ++ (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.verifier D d v.2.1)).1,
      AspisR1.OraclePortStoredExperimentC4.enrich (build (AspisR1.OraclePortStoredExperimentC4.view v)) v.2.1, v.2.2)
'AspisR33.HitMass.recorded_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.HitMass.first_reads : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision)
  (build : AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  FS.firstReads FS.emptyTable (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.recorded D d build P)).1 =
    FS.firstReads FS.emptyTable (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D d P)).1
'AspisR33.HitMass.first_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.exp : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Prover → AspisR1.RawRecordedOracleExtractionMassBin.Experiment
'AspisR33.exp' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.verifier_issued : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisV8R19.DuplexFrames.Bytes)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof),
  (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf)).1.length ≤
    1111
'AspisR33.verifier_issued' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.original_length : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (Q : ℕ),
  (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q) →
    (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1.length ≤ Q + 1111
'AspisR33.original_length' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.projected_first_reads : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ),
  (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q) →
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      FS.firstReads FS.emptyTable (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P)).1 ≤ Q + 1111
'AspisR33.projected_first_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.fallback_rejectsR33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisV8R19.DuplexFrames.Bytes)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof),
  AspisR33.read33 s (AspisR33.transcriptR33 (AspisR33.pr D) s H pub pf 33) = none →
    (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf)).2 = false
'AspisR33.fallback_rejectsR33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.accepted_derived33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisV8R19.DuplexFrames.Bytes)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof) (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
  (i : AspisR1.RecordedBinaryExperimentBin.SourceInputs),
  AspisOneTx.parseReachedS s
        (AspisR1.LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) s H pub pf 40)) =
      some p →
    AspisR1.OraclePortSelectedDraft.queries
          (AspisOneTx.take33
            (AspisR1.LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) s H pub pf 40))) =
        some q →
      AspisR1.OraclePortStoredDecisionDraftC4.input p q
            (AspisOneTx.take33
              (AspisR1.LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) s H pub pf 40))) =
          some i →
        ∃ c,
          (AspisR33.transcriptR33 (AspisR33.pr D) s H pub pf 40).rounds[33]? =
            some
              (AspisR33.claimsMessage (Polynomial.eval i.data.alpha1 i.data.p1)
                  (AspisFuture.StageD.rhs2Of AspisR1.LiteralOpeningView.eK (AspisR1.SelectedChallengeMap.rhoOf i.rho)
                    (AspisR1.QueryResidualBridge.values i.data q)),
                c)
'AspisR33.accepted_derived33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.input : AspisR1.OraclePortStoredExperimentC4.Prover →
  (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.OraclePortStoredExperimentC4.Input
'AspisR33.Run.input' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.reached40 : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Prover →
    (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
      AspisR1.UnifiedSampler.Prefix AspisR1.LiteralTranscript.BytesMessage AspisR1.LiteralTranscript.E
        AspisR1.SelectedTranscriptParams.L
'AspisR33.Run.reached40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.terminal40 : AspisR1.OraclePortStoredExperimentC4.Prover →
  (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
    AspisR1.TranscriptView.Message AspisR1.LiteralTranscript.BytesMessage
'AspisR33.Run.terminal40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.run40 : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Prover →
    (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
      AspisV8R19.MemoizedProgramLaw.View AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
        (AspisR1.OraclePortStoredExperimentC4.Input × Bool)
'AspisR33.Run.run40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.reached_take33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisOneTx.take33 (AspisR33.Run.reached40 D P H) = AspisR1.OraclePortReachedRunC6.reached D P H
'AspisR33.Run.reached_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.accepted40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisR33.Run.run40 D P H).2.2 = true →
    (AspisV8R19.MemoizedProgramLaw.eval H
          (AspisR33.dV_aspisR33 (AspisR33.Run.input P H).stored (AspisR33.Run.reached40 D P H)
            (AspisR33.Run.terminal40 P H))).2 =
      true
'AspisR33.Run.accepted40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.decision_read40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (a : AspisV8R19.DuplexFrames.Bytes),
  FS2.Duplex.Read
      (AspisV8R19.MemoizedProgramLaw.eval H
          (AspisR33.dV_aspisR33 (AspisR33.Run.input P H).stored (AspisR33.Run.reached40 D P H)
            (AspisR33.Run.terminal40 P H))).1
      a →
    FS2.Duplex.Read (AspisR33.Run.run40 D P H).1 a
'AspisR33.Run.decision_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.slots_read40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisR33.Run.run40 D P H).2.2 = true →
    ∀ (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144),
      AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored (AspisR33.Run.reached40 D P H) = some p →
        AspisR1.OraclePortSelectedDraft.queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q →
          ∀ (a : AspisV8R19.DuplexFrames.Bytes),
            FS2.Duplex.Read (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll p q)).1 a →
              FS2.Duplex.Read (AspisR33.Run.run40 D P H).1 a
'AspisR33.Run.slots_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.consistent40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  ∀ a ∈ (AspisR33.Run.run40 D P H).1, a.2 = H a.1
'AspisR33.Run.consistent40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.distinct_bound40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (Q : ℕ),
  (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q) →
    FS.firstReads FS.emptyTable (AspisR33.Run.run40 D P H).1 ≤ Q + 1111
'AspisR33.Run.distinct_bound40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.chain_reads40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  ∀ j < 33,
    ∀
      a ∈
        List.map Prod.fst
          (AspisV8R19.MemoizedProgramLaw.eval H
              ((AspisR1.LiteralByteProtocol.protocol D).chain H (AspisR33.Run.input P H).statement
                  (AspisR33.Run.input P H).proof j).toProgram).1,
      a ∈ List.map Prod.fst (AspisR33.Run.run40 D P H).1
'AspisR33.Run.chain_reads40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.transcript_eq_of_chains : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (H H' : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (x : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof) (n : ℕ),
  (∀ j < n,
      ∀
        a ∈
          List.map Prod.fst
            (AspisV8R19.MemoizedProgramLaw.eval H
                ((AspisR1.LiteralByteProtocol.protocol D).chain H x pf j).toProgram).1,
        H' a = H a) →
    (AspisR1.LiteralByteProtocol.protocol D).transcript H' x pf n =
      (AspisR1.LiteralByteProtocol.protocol D).transcript H x pf n
'AspisR33.Run.transcript_eq_of_chains' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.view_run40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisR1.OraclePortStoredExperimentC4.view (AspisR33.Run.run40 D P H) =
    ((AspisR33.Run.run40 D P H).1, ((AspisR33.Run.input P H).statement, (AspisR33.Run.input P H).proof),
      (AspisR33.Run.run40 D P H).2.2)
'AspisR33.Run.view_run40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.frame_eq40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  ∀ n ≤ 33,
    AspisR1.RawCutWordsFromView.frameFromView D (AspisR1.OraclePortStoredExperimentC4.view (AspisR33.Run.run40 D P H))
        n =
      AspisR1.RawCutWordsFromView.frame D H (AspisR33.Run.input P H).statement (AspisR33.Run.input P H).proof n
'AspisR33.Run.frame_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.firstCell_mem40 : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (s : FS2.Sampler AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State AspisR1.LiteralTranscript.Challenge)
  (a : AspisV8R19.DuplexFrames.Bytes),
  FS2.firstCell s = some a → a ∈ List.map Prod.fst (AspisV8R19.MemoizedProgramLaw.eval H s.toProgram).1
'AspisR33.Run.firstCell_mem40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.frame_read40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  ∀ row < 33,
    FS2.Duplex.Read (AspisR33.Run.run40 D P H).1
      (AspisR1.RawCutWordsFromView.frameFromView D
        (AspisR1.OraclePortStoredExperimentC4.view (AspisR33.Run.run40 D P H)) row)
'AspisR33.Run.frame_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.frames40 : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Prover →
    (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → Fin 3 → AspisV8R19.DuplexFrames.Bytes
'AspisR33.Run.frames40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.targets40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisR33.Run.run40 D P H).2.2 = true →
    ∀ (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144),
      AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored (AspisR33.Run.reached40 D P H) = some p →
        AspisR1.OraclePortSelectedDraft.queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q →
          ∀ (k : Fin 3),
            AspisR1.BinRawByteCollisionTargets.pred (AspisR1.OraclePortReachedRootsC6.selectors k)
                (AspisR33.Run.frames40 D P H k) =
              some (AspisR1.OraclePortBatchDraft.committedRoot p ↑k)
'AspisR33.Run.targets40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.maps_eq_builder40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (p : AspisR1.OraclePortCompactDraft.Parsed),
  (∀ (k : Fin 3),
      AspisR1.BinRawByteCollisionTargets.pred (AspisR1.OraclePortReachedRootsC6.selectors k)
          (AspisR33.Run.frames40 D P H k) =
        some (AspisR1.OraclePortBatchDraft.committedRoot p ↑k)) →
    AspisR1.OraclePortFrozenOrderChecks.maps (AspisR33.Run.run40 D P H).1 (AspisR33.Run.frames40 D P H) p =
      AspisR1.BinCompiledRunWordStability.wordsFromRun D
        (AspisR1.OraclePortStoredExperimentC4.view (AspisR33.Run.run40 D P H))
'AspisR33.Run.maps_eq_builder40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Run.accepted_checks40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (Q : ℕ),
  (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q) →
    (AspisR33.Run.run40 D P H).2.2 = true →
      ¬FS.hitsBad
            (AspisR1.AllAddressCollision.bad AspisR1.SelectedTranscriptParams.params.iv
              AspisR1.BinRawByteCollisionTargets.pred (Q + 1111))
            FS.emptyTable (AspisR33.Run.run40 D P H).1 →
        ∃ p q,
          AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored (AspisR33.Run.reached40 D P H) = some p ∧
            AspisR1.OraclePortSelectedDraft.queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q ∧
              Nonempty
                (AspisR33.AspisChecksR33 (AspisR33.Run.reached40 D P H).statement
                  (AspisR1.OraclePortReaderPlumbingC6.reword
                    (AspisR1.BinCompiledRunWordStability.wordsFromRun D
                      (AspisR1.OraclePortStoredExperimentC4.view (AspisR33.Run.run40 D P H)))
                    (AspisR1.OraclePortStoredDecisionDraftC4.typedRows p q (AspisR33.Run.reached40 D P H))))
'AspisR33.Run.accepted_checks40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.output40 : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Decision →
    AspisR1.OraclePortStoredExperimentC4.Prover →
      (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.OraclePortStoredExperimentC4.Input
'AspisR33.Checked.output40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.rows40 : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Decision →
    AspisR1.OraclePortStoredExperimentC4.Prover →
      (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
        List (AspisR1.LiteralTranscript.Message × AspisR1.LiteralTranscript.Challenge)
'AspisR33.Checked.rows40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.verifier_enrich40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (w : AspisR1.CanonicalCutEnrichedTranscript.Words)
  (i : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisR33.HitMass.verifier D d (AspisR1.OraclePortStoredExperimentC4.enrich w i) = AspisR33.HitMass.verifier D d i
'AspisR33.Checked.verifier_enrich40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.recorded_eval40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision)
  (build : AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.recorded D d build P) =
    have v := AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D d P);
    (v.1 ++ (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.verifier D d v.2.1)).1,
      AspisR1.OraclePortStoredExperimentC4.enrich (build (AspisR1.OraclePortStoredExperimentC4.view v)) v.2.1, v.2.2)
'AspisR33.Checked.recorded_eval40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.original_view40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisR1.OraclePortStoredExperimentC4.view (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D d P)) =
    AspisV8R19.MemoizedProgramLaw.eval H
      (AspisR33.Decision.original D (AspisV8R19.MemoizedProgramLaw.eval H P).2.stored
        (d (AspisV8R19.MemoizedProgramLaw.eval H P).2.stored) (AspisR1.OraclePortStoredProjectionC4.project P))
'AspisR33.Checked.original_view40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.recorded_view40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision)
  (build : AspisR1.RawCutProverCompiler.RunView → AspisR1.CanonicalCutEnrichedTranscript.Words)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisR1.OraclePortStoredExperimentC4.view
      (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.recorded D d build P)) =
    AspisV8R19.MemoizedProgramLaw.eval H
      (AspisR33.Decision.annotated D (AspisV8R19.MemoizedProgramLaw.eval H P).2.stored
        (d (AspisV8R19.MemoizedProgramLaw.eval H P).2.stored) build (AspisR1.OraclePortStoredProjectionC4.project P))
'AspisR33.Checked.recorded_view40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.original_fixed40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (s : AspisV8R19.DuplexFrames.Bytes)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisR1.OraclePortStoredExperimentC4.view
      (AspisV8R19.MemoizedProgramLaw.eval H
        (AspisR33.HitMass.original D d
          (AspisR1.OraclePortStoredAdmissionC4.canon (AspisR1.OraclePortStoredReductionC7.fixStored s P)))) =
    AspisV8R19.MemoizedProgramLaw.eval H
      (AspisR33.Decision.original D s (d s) (AspisR1.OraclePortStoredReductionC7.pairProver s P))
'AspisR33.Checked.original_fixed40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.annotated_fixed40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (s : AspisV8R19.DuplexFrames.Bytes)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisR1.OraclePortStoredExperimentC4.view
      (AspisV8R19.MemoizedProgramLaw.eval H
        (AspisR33.HitMass.annotated D d
          (AspisR1.OraclePortStoredAdmissionC4.canon (AspisR1.OraclePortStoredReductionC7.fixStored s P)))) =
    AspisV8R19.MemoizedProgramLaw.eval H
      (AspisR33.Decision.recorded D s (d s) (AspisR1.OraclePortStoredReductionC7.pairProver s P))
'AspisR33.Checked.annotated_fixed40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.message_idem : ∀ (i : ℕ) (m : AspisR1.LiteralTranscript.Message),
  AspisR1.R16CanonReduction.message i (AspisR1.R16CanonReduction.message i m) = AspisR1.R16CanonReduction.message i m
'AspisR33.Checked.message_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.canonical_valid40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisR33.Run.run40 D (AspisR1.OraclePortStoredAdmissionC4.canon P) H).2.2 = true →
    ∀ row < 33,
      AspisR1.LiteralTranscript.valid row
        ((AspisR33.Run.input (AspisR1.OraclePortStoredAdmissionC4.canon P) H).proof row)
'AspisR33.Checked.canonical_valid40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.restore_canon_late : ∀ (w : AspisR1.CanonicalCutEnrichedTranscript.Words) (n : ℕ),
  n ≠ 2 →
    n ≠ 30 →
      ∀ (m : AspisR1.LiteralTranscript.Message),
        AspisR1.OraclePortStoredDecisionDraftC4.restore w n
            (AspisR1.LiteralTranscript.erase (AspisR1.R16CanonReduction.message n m)) =
          AspisR1.CanonicalCutEnrichedTranscript.enrichMessage w (AspisR1.R16CanonReduction.message n m)
'AspisR33.Checked.restore_canon_late' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.rows_gen : ∀ (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
  (w : AspisR1.CanonicalCutEnrichedTranscript.Words) (P : AspisR1.LiteralTranscript.Prefix),
  (∀ (n : ℕ) (bound : n < P.rounds.length),
      AspisR1.OraclePortStoredDecisionDraftC4.restore w n (AspisR1.LiteralTranscript.erase P.rounds[n].1) =
        AspisR1.CanonicalCutEnrichedTranscript.enrichMessage w P.rounds[n].1) →
    AspisR1.OraclePortReaderPlumbingC6.reword w
        (AspisR1.OraclePortStoredDecisionDraftC4.typedRows p q (AspisR1.LiteralTranscript.erasePrefix P)) =
      AspisR1.CanonicalCutEnrichedTranscript.enrichRounds w P.rounds
'AspisR33.Checked.rows_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.ok_gen : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (stored : AspisV8R19.DuplexFrames.Bytes)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralProtocol.Proof) (w : AspisR1.CanonicalCutEnrichedTranscript.Words),
  (∀ row < 33, AspisR1.LiteralTranscript.valid row (pf row)) →
    (∀ (n : ℕ), 34 ≤ n → ∃ m, pf n = AspisR1.R16CanonReduction.message n m) →
      ∀ (n : ℕ) (bound : n < (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf 40).rounds.length),
        AspisR1.OraclePortStoredDecisionDraftC4.restore w n
            (AspisR1.LiteralTranscript.erase (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf 40).rounds[n].1) =
          AspisR1.CanonicalCutEnrichedTranscript.enrichMessage w
            (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf 40).rounds[n].1
'AspisR33.Checked.ok_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.rows_eq40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisR33.Run.run40 D (AspisR1.OraclePortStoredAdmissionC4.canon P) H).2.2 = true →
    ∀ (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144),
      AspisR1.OraclePortReaderPlumbingC6.reword
          (AspisR1.BinCompiledRunWordStability.wordsFromRun D
            (AspisR1.OraclePortStoredExperimentC4.view
              (AspisR33.Run.run40 D (AspisR1.OraclePortStoredAdmissionC4.canon P) H)))
          (AspisR1.OraclePortStoredDecisionDraftC4.typedRows p q
            (AspisR33.Run.reached40 D (AspisR1.OraclePortStoredAdmissionC4.canon P) H)) =
        AspisR33.Checked.rows40 D AspisR33.dV_aspisR33 (AspisR1.OraclePortStoredAdmissionC4.canon P) H
'AspisR33.Checked.rows_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.output_statement40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisR33.Checked.output40 D AspisR33.dV_aspisR33 (AspisR1.OraclePortStoredAdmissionC4.canon P) H).statement =
    (AspisR33.Run.reached40 D (AspisR1.OraclePortStoredAdmissionC4.canon P) H).statement
'AspisR33.Checked.output_statement40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.accepted_checks_canon40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (Q : ℕ),
  (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q) →
    (AspisR33.Run.run40 D (AspisR1.OraclePortStoredAdmissionC4.canon P) H).2.2 = true →
      ¬FS.hitsBad
            (AspisR1.AllAddressCollision.bad AspisR1.SelectedTranscriptParams.params.iv
              AspisR1.BinRawByteCollisionTargets.pred (Q + 1111))
            FS.emptyTable (AspisR33.Run.run40 D (AspisR1.OraclePortStoredAdmissionC4.canon P) H).1 →
        Nonempty
          (AspisR33.AspisChecksR33
            (AspisR33.Checked.output40 D AspisR33.dV_aspisR33 (AspisR1.OraclePortStoredAdmissionC4.canon P) H).statement
            (AspisR33.Checked.rows40 D AspisR33.dV_aspisR33 (AspisR1.OraclePortStoredAdmissionC4.canon P) H))
'AspisR33.Checked.accepted_checks_canon40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.CheckedAcceptanceC4_40 : AspisR1.LiteralByteProtocol.Decoder →
  AspisR1.OraclePortStoredExperimentC4.Decision → AspisR1.OraclePortStoredExperimentC4.Prover → ℕ → Prop
'AspisR33.Checked.CheckedAcceptanceC4_40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.original_clean40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (P : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (Q : ℕ),
  ¬AspisR1.RecordedBinaryExperimentBin.binaryCollision Q
        (AspisR1.OraclePortStoredExperimentC4.view
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.annotated D d P))) →
    ¬FS.hitsBad
        (AspisR1.AllAddressCollision.bad AspisR1.SelectedTranscriptParams.params.iv
          AspisR1.BinRawByteCollisionTargets.pred Q)
        FS.emptyTable (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D d P)).1
'AspisR33.Checked.original_clean40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.checked_acceptance40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ),
  (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q) →
    AspisR33.Checked.CheckedAcceptanceC4_40 D AspisR33.dV_aspisR33 (AspisR1.OraclePortStoredAdmissionC4.canon P)
      (Q + 1111)
'AspisR33.Checked.checked_acceptance40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.compiledRows40 : AspisR1.LiteralByteProtocol.Decoder →
  AspisV8R19.DuplexFrames.Bytes →
    AspisR1.OracleDecisionFeasibilityCore.Decision →
      AspisR1.RawCutProverCompiler.Prover →
        (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
          List (AspisR1.LiteralTranscript.Message × AspisR1.LiteralTranscript.Challenge)
'AspisR33.Checked.compiledRows40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.CheckedAcceptance40 : AspisR1.LiteralByteProtocol.Decoder →
  AspisV8R19.DuplexFrames.Bytes →
    AspisR1.OracleDecisionFeasibilityCore.Decision → AspisR1.RawCutProverCompiler.Prover → ℕ → Prop
'AspisR33.Checked.CheckedAcceptance40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.Checked.fibre_checks40 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisV8R19.DuplexFrames.Bytes)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ),
  (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ Q) →
    AspisR33.Checked.CheckedAcceptance40 D s (AspisR33.dV_aspisR33 s)
      (AspisR1.OraclePortStoredReductionC7.pairProver s P) (Q + 1111)
'AspisR33.Checked.fibre_checks40' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.SameInput33 : AspisR1.OraclePortStoredExperimentC4.Input → AspisR1.OraclePortStoredExperimentC4.Input → Prop
'AspisR33.SameInput33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.SameView33 : AspisR1.RawCutProverCompiler.RunView → AspisR1.RawCutProverCompiler.RunView → Prop
'AspisR33.SameView33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.r1_chain_ignore33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf pf' : AspisR1.LiteralByteProtocol.Proof),
  (∀ (i : ℕ), i ≠ 33 → pf i = pf' i) →
    ∀ n < 33,
      (AspisR1.LiteralByteProtocol.protocol D).chain H pub pf n =
        (AspisR1.LiteralByteProtocol.protocol D).chain H pub pf' n
'AspisR33.r1_chain_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.builder_congr : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (v v' : AspisR1.RawCutProverCompiler.RunView),
  AspisR33.SameView33 v v' →
    AspisR1.BinCompiledRunWordStability.wordsFromRun D v = AspisR1.BinCompiledRunWordStability.wordsFromRun D v'
'AspisR33.builder_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.extractor_words_congr : ∀ (v v' : AspisR1.RawCutProverCompiler.RunView),
  AspisR33.SameView33 v v' →
    AspisR1.RawCutWordsFromRunExecutableBin.wordsFromRun v = AspisR1.RawCutWordsFromRunExecutableBin.wordsFromRun v'
'AspisR33.extractor_words_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.extractor_input_congr : ∀ (v v' : AspisR1.RawCutProverCompiler.RunView),
  AspisR33.SameView33 v v' →
    v.2.1.1 = v'.2.1.1 ∧
      AspisR1.RawCutWordsFromRunExecutableBin.initialWordsFromRun v =
          AspisR1.RawCutWordsFromRunExecutableBin.initialWordsFromRun v' ∧
        AspisR1.RawCutWordsFromRunExecutableBin.finalWordFromRun v =
          AspisR1.RawCutWordsFromRunExecutableBin.finalWordFromRun v'
'AspisR33.extractor_input_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.verifier_input_congr : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (i j : AspisR1.OraclePortStoredExperimentC4.Input),
  AspisR33.SameInput33 i j → AspisR33.HitMass.verifier D d i = AspisR33.HitMass.verifier D d j
'AspisR33.verifier_input_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.original_ignore33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (P P' : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisV8R19.MemoizedProgramLaw.eval H P).1 = (AspisV8R19.MemoizedProgramLaw.eval H P').1 →
    AspisR33.SameInput33 (AspisV8R19.MemoizedProgramLaw.eval H P).2 (AspisV8R19.MemoizedProgramLaw.eval H P').2 →
      AspisR33.SameView33
        (AspisR1.OraclePortStoredExperimentC4.view
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D d P)))
        (AspisR1.OraclePortStoredExperimentC4.view
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.original D d P')))
'AspisR33.original_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.recorded_ignore33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (P P' : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisV8R19.MemoizedProgramLaw.eval H P).1 = (AspisV8R19.MemoizedProgramLaw.eval H P').1 →
    AspisR33.SameInput33 (AspisV8R19.MemoizedProgramLaw.eval H P).2 (AspisV8R19.MemoizedProgramLaw.eval H P').2 →
      AspisR33.SameView33
        (AspisR1.OraclePortStoredExperimentC4.view
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.annotated D d P)))
        (AspisR1.OraclePortStoredExperimentC4.view
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.HitMass.annotated D d P')))
'AspisR33.recorded_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.exp_ignore33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (P P' : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisV8R19.MemoizedProgramLaw.eval H P).1 = (AspisV8R19.MemoizedProgramLaw.eval H P').1 →
    AspisR33.SameInput33 (AspisV8R19.MemoizedProgramLaw.eval H P).2 (AspisV8R19.MemoizedProgramLaw.eval H P').2 →
      AspisR33.SameView33 (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P))
        (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P'))
'AspisR33.exp_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.exp_extractor_input_ignore33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P P' : AspisR1.OraclePortStoredExperimentC4.Prover)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisV8R19.MemoizedProgramLaw.eval H P).1 = (AspisV8R19.MemoizedProgramLaw.eval H P').1 →
    AspisR33.SameInput33 (AspisV8R19.MemoizedProgramLaw.eval H P).2 (AspisV8R19.MemoizedProgramLaw.eval H P').2 →
      (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P)).2.1.1 =
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P')).2.1.1 ∧
        AspisR1.RawCutWordsFromRunExecutableBin.initialWordsFromRun
              (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P)) =
            AspisR1.RawCutWordsFromRunExecutableBin.initialWordsFromRun
              (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P')) ∧
          AspisR1.RawCutWordsFromRunExecutableBin.finalWordFromRun
              (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P)) =
            AspisR1.RawCutWordsFromRunExecutableBin.finalWordFromRun
              (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P'))
'AspisR33.exp_extractor_input_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.replaceSlot33 : AspisR1.LiteralTranscript.Message →
  AspisR1.OraclePortStoredExperimentC4.Prover → AspisR1.OraclePortStoredExperimentC4.Prover
'AspisR33.replaceSlot33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.exp_replaceSlot33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover) (m : AspisR1.LiteralTranscript.Message)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisR33.SameView33 (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P))
    (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D (AspisR33.replaceSlot33 m P)))
'AspisR33.exp_replaceSlot33' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.exp_replaceSlot33_extractor : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (P : AspisR1.OraclePortStoredExperimentC4.Prover) (m : AspisR1.LiteralTranscript.Message)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P)).2.1.1 =
      (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D (AspisR33.replaceSlot33 m P))).2.1.1 ∧
    AspisR1.RawCutWordsFromRunExecutableBin.initialWordsFromRun
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P)) =
        AspisR1.RawCutWordsFromRunExecutableBin.initialWordsFromRun
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D (AspisR33.replaceSlot33 m P))) ∧
      AspisR1.RawCutWordsFromRunExecutableBin.finalWordFromRun
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D P)) =
        AspisR1.RawCutWordsFromRunExecutableBin.finalWordFromRun
          (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.exp D (AspisR33.replaceSlot33 m P)))
'AspisR33.exp_replaceSlot33_extractor' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisR33.accepted_run_pair33 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisV8R19.DuplexFrames.Bytes)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (pub : AspisR1.LiteralTranscript.Public)
  (pf : AspisR1.LiteralByteProtocol.Proof),
  (AspisV8R19.MemoizedProgramLaw.eval H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf)).2 = true →
    have T := AspisR33.transcriptR33 (AspisR33.pr D) s H pub pf 40;
    ∃ p q i c,
      AspisOneTx.parseReachedS s (AspisR1.LiteralTranscript.erasePrefix T) = some p ∧
        AspisR1.OraclePortSelectedDraft.queries (AspisOneTx.take33 (AspisR1.LiteralTranscript.erasePrefix T)) = some q ∧
          AspisR1.OraclePortStoredDecisionDraftC4.input p q
                (AspisOneTx.take33 (AspisR1.LiteralTranscript.erasePrefix T)) =
              some i ∧
            T.rounds[33]? =
                some
                  (AspisR33.claimsMessage (Polynomial.eval i.data.alpha1 i.data.p1)
                      (AspisFuture.StageD.rhs2Of AspisR1.LiteralOpeningView.eK
                        (AspisR1.SelectedChallengeMap.rhoOf i.rho) (AspisR1.QueryResidualBridge.values i.data q)),
                    c) ∧
              AspisOneTx.decodePairS
                  (AspisR33.claimsMessage (Polynomial.eval i.data.alpha1 i.data.p1)
                    (AspisFuture.StageD.rhs2Of AspisR1.LiteralOpeningView.eK (AspisR1.SelectedChallengeMap.rhoOf i.rho)
                      (AspisR1.QueryResidualBridge.values i.data q))) =
                some
                  (Polynomial.eval i.data.alpha1 i.data.p1,
                    AspisFuture.StageD.rhs2Of AspisR1.LiteralOpeningView.eK (AspisR1.SelectedChallengeMap.rhoOf i.rho)
                      (AspisR1.QueryResidualBridge.values i.data q))
'AspisR33.accepted_run_pair33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Handoff

Established: the strengthened derived-message FinalPart/decision/checks chain;
word-enrichment transport; actual NEW-run own-parser row-33 equality and canonical
pair decode; stored causal Starts/Compiler/Decision/recorded/projected wrappers;
the NEW exp definition; unchanged 136+975 and Q+1111 envelopes; all-prover
ignored-slot trace/acceptance/extractor-input invariance. Full statements,
references, limits and receipts are above. No prover row-33 query, decoder or
stored-proof correctness premise was added. Existing acceptance, authentication,
collision and hq conditions retain their OLD roles. The new messageDef is
constructed from NEW checks; reader agreement is proved using the decision's
own successful parser facts.

Reused versus new: 2a and the cached R1/r6 generic arithmetic, codecs, typed
readers, observation/recovery and recording laws are unchanged. The new causal
instances, derived-message checks, acceptance plumbing, ignored-slot/extractor
laws, focused compilation and full declaration/axiom audit are new. No old
probability theorem was applied to an H-dependent prover or attributed to exp.

Remaining: lead review of 2b; 2c effective-message address/run correspondence and
first-read follow with arbitrary prior prover queries and cached squeeze/advance
answers; then final literal/word decoding, weighted charging/no-third-route,
FailureBound joins and both top model theorems; later coherent release replay
and Rust/source/artifact refinement. No out-of-scope edit was required.

Next deliverable: lead 2b review, then the authorized 2c effective-message
address/first-read follow bridge, retaining the full prior prover trace and
unchanged constants. No 2c proof or weighting work was started. No push or merge.
Model record, nothing about the Rust proved.

Status: target not yet established.

## Lead review of phase 2b (zk-11, 15 November 2026)

Accepted. I checked:
- FinalPartR33: it is the old FinalPart plus `m33 = claimsMessage claimS rhs2`, and `FinalPartR33.toOld` proves that dropping the equality gives the old one.
- AspisChecksR33: it is built from the decision and never assumed.
- `exp D P = HitMass.projected D dV_aspisR33 P` (AspisR33Experiment.lean:107) runs through `Decision.verifier`, which binds `rowsR33`; I confirmed it in AspisR33Execution.lean:98-102.
- `projected_first_reads` gives Q+1111 under the unchanged hq.
- `exp_replaceSlot33` and `exp_replaceSlot33_extractor` quantify over every D, P, H and m with no hypotheses.
- No existing file was edited.
- R33-2b-audit-2 on the host: exit 0; 134 declarations depend on [propext, Classical.choice, Quot.sound] and one on [Quot.sound] alone; no sorry.
Not established, and correctly not claimed: the first-read follow with arbitrary prior prover queries, the no-third-route charge, the weighted hit mass, the top theorems and Rust refinement.
Phase 2c is authorized: jobs 4 and 5 of section 6. Status: target not yet established.
