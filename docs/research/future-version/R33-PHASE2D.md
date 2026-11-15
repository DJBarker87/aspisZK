# Lane R33 phase 2d — compiled weighted-accounting prefix

Status: target not yet established.

15 November 2026; Stream A, lane R33. This is a **coherent compiled prefix**
under the phase-2d handoff provision, not completion of jobs 6 and 7. Base
revision `8940928cfa7a6ef28eb716da26ce895103f097ea`, branch `aspis/r33-model-20261115`.
Model record, nothing about the Rust proved. No push or merge.

## Established and precise boundary

The NEW causal charged experiment, its deterministic weighted start bound,
chronological recovery into the full NEW experiment, and its weighted classifier
hit-mass bound compile on the pinned host. In particular:

- `AspisR33.ChargePrefix.base` binds the canonical stored-input prover and the
  actual causal row runner. Unlike OLD's projected pair prover, it retains the
  stored bytes until row execution, since deriving row 33 needs those bytes.
  Projection to the unchanged RunView occurs after execution.
- `ChargePrefix.charged` records that Program and enriches its returned proof.
  Neither definition calls an H-dependent prover or materializes an effective
  proof inside an executable prover. `base_eval` identifies its full trace with
  `FinalRun.proverPrefix D (canon P) H`; `starts` retains Q+41.
- `RowStarts40.{row_weight40,rows_weight40,verifier_weight40}` are causal
  counterparts using pointwise effective-message laws. OLD sampler density,
  charge40, capMax, rowCharge40 and verifierCharge40 are reused verbatim.
- `ChargedWeight40.charged_weight40` bounds the actual charged trace by
  Q*capMax + verifierCharge40, with exactly OLD hq. The prover's whole trace is
  counted, including prequeries, repeats and cached squeeze/advance queries.
- `HitMass.chronological_prefix` and `recovered_eval` connect the NEW charged
  Program to the full NEW projected Program for **every** terminal decision d.
  The prefix includes the actual prover trace. Recovery uses a consistent full
  recorded trace, not an empty prior or a freshness hypothesis.
- `ChargedHitMass40.restricted_union_bound_weighted40` proves the weighted
  classifier-prefix hit bound for every decodePair, D, d, P and Q with OLD hq.
- `ChargedFinalDecoding.base_words` identifies the charged compiler's builder
  with the full compiler's builder through the 2c effective data view.
  `ChargedFinalDecoding.final_decodes` proves the 2c late-row conclusion on the
  **charged prefix itself**, using the same five OLD premises interpreted in NEW.
  Its submitted late payload range is 34–39; submitted slot 33 is unconstrained.
  It uses 2c's actual-prior W3/W4 path, not a new decoder or stored-proof premise.

This establishes numeric charging and late-row follow at the charged earliest
read. It **does not yet establish the complete no-third-route theorem** linking
an accepted bad transcript to that charged event. In particular, an all-row
first-hit adapter and the early-row decoding transport still have to be composed
with the accepted checks. A numeric upper bound alone is not that event join.
No new premise, changed budget/constant/RHS, counterexample, OOM, or resource-stop
obstruction was encountered. The boundary is unfinished composition, not a
proof that either requested top statement is false.

Only NEW Lean files and this evidence/record were added. All OLD modules remain.
Every changed module excludes the external-certificate and one-fold paths;
these results concern the packed verify_hooked model and two-fold schedule.

## Actual import and focused compile order

1. AspisR33RowStarts40
2. AspisR33ChargePrefix
3. AspisR33ChargedWeight40
4. AspisR33ChargeHitMass
5. AspisR33ChargedHitMass40
6. AspisR33ChargedFinalDecoding (depends on 4 and 2c)
7. AspisR33Phase2DPrefixAudit (statement printing; also imports OLD top)

The smallest new file was compiled first. Dependent compiles were launched only
after predecessor success. Items 5 and 6 are independent consumers of 4.
No package-wide, unchanged regression, complete manifest, arithmetic gate,
Rust/SBF/Aeneas job or cold dependency build was run.

## Host commands and receipts

Host: `dombarker@100.108.41.90`.
W=`/home/dombarker/project-offloads/future-version-20261111`.
Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Release.
The r6 source pin is `8a493a87b55966aa2bcc16ec0348d874dbd14f15`.
Exact scripts, their hashes, every argv, admission log and receipt file are in
[evidence/r33-phase2d/host-evidence.json](evidence/r33-phase2d/host-evidence.json).
All new target SHA-256 values are printed by the compiler before elaboration.
The base revision above plus the per-attempt source hash identifies the source
snapshot, including failed attempts. Final hashes and direct-import source/object
hashes are retained in the same JSON. All 15 resolved sources/objects exist;
all 15 host source hashes equal their corresponding local source texts.
Unchanged transitive objects reuse the pinned 2a/2b/2c/r6 evidence; they were not
replayed or newly certified by this run.

Each attempt used:

```sh
nohup bash "$W/fv_slot.sh" R33-2d-<attempt> 300 \
  bash "$W/r33/compile.sh" <target> > "$W/r33/<attempt>.launch.log" 2>&1 < /dev/null &
```

The driver invokes:

```sh
lake env lean -j1 -M7000 -DElab.async=false -R src -o "out/$1.olean" "src/$1.lean"
```

`LEAN_PATH` is exactly, in order:

```text
W/r33/out
W/x3/map4-old/out
W/x3/l187-carried4
/home/dombarker/project-offloads/codex-cx-replay-l187-20261109/base_ref
```

The overlay is first; r6 and carried objects are read only. Source/object writes
on the host are under W/r33; the required fv_slot wrapper creates its standard
W/receipts records. No process control on foreign PIDs, deletions, cap increase,
key cleanup or object-tree copies occurred. Each job had MemoryHigh=6 GiB,
MemoryMax=8 GiB and MemorySwapMax=0. Admission logs record host reservations,
available memory and load. Every attempt reports zero swaps and all memory
counters low/high/max/oom/oom_kill/oom_group_kill zero.

| Attempt | Target | Exit | Wall | Peak RSS kB | Swaps | Cgroup peak bytes |
|---|---|---:|---|---:|---:|---:|
| R33-2d-charged-decodes-1 | AspisR33ChargedFinalDecoding | 0 | 0:02.40 | 4200060 | 0 | 447279104 |
| R33-2d-hitmass-1 | AspisR33ChargeHitMass | 1 | 0:02.07 | 4172316 | 0 | 436146176 |
| R33-2d-hitmass-2 | AspisR33ChargeHitMass | 0 | 0:02.15 | 4192656 | 0 | 447406080 |
| R33-2d-prefix-1 | AspisR33ChargePrefix | 1 | 0:02.58 | 4175432 | 0 | 439660544 |
| R33-2d-prefix-2 | AspisR33ChargePrefix | 0 | 0:02.29 | 4195228 | 0 | 449867776 |
| R33-2d-prefix-audit-1 | AspisR33Phase2DPrefixAudit | 0 | 0:02.46 | 4186100 | 0 | 452108288 |
| R33-2d-rowweights-1 | AspisR33RowStarts40 | 1 | 0:02.05 | 4167272 | 0 | 441028608 |
| R33-2d-rowweights-2 | AspisR33RowStarts40 | 1 | 0:02.10 | 4168900 | 0 | 452018176 |
| R33-2d-rowweights-3 | AspisR33RowStarts40 | 1 | 0:02.10 | 4168816 | 0 | 437313536 |
| R33-2d-rowweights-4 | AspisR33RowStarts40 | 0 | 0:02.05 | 4187988 | 0 | 445345792 |
| R33-2d-weight-1 | AspisR33ChargedWeight40 | 0 | 0:02.23 | 4191156 | 0 | 451518464 |
| R33-2d-weighted-hit-1 | AspisR33ChargedHitMass40 | 0 | 0:02.12 | 4187024 | 0 | 444379136 |

Failed attempts are retained as elaboration failures, not proofs. rowweights-1,
-2 and -3 lacked the namespace that exposes Table (the final fix opens
AspisV8PairedCommitment); prefix-1 needed explicit pure-terminal evaluation and
append normalization in base_eval; hitmass-1 left an existential tail metavariable
unassigned after associativity, fixed by choosing the whole remaining suffix.
The corresponding successful attempts are rowweights-4, prefix-2 and hitmass-2.
No failure was resolved by changing a premise or increasing a limit. `sorryAx`
in the failed elaboration stdout is Lean's failed-declaration placeholder;
all committed declarations and the successful prefix audit have only the
expected `[propext, Classical.choice, Quot.sound]`.

## Declaration audit and full source contracts

The prefix audit (`R33-2d-prefix-audit-1`, exit 0) prints every public declaration
below, and their axioms, with `pp.universes=false`, `pp.fullNames=true`,
`pp.explicit=true`, `format.width=120`.
Full unabridged Lean output:
[evidence/r33-phase2d/prefix-audit-output.txt](evidence/r33-phase2d/prefix-audit-output.txt).
The file:line index is
[evidence/r33-phase2d/declarations.json](evidence/r33-phase2d/declarations.json).
This is a prefix audit. The requested single axioms audit of the **two NEW top
theorems**, independent top constant walk and final coherent NEW top-closure
replay have **not run**; neither NEW top exists yet. No historical top audit or
passing import is reported as the missing NEW audit.

The exact source-level definitions and theorem statements follow. Types printed
by Lean, including all implicit arguments and instances, are in the audit above.

### AspisR33RowStarts40 — `AspisR33.RowStarts40`

Source SHA-256 `73497a001111a36a6be001caf026e2ac0c08f9e7dbe5b8beab115c161008df85`.

**AspisR33RowStarts40.lean:17 — row_weight40**

```lean
theorem row_weight40 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (n : Nat) (hn : n < 40) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (eval H (chainR33 (pr D) s H pub pf n).toProgram).1 ≤ rowCharge40 n
```

**AspisR33RowStarts40.lean:25 — rows_weight40**

```lean
theorem rows_weight40 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (ns : List Nat) (hns : ∀ n ∈ ns, n < 40) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (ns.map (fun n => (eval H (chainR33 (pr D) s H pub pf n).toProgram).1)).flatten ≤
        (ns.map rowCharge40).sum
```

**AspisR33RowStarts40.lean:34 — verifier_weight40**

```lean
theorem verifier_weight40 (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : RawCutProverCompiler.Proof) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (eval H (Starts.verifier D s d pub pf)).1 ≤ verifierCharge40
```

### AspisR33ChargePrefix — `AspisR33.ChargePrefix`

Source SHA-256 `a85520ffe823419b5bd439ac5474b52ec059a7c3d12749d2080499bb30f89332`.

**AspisR33ChargePrefix.lean:17 — prover**

```lean
abbrev prover (P : Prover) := canon P
abbrev pureDecision : Decision := fun _ _ _ => .done true
```

**AspisR33ChargePrefix.lean:18 — pureDecision**

```lean
abbrev pureDecision : Decision := fun _ _ _ => .done true
```

**AspisR33ChargePrefix.lean:20 — base**

```lean
def base (D : LiteralByteProtocol.Decoder) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment :=
  bind (HitMass.original D pureDecision (prover P)) fun v =>
    .done ((v.1.statement, v.1.proof), v.2)
```

**AspisR33ChargePrefix.lean:25 — charged**

```lean
def charged (D : LiteralByteProtocol.Decoder) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment :=
  bind (OracleProgramRecording.record (base D P)) fun v =>
    .done ((v.2.1.1, RawCutTranscriptRun.proof
      (BinCompiledRunWordStability.wordsFromRun D v) v.2.1.2), true)
```

**AspisR33ChargePrefix.lean:31 — base_eval**

```lean
theorem base_eval (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    eval H (base D P) =
      (FinalRun.proverPrefix D (canon P) H,
        (((eval H (canon P)).2.statement, (eval H (canon P)).2.proof), true))
```

**AspisR33ChargePrefix.lean:40 — charged_eval**

```lean
theorem charged_eval (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    eval H (charged D P) =
      ((eval H (base D P)).1,
        (((eval H (base D P)).2.1.1, RawCutTranscriptRun.proof
          (BinCompiledRunWordStability.wordsFromRun D (eval H (base D P)))
          (eval H (base D P)).2.1.2),true))
```

**AspisR33ChargePrefix.lean:48 — base_trace**

```lean
theorem base_trace (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (base D P)).1 = (eval H (canon P)).1 ++
      (eval H (Starts.verifier D (eval H (canon P)).2.stored (fun _ _ => true)
        (eval H (canon P)).2.statement (eval H (canon P)).2.proof)).1
```

**AspisR33ChargePrefix.lean:55 — starts**

```lean
theorem starts (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    DecodedFirstReadUnionBound.decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
      (eval H (charged D P)).1 ≤ Q+41
```

### AspisR33ChargedWeight40 — `AspisR33.ChargedWeight40`

Source SHA-256 `c14967be1706f41264736ba756b83cb7bfcb13c0322a7190ec1d055490c162b7`.

**AspisR33ChargedWeight40.lean:17 — charged_weight40**

```lean
theorem charged_weight40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
      (eval H (ChargePrefix.charged D P)).1 ≤
      (Q : ℚ) * capMax + verifierCharge40
```

### AspisR33ChargeHitMass — `AspisR33.HitMass`

Source SHA-256 `dcb72470d8b5cec9531353b4f2c02756788e99b764ceacbfb5f82f6862b78ebb`.

**AspisR33ChargeHitMass.lean:19 — chronological_prefix**

```lean
theorem chronological_prefix (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (projected D d P)).1 =
      (eval H (ChargePrefix.charged D P)).1 ++ tail
```

**AspisR33ChargeHitMass.lean:30 — recovered**

```lean
def recovered (D : LiteralByteProtocol.Decoder) (P : Prover)
    (run : RawCutProverCompiler.RunView) : RawCutProverCompiler.RunView :=
  eval (OracleProgramReplay.oracleOf run.1) (ChargePrefix.charged D P)
```

**AspisR33ChargeHitMass.lean:34 — recovered_eval**

```lean
theorem recovered_eval (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) :
    recovered D P (eval H (projected D d P)) = eval H (ChargePrefix.charged D P)
```

**AspisR33ChargeHitMass.lean:43 — Classifier**

```lean
abbrev Classifier := LiteralTranscript.Prefix → LiteralTranscript.Message →
  Table Bytes State → LiteralTranscript.Challenge → Prop
```

**AspisR33ChargeHitMass.lean:46 — prefixHit**

```lean
abbrev prefixHit (cls : Classifier) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (run : RawCutProverCompiler.RunView) : Prop :=
  hitsChain3 AspisRows40.FinalStarts.decFinal cls emptyTable (recovered D P run).1
```

**AspisR33ChargeHitMass.lean:50 — hit_mass**

```lean
theorem hit_mass (cls : Classifier) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) :
    lazyMean (projected D d P) emptyTable (fun run => indicator (prefixHit cls D P run)) =
      lazyMean (ChargePrefix.charged D P) emptyTable (fun run => indicator
        (hitsChain3 AspisRows40.FinalStarts.decFinal cls emptyTable run.1))
```

**AspisR33ChargeHitMass.lean:60 — mass_of_recovered**

```lean
theorem mass_of_recovered (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (f : RawCutProverCompiler.RunView → ℚ) :
    lazyMean (projected D d P) emptyTable (fun run => f (recovered D P run)) =
      lazyMean (ChargePrefix.charged D P) emptyTable f
```

### AspisR33ChargedHitMass40 — `AspisR33.ChargedHitMass40`

Source SHA-256 `8d8acec3a2f20b2ee7cd194b7bbe263ecfa17ed189ad7dddf78c0aa1c38f7b31`.

**AspisR33ChargedHitMass40.lean:17 — restricted_union_bound_weighted40**

```lean
theorem restricted_union_bound_weighted40 (decodePair : AspisAcceptance.Codec)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (HitMass.projected D d P) emptyTable
      (fun run => indicator (HitMass.prefixHit (classifier40 decodePair) D P run)) ≤
      (Q : ℚ) * capMax + verifierCharge40
```

### AspisR33ChargedFinalDecoding — `AspisR33.ChargedFinalDecoding`

Source SHA-256 `09828f157eac7bb6f0ea7dad897c0f75268bda57f7c35ac6dce65a491f343d70`.

**AspisR33ChargedFinalDecoding.lean:18 — base_words**

```lean
theorem base_words (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    BinCompiledRunWordStability.wordsFromRun D (eval H (ChargePrefix.base D P)) =
      BinCompiledRunWordStability.wordsFromRun D
        (view (eval H (HitMass.original D dV_aspisR33 (canon P))))
```

**AspisR33ChargedFinalDecoding.lean:31 — final_decodes**

```lean
theorem final_decodes (D : LiteralByteProtocol.Decoder) (P : Prover)
    (Q : Nat) (H : Bytes → State)
    (hQ : firstReads emptyTable (eval H (ChargePrefix.base D P)).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (eval H (ChargePrefix.base D P)).1)
    (format : RWireCheckedFormat.Format (eval H (ChargePrefix.base D P)).2.1.2)
    (tag : (eval H (ChargePrefix.base D P)).2.1.1.tag = 2)
    (late : FinalShape.LatePayload (eval H (ChargePrefix.base D P)).2.1.2) :
    FinalDecoding.FinalDecodes D (eval H (canon P)).2.stored H
      (eval H (ChargePrefix.charged D P))
```

## Before/after top statement record — incomplete AFTER

The **OLD** `AspisFailureBoundModel.failure_bound40P_model` and
`failure_le_per_query_model` were both printed by Lean in the prefix audit
above, in full with the stated pp settings. Their existing source is
AspisFailureBoundModel.lean:34 and :43. The NEW versions below are the required
unproved targets, **not Lean-printed established declarations**. The final
before/after audit remains pending until those declarations exist.

```lean
theorem failure_bound40P_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454

theorem failure_le_per_query_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      ((Q : ℚ) + 1) / 2^100
```

No change to D/P/Q, hq, hQ, failureMass, extractor, R1 relation, constants or RHS
is proposed. `AspisR33.exp` already exists from 2b; this run did not redefine it.

## Explicit OLD/NEW execution-definition differences

The replacement environment is not a renaming of OLD's top theorem:

| OLD | NEW | Difference |
|---|---|---|
| submitted pf 33 | claimsMessage / read33Bytes / derived33 | pure parsing of stored bytes and erased first-33 prefix; internally encoded pair, total fallback |
| FS2 protocol with msg pf i = pf i | ProtocolR33 / protocolR33 / pr | message takes stored bytes and prior prefix, derives row 33; other slots unchanged |
| FS2 transcript / chain / rows | transcriptR33 / chainR33 / rowsR33 | causal sequential execution, no mathematical transcript replay inside Program |
| AspisRows40.Starts.verifier | AspisR33.Starts.verifier | stored-input causal rows, pure terminal |
| AspisOneTx.FinalPart / verifyS / arithmeticS / dV_aspis | FinalPartR33 / verifySR33 / arithmeticSR33 / dV_aspisR33 | derived-message equality and the same decision query budget |
| AspisChecks | AspisChecksR33 | check data includes internal row-33 equality, constructed from acceptance |
| AspisRec40.Decision verifier/original/compiled/annotated/recorded | AspisR33.Decision counterparts | explicit stored argument, causal row runner and recording |
| AspisRec40.Compiler.compiled | AspisR33.Compiler.compiled | causal pure-terminal recording with stored bytes |
| AspisRec40.HitMass verifier/original/compiled/recorded/annotated/projected | AspisR33.HitMass counterparts | stored causal verifier, same generic recorded experiment/output carrier |
| AspisFailureBound.exp | AspisR33.exp | projected experiment uses dV_aspisR33 and causal wrappers |
| OLD ChargePrefix prover/base/charged | NEW ChargePrefix counterparts | retains canonical stored Input during execution; projects and enriches after causal rows |
| OLD HitMass recovered/prefixHit | NEW counterparts | recovery executes the NEW charged Program |
| submitted late shape starting at 33 | FinalShape.LatePayload / FinalLiteral.LateLiteral starting at 34 | row 33 is internally generated, not constrained in submitted proof |
| OLD FinalDecodes/Valid40/effective-run contracts | NEW final decoding and effective-message contracts | causal chain/message and submitted-late range; pointwise effective proof is data only |

The source-level definitions above and the 2a/2b/2c full contracts specify these
substitutions, including inherited decoder/extractor fields. The unchanged
mathematical charge/density definitions are not replaced. None of these model
changes claims a Rust/source-to-model or artifact refinement.

## Handoff

Established: the six NEW modules compile; weighted causal accounting,
chronological recovered-prefix transport for every decision, weighted classifier
hit mass, and charged-prefix final decoding with no added premise. Reused:
2a/2b/2c causal execution/checks/budgets/W3/W4, OLD generic row density and weighted
first-read union bound, and the pinned r6/carried objects. New evidence is exactly
the focused receipts and prefix statement/axiom audit above.

Remaining in 2d: NEW early-row decoding and all-row first-hit adapter;
accepted checks and extractor word alignment on the NEW full run; CleanRun /
CleanJoin / AcceptanceLinkR40 / FailureBound / FailureBoundJoined / NumericBound /
FailureBoundModel; the complete no-third-route accepted-event composition;
both NEW top theorems, their complete Lean-printed AFTER statements; one top
axioms audit, independent constant walk, and one focused coherent final replay of
the complete NEW closure (new modules and modules depending on them only).
Do not run that replay now against an incomplete top or treat this prefix audit
as its receipt. Retain the ignored-slot/row-35 counterexample boundaries.

Next concrete deliverable: prove NEW `CleanRun.decodes_r1rows` by transporting
R1 first-33 decoding through the causal prefix split; combine it with
`AspisR33.ChargedFinalDecoding.final_decodes` into all-row decoding; adapt
`StartChargeHit.hit_implies_chain` to the causal/effective data view and connect
accepted transcript hits to `AspisR33.HitMass.prefixHit`. That is the exact next
consumer of this charged prefix. Keep the full actual P trace and unchanged hq.
Do not pass effectiveProof to any probability theorem or executable prover.

Rust refinement, deployed artifact connection and campaign accounting remain
out of scope and unproved. No push or merge.

Status: target not yet established.

## Lead review of the phase-2d prefix (zk-11, 15 November 2026)

Accepted (3d2c623e48a).
- `RowStarts40.verifier_weight40` bounds the causal verifier's decoded first-read weight by the unchanged `verifierCharge40`. It goes through `starts_effective` and the old lemma, so row 33's verifier read is charged at rowCharge40 33 = capLambda inside it.
- `ChargedHitMass40.restricted_union_bound_weighted40` gives `Q·capMax + verifierCharge40` for `HitMass.projected` of the NEW decision, under exactly the old hq. No new term is added.
- No sorry, axiom or raised limit appears.
Still to prove: the accepted-event / no-third-route join (early-row decoding and the all-row first-hit adapter), both top theorems, the audit, the constant walk and the focused closure replay. Authorized to continue. Status: target not yet established.


## Continuation part 2: accepted-event join and NEW model closure (15 November 2026)

Status: target not yet established.

Continuation base `00eb674c3dfdcf2b7d1fd35b4b371502d12b13f3` (the lead review),
with the accepted proof prefix `3d2c623e48a`. This section supersedes the remaining
**model join/top theorem** obligations in the earlier handoff; the earlier
prefix and failed-attempt records remain historical evidence. Model only:
packed `verify_hooked`, Merkle last, two-fold schedule; external-certificate
`verify_with_certificate` and the one-fold variant remain excluded. No Rust,
OLD Lean source, existing R33 prefix source, constant, budget, failure observable,
extractor or R1 relation was changed. No push or merge.

### Established chain and no-third-route composition

The NEW chain is now in actual import order:
`AspisR33CleanRun`, `AspisR33CleanFactsCore`,
`AspisR33CleanTagVerifier`, `AspisR33CleanTag` and `AspisR33CleanWords`
(the last two are independent), `AspisR33CleanFacts`,
`AspisR33FailureBound`, `AspisR33CleanJoin`,
`AspisR33FailureBoundJoined`, `AspisR33NumericBound`,
`AspisR33FailureBoundModel`. The independent
`AspisR33AcceptanceLinkR40` precedes FailureBound. OLD modules remain intact.

* `CleanRun.base_split` and `words_base_eq` compare the actual causal base
  with the genuine R1 first-33 prefix. `charged_split` preserves the submitted
  output pair and words across the chronological extension.
* `CleanRun.decodes_r1rows` transports R1 decoding at the table before the
  earliest read, then extends follow through the causal suffix. It covers
  n<33, retaining the actual entire prover trace. `decodes40_of_final` joins
  it with the late-row interface; `decodes40` also discharges that interface
  directly using the accepted charged final-decoding theorem.
* `CleanRun.hit_implies_chain` is the all-row first-hit adapter. It applies
  StartChargeHit to a **pointwise effective data view**, with exactly the same
  chronological trace, decFinal, tableBefore and traceFrom. That view is never
  an executable prover and never an input to a probability theorem.
  `charged_reads` and `hit_in_prefix` instantiate the adapter on the actual
  charged experiment, including prequeries, repeats and cached answers.
* `CleanFacts.accepted_checks40` uses the NEW checked-acceptance theorem.
  `format_of_checks` transports syntax only on the genuine first 33 entries.
  `words_recorded` proves builder stability through recording/replay;
  `word_alignment40` identifies the unchanged executable extractor's words
  with those used to enrich the actual NEW output. `accepted_tag` derives tag 2
  from the NEW decision's guard. None is an extra top hypothesis.
* `AcceptanceLink.transcript_take33` identifies the causal prefix with R1.
  `aspis_relation` and `FailureBound.clean_core` use the unchanged acceptance
  algebra on that prefix and NEW checks, preserving the R1 spend relation.
* `CleanJoin.hit_in_prefix40` derives format, tag and submitted 34–39 payload
  shape from acceptance, bounds first reads on the causal base by Q+1111,
  and carries the collision exclusion down the chronological prefix. It joins
  all-row decoding to the accepted transcript hit, then uses recovered_eval
  to obtain the event measured by NEW ChargedHitMass40.
* `CleanJoin.no_third_route` closes that accepted-event implication under
  exactly hq, and pairs it with the actual charged weight bound and
  rowCharge40 33 = capLambda. `read_owners` proves the exhaustive split of
  every charged read between the actual canonical prover and the causal
  verifier. The first occurrence is selected on this same trace by tableBefore;
  no terminal/replay-only third charge is introduced.

This is the missing **event join**, not just reuse of the prefix's numeric
weight bound. At row 33, NEW charged final_decodes follows from the earliest
read into the actual derived prefix/message/challenge. A prover prequery of
that address is inside its complete at-most-Q trace, bounded by
`charge40_le_capMax` and Q*capMax. The verifier's generated row-33 sampler
is covered by `RowStarts40.row_weight40` at the unchanged
`rowCharge40_33`; `verifier_weight40` and
`verifierCharge40_eq = verifierCharge + capLambda + 6*capRound` include it
already. A prequeried squeeze/advance is handled by the existing own/pending
bfollow law, not by a freshness assertion. No restriction on P's queries,
submitted slot 33, D, or stored bytes is assumed.

`FailureBound.clean40` supplies the unchanged R1 CleanAcceptedModel on NEW exp.
The collision mass uses NEW projected_first_reads at Q+1111; the hit mass uses
NEW restricted_union_bound_weighted40 at Q*capMax+verifierCharge40.
Joined composes the three event interfaces; `FailureBoundModel.final_decoding40`
discharges its sole intermediate final-decoding proposition with the five OLD
premises interpreted in NEW. NumericBound reuses only AspisNumeric.rhs_per_query.
Both top declarations retain exactly OLD hq, and the per-query theorem retains
exactly OLD hQ. There is no added Lambda term or changed RHS.

Full Lean-printed statements for every public new definition/theorem (including
all expanded implicit parameters and instances) are in
[part2/audit-output.txt](evidence/r33-phase2d/part2/audit-output.txt).
The exact file:line index is
[part2/declarations.json](evidence/r33-phase2d/part2/declarations.json).
The split of OLD CleanA/B/Tag/Words/Clean into the NEW facts files is proof
factoring; it adds no executable experiment definition or correctness field.

### Before/after statements, in full

The four unabridged **Lean-printed** #check results, with pp.universes=false,
pp.fullNames=true, pp.explicit=true and format.width=120, are retained in
[part2/top-statements.txt](evidence/r33-phase2d/part2/top-statements.txt).
Below is the corresponding complete source notation. Only the experiment in
the observable changes; the carrier, quantifiers, written premises, failureMass,
scan term and right-hand sides are unchanged.

```lean
-- BEFORE: namespace AspisFailureBoundModel
theorem failure_bound40P_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454

theorem failure_le_per_query_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      ((Q : ℚ) + 1) / 2^100

-- AFTER: namespace AspisR33.FailureBoundModel
theorem failure_bound40P_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454

theorem failure_le_per_query_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      ((Q : ℚ) + 1) / 2^100
```

`hq_of_done` retains OLD's explicit non-vacuity example, for arbitrary Input
and Q. These theorems quantify over every decoder and stored-input oracle
program, with the actual P trace, not an H-dependent effective-proof adapter.

### Explicit execution-definition differences: OLD versus NEW

The earlier OLD/NEW table remains applicable. In expanded form the differences
consumed by this completed closure are:

1. OLD submitted pf 33 is replaced at execution by NEW claimsMessage,
   parsePrefix33S/read33Bytes/read33/derived33: pure parsing of the same stored
   bytes and erased first-33 prefix, with canonical zero-pair fallback.
2. OLD FS2 message/protocol/transcript/chain/rows at raw pf are replaced by
   ProtocolR33/protocolR33, transcriptR33, chainR33 and rowsR33, with explicit
   stored input and prefix-dependent message at 33. Other slots stay submitted.
3. OLD Starts.verifier is replaced by the stored-input causal Starts.verifier.
   OLD Decision.verifier/original/compiled/annotated/recorded and Compiler.compiled
   are replaced by the R33 causal wrappers. Rows are executed sequentially;
   a mathematical transcript is not replayed inside the prover/runner.
4. OLD FinalPart/verifyS/arithmeticS/dV_aspis and AspisChecks are replaced by
   FinalPartR33/verifySR33/arithmeticSR33/dV_aspisR33 and AspisChecksR33, including
   the constructed internal-message equality. The decision does not add a
   second Lambda read; its budget remains 975, the row budget remains 136.
5. OLD HitMass verifier/original/compiled/recorded/annotated/projected are replaced
   by the R33 stored causal counterparts. NEW exp is precisely
   HitMass.projected D dV_aspisR33 P, retaining canon P and the same output carrier.
6. In accounting, OLD projected-pair ChargePrefix prover/base/charged are replaced
   by the R33 canonical stored-input prover and causal base/charged wrappers;
   projection/enrichment occur after execution. recovered/prefixHit replay this
   NEW charged Program from the actual full trace. They are accounting Programs,
   not replacements for the attacker or changes to failureMass.
7. Submitted LatePayload/LateLiteral/Valid40 ranges start at 34 in NEW; effective
   row 33 is generated internally. FinalDecodes/Decodes40/rounds40 refer to the
   causal prefix, effective message and the actual stored input. effectiveProof
   and effective word-run views are mathematical data only.

Unchanged: all canonical byte/field codecs reused by these definitions; the
prover/input/output carriers; failureMass; the extractor and R1 relation;
classifier/density/charge40/capMax/rowCharge40/verifierCharge40; collision kappa;
query-scan/extractor-abort allowances; every top budget and RHS. The newly added
CleanFacts/clean/join/bound definitions are proof interfaces, and do not redefine
any existing OLD or NEW executable definition.

### Axioms audit and independent constant walk

The single NEW top audit is `R33-2d-audit-part2-1`, exit 0:

```text
'AspisR33.FailureBoundModel.failure_bound40P_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FailureBoundModel.failure_le_per_query_model' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent `AspisR33ConstantWalk` (`R33-2d-constant-walk-1`, exit 0)
expands project constant types and values, including reached inductive
constructors/recursors; only the documented standard-library boundary is
left unexpanded. It reads the same headline-iii classification as the OLD
walk. Both its classifier text and exact SHA-256 are retained in host evidence.
It fails if a root reaches a class-iii module. Results:

| Root | Project modules | Project constants | Library boundary constants | Class iii reached |
|---|---:|---:|---:|---:|
| NEW model_bound | 1035 | 12278 | 4029 | 0 |
| NEW model_per_query | 1039 | 12412 | 4039 | 0 |
| NEW final_decoding40 | 438 | 3665 | 1191 | 0 |
| Both NEW tops | 1039 | 12413 | 4039 | 0 |

All roots report perKind_margin=false. The **import** closure contains 21
classified modules; this is not an import-free claim. Zero above concerns the
proofs' actual constant dependencies, as in the OLD record. Exact outputs and
module/class lists are [part2/constant-walk-output.txt](evidence/r33-phase2d/part2/constant-walk-output.txt)
and [part2/constant-walk.tsv](evidence/r33-phase2d/part2/constant-walk.tsv).

### Principal source references

| Declaration | Source |
|---|---|
| `AspisR33.CleanRun.decodes_r1rows` | `AspisR33CleanRun.lean:76` |
| `AspisR33.CleanRun.hit_implies_chain` | `AspisR33CleanRun.lean:164` |
| `AspisR33.CleanFacts.word_alignment40` | `AspisR33CleanWords.lean:72` |
| `AspisR33.CleanJoin.hit_in_prefix40` | `AspisR33CleanJoin.lean:28` |
| `AspisR33.CleanJoin.no_third_route` | `AspisR33CleanJoin.lean:83` |
| `AspisR33.FailureBound.clean40` | `AspisR33FailureBound.lean:118` |
| `AspisR33.FailureBoundModel.failure_bound40P_model` | `AspisR33FailureBoundModel.lean:23` |
| `AspisR33.FailureBoundModel.failure_le_per_query_model` | `AspisR33FailureBoundModel.lean:31` |

### Focused validation, replay and resource receipts

Host, toolchain, LEAN_PATH order and compile command are exactly the prefix's:
`dombarker@100.108.41.90`, Lean 4.32.0 / `8c9756b28d64dab099da31a4c09229a9e6a2ef35`,
W=/home/dombarker/project-offloads/future-version-20261111,
r6 pin `8a493a87b55966aa2bcc16ec0348d874dbd14f15`. Overlay W/r33/out first,
r6 map4-old/out then carried L187 then base_ref; no raw L187 objs path.

Every compile used a fresh attempt and precisely:

```sh
bash "$W/fv_slot.sh" R33-2d-<attempt> 300 bash "$W/r33/compile.sh" <target>
# compile.sh:
lake env lean -j1 -M7000 -DElab.async=false -R src -o "out/$1.olean" "src/$1.lean"
```

Long commands were launched with nohup in a separate ssh call and polled.
Focused assembly scripts stopped on predecessor failure; passing predecessors
were not repeated to discover the next local error. No full replay was started
until both NEW tops, their audit and the constant walk were green.

The ONE final focused closure replay compiled all 42 NEW R33 modules reachable
from AspisR33FailureBoundModel, in dependency order, with **42 exits 0**.
It excludes audit/measurement modules and all unchanged OLD/r6 modules.
[replay-order.json](evidence/r33-phase2d/part2/replay-order.json),
[replay-preflight.json](evidence/r33-phase2d/part2/replay-preflight.json), and
[replay-2d.sh](evidence/r33-phase2d/part2/replay-2d.sh) retain the exact order,
validated direct imports, source SHA-256 values and invocations. No generated
certificate or dense arithmetic gate was involved. Preflight checked manifest
order, source identity and existing objects; there were no changed recurrence
lemmas or exceptional generated chunks requiring a separate certificate preflight.
The final consumers were precisely the two NEW model top theorems.

All 75 resolved direct input sources/objects exist. All 62 source texts with
local counterparts match the actual host source hashes. Every resolved object,
including **all replay objects and both top objects**, is byte-identical before
and after the replay. Thus the single audit applies to the final coherent overlay;
it was not rerun. Unchanged transitive r6/carried/base_ref evidence is reused,
not reported as a new full library or release-artifact rebuild.

Full receipts (argv, stdout, stderr, timing, exit, scope wall, admission, limits,
peak and memory events), source/object hashes, scripts and classification are in
[part2/host-evidence.json](evidence/r33-phase2d/part2/host-evidence.json).
[part2/receipt-summary.json](evidence/r33-phase2d/part2/receipt-summary.json)
includes the exact target **and full source SHA-256 for every attempt**, including
failures. Source revision is the continuation base plus that per-attempt hash;
the enclosing commit pins the final source texts. The pre-audit/replay snapshot
is separately retained as preflight-host-evidence.json.

Every scope used MemoryHigh=6442450944, MemoryMax=8589934592,
MemorySwapMax=0; all swaps and every low/high/max/oom/oom_kill/oom_group_kill
counter were zero. Admission logs preserve simultaneous reservations and available
memory. Maximum recorded RSS over all attempts was 7,020,560 kB (failed
cleanfacts-3); maximum scope peak was 3,459,579,904 bytes (failed cleantag-1).
No memory kill, external timeout, cap/heartbeat increase, foreign-PID process
control, deletion, dependency-tree copy, Rust/SBF/Aeneas job or key operation
occurred. Task host writes stayed under W/r33, apart from fv_slot's mandated
standard W/receipts output. The Mac was used only for editing/inspection.

Failed attempts remain elaboration/kernel evidence, not proofs:

- cleanrun-1–6: explicit base evaluation, R1 extractor/protocol projections,
  all-row adapter abstraction, removal of invalid irreducibility on an abbrev,
  correct goal ordering, and explicit message/challenge conversion. Deterministic
  elaborator timeouts were resolved by the symbolic effective-view adapter.
- cleanfacts-1–3 and cleantag-1: explicit projected/recorded view and acceptance
  equalities, frame projection corrections, and kernel reduction of the concrete
  40-row tag projection. At the ten-minute no-new-target review point, dependent
  work was held, the facts were split into small files, and the tag was moved to
  the generic erased-transcript/verifier-tag theorem before instantiating P.
  No limit was raised. The final tag/verifier/facts replay targets take seconds.
  Temporary #eval diagnostics in cleanfacts-3 also broke doc-comment adjacency;
  those commands are absent from the final sources.
- cleanwords-1/2: explicit unfolding of the local original view and final
  reflexivity after the frame rewrite; no semantic or statement change.
- cleantag-verifier-1: local opacity required explicit symbolic transcript
  rewriting rather than rfl. cleanjoin-1: removed invalid opacity on prefixHit's
  abbrev and restored the exp alias conversion. No premise was added.

No failed variant is used as theorem evidence; failed stdout's sorryAx is the
failed-declaration placeholder. The final source search found no sorry/axiom,
native_decide/implemented_by, or raised heartbeat/recursion/exponentiation option.
The successful audit and final replay objects contain the established chain.

Each row below has swaps=0 and all memory events=0; exact commands and source
hashes are in the linked receipt summary. RSS is kB; scope peak is bytes.

| Attempt | Target | Exit | Wall | Peak RSS | Scope peak |
|---|---|---:|---|---:|---:|
| R33-2d-acceptance-link-1 | AspisR33AcceptanceLinkR40 | 0 | 0:03.55 | 4184272 | 452239360 |
| R33-2d-audit-part2-1 | AspisR33Phase2DAudit | 0 | 0:03.49 | 4175984 | 432541696 |
| R33-2d-cleanfacts-1 | AspisR33CleanFacts | 1 | 4:53.19 | 7018108 | 3361546240 |
| R33-2d-cleanfacts-2 | AspisR33CleanFacts | 1 | 4:01.90 | 7019312 | 3361386496 |
| R33-2d-cleanfacts-3 | AspisR33CleanFacts | 1 | 3:57.38 | 7020560 | 3361337344 |
| R33-2d-cleanfacts-assembled-1 | AspisR33CleanFacts | 0 | 0:02.58 | 4165996 | 419110912 |
| R33-2d-cleanfacts-core-1 | AspisR33CleanFactsCore | 0 | 0:03.70 | 4188820 | 422895616 |
| R33-2d-cleanjoin-1 | AspisR33CleanJoin | 1 | 0:03.43 | 4167084 | 412577792 |
| R33-2d-cleanjoin-2 | AspisR33CleanJoin | 0 | 0:02.24 | 4204472 | 449069056 |
| R33-2d-cleanrun-1 | AspisR33CleanRun | 1 | 0:48.35 | 4185216 | 445251584 |
| R33-2d-cleanrun-2 | AspisR33CleanRun | 1 | 0:22.66 | 4189728 | 453500928 |
| R33-2d-cleanrun-3 | AspisR33CleanRun | 1 | 0:31.78 | 4234220 | 496996352 |
| R33-2d-cleanrun-4 | AspisR33CleanRun | 1 | 0:04.83 | 4188688 | 450793472 |
| R33-2d-cleanrun-5 | AspisR33CleanRun | 1 | 0:03.70 | 4187916 | 448421888 |
| R33-2d-cleanrun-6 | AspisR33CleanRun | 1 | 0:03.27 | 4189688 | 451739648 |
| R33-2d-cleanrun-7 | AspisR33CleanRun | 0 | 0:03.03 | 4209796 | 461041664 |
| R33-2d-cleantag-1 | AspisR33CleanTag | 1 | 4:01.13 | 6994636 | 3459579904 |
| R33-2d-cleantag-2 | AspisR33CleanTag | 0 | 0:02.77 | 4183604 | 421240832 |
| R33-2d-cleantag-verifier-1 | AspisR33CleanTagVerifier | 1 | 0:03.03 | 4164992 | 413425664 |
| R33-2d-cleantag-verifier-2 | AspisR33CleanTagVerifier | 0 | 0:02.09 | 4201176 | 447266816 |
| R33-2d-cleanwords-1 | AspisR33CleanWords | 1 | 0:03.49 | 4168932 | 413417472 |
| R33-2d-cleanwords-2 | AspisR33CleanWords | 1 | 0:02.21 | 4185944 | 438353920 |
| R33-2d-cleanwords-3 | AspisR33CleanWords | 0 | 0:03.14 | 4187832 | 423481344 |
| R33-2d-constant-walk-1 | AspisR33ConstantWalk | 0 | 0:15.04 | 4259564 | 490315776 |
| R33-2d-failure-1 | AspisR33FailureBound | 0 | 0:02.95 | 4187808 | 423526400 |
| R33-2d-joined-1 | AspisR33FailureBoundJoined | 0 | 0:02.08 | 4199808 | 444194816 |
| R33-2d-model-1 | AspisR33FailureBoundModel | 0 | 0:02.08 | 4198368 | 445177856 |
| R33-2d-numeric-1 | AspisR33NumericBound | 0 | 0:02.11 | 4200732 | 447770624 |
| R33-2d-replay-AspisR33AcceptanceLinkR40 | AspisR33AcceptanceLinkR40 | 0 | 0:02.23 | 4190640 | 448454656 |
| R33-2d-replay-AspisR33ChargeHitMass | AspisR33ChargeHitMass | 0 | 0:02.74 | 4192292 | 437977088 |
| R33-2d-replay-AspisR33ChargePrefix | AspisR33ChargePrefix | 0 | 0:03.17 | 4189412 | 437493760 |
| R33-2d-replay-AspisR33ChargedFinalDecoding | AspisR33ChargedFinalDecoding | 0 | 0:02.39 | 4203784 | 446455808 |
| R33-2d-replay-AspisR33ChargedHitMass40 | AspisR33ChargedHitMass40 | 0 | 0:02.33 | 4194336 | 446152704 |
| R33-2d-replay-AspisR33ChargedWeight40 | AspisR33ChargedWeight40 | 0 | 0:03.18 | 4187268 | 440537088 |
| R33-2d-replay-AspisR33CheckedAcceptance | AspisR33CheckedAcceptance | 0 | 0:03.59 | 4194872 | 444661760 |
| R33-2d-replay-AspisR33Checks | AspisR33Checks | 0 | 0:15.36 | 4222768 | 472395776 |
| R33-2d-replay-AspisR33Claims | AspisR33Claims | 0 | 0:03.19 | 4179760 | 435515392 |
| R33-2d-replay-AspisR33CleanFacts | AspisR33CleanFacts | 0 | 0:04.72 | 4170452 | 419160064 |
| R33-2d-replay-AspisR33CleanFactsCore | AspisR33CleanFactsCore | 0 | 0:03.05 | 4198436 | 434573312 |
| R33-2d-replay-AspisR33CleanJoin | AspisR33CleanJoin | 0 | 0:06.59 | 4191984 | 422711296 |
| R33-2d-replay-AspisR33CleanRun | AspisR33CleanRun | 0 | 0:03.98 | 4210676 | 453603328 |
| R33-2d-replay-AspisR33CleanTag | AspisR33CleanTag | 0 | 0:04.70 | 4189416 | 420876288 |
| R33-2d-replay-AspisR33CleanTagVerifier | AspisR33CleanTagVerifier | 0 | 0:03.53 | 4189336 | 421957632 |
| R33-2d-replay-AspisR33CleanWords | AspisR33CleanWords | 0 | 0:04.03 | 4194404 | 423768064 |
| R33-2d-replay-AspisR33Decision | AspisR33Decision | 0 | 0:04.70 | 4199712 | 447246336 |
| R33-2d-replay-AspisR33Effective | AspisR33Effective | 0 | 0:02.94 | 4184664 | 436285440 |
| R33-2d-replay-AspisR33Execution | AspisR33Execution | 0 | 0:02.94 | 4191000 | 440512512 |
| R33-2d-replay-AspisR33Experiment | AspisR33Experiment | 0 | 0:04.19 | 4189952 | 440709120 |
| R33-2d-replay-AspisR33FailureBound | AspisR33FailureBound | 0 | 0:05.07 | 4193280 | 423428096 |
| R33-2d-replay-AspisR33FailureBoundJoined | AspisR33FailureBoundJoined | 0 | 0:05.44 | 4189892 | 420696064 |
| R33-2d-replay-AspisR33FailureBoundModel | AspisR33FailureBoundModel | 0 | 0:05.43 | 4189036 | 421175296 |
| R33-2d-replay-AspisR33FinalAddr | AspisR33FinalAddr | 0 | 0:02.47 | 4195724 | 445304832 |
| R33-2d-replay-AspisR33FinalBefore | AspisR33FinalBefore | 0 | 0:02.44 | 4193148 | 443248640 |
| R33-2d-replay-AspisR33FinalBridge | AspisR33FinalBridge | 0 | 0:02.29 | 4200220 | 449282048 |
| R33-2d-replay-AspisR33FinalBridgeStatement | AspisR33FinalBridgeStatement | 0 | 0:02.67 | 4173732 | 434454528 |
| R33-2d-replay-AspisR33FinalDecoding | AspisR33FinalDecoding | 0 | 0:03.06 | 4203520 | 444850176 |
| R33-2d-replay-AspisR33FinalLegacy | AspisR33FinalLegacy | 0 | 0:02.76 | 4185768 | 438071296 |
| R33-2d-replay-AspisR33FinalLiteral | AspisR33FinalLiteral | 0 | 0:02.74 | 4186556 | 435585024 |
| R33-2d-replay-AspisR33FinalRun | AspisR33FinalRun | 0 | 0:04.45 | 4186476 | 438910976 |
| R33-2d-replay-AspisR33FinalShape | AspisR33FinalShape | 0 | 0:02.83 | 4189536 | 436236288 |
| R33-2d-replay-AspisR33FinalWords | AspisR33FinalWords | 0 | 0:02.97 | 4220240 | 459116544 |
| R33-2d-replay-AspisR33FirstReadPrefix | AspisR33FirstReadPrefix | 0 | 0:02.24 | 4196076 | 445628416 |
| R33-2d-replay-AspisR33IgnoredSlot | AspisR33IgnoredSlot | 0 | 0:03.48 | 4197516 | 450830336 |
| R33-2d-replay-AspisR33NumericBound | AspisR33NumericBound | 0 | 0:03.98 | 4190472 | 420552704 |
| R33-2d-replay-AspisR33Protocol | AspisR33Protocol | 0 | 0:03.41 | 4196072 | 445546496 |
| R33-2d-replay-AspisR33Reader | AspisR33Reader | 0 | 0:05.24 | 4190716 | 444305408 |
| R33-2d-replay-AspisR33RowStarts40 | AspisR33RowStarts40 | 0 | 0:02.85 | 4185344 | 437211136 |
| R33-2d-replay-AspisR33Run | AspisR33Run | 0 | 0:03.72 | 4207124 | 452407296 |
| R33-2d-replay-AspisR33WordRun | AspisR33WordRun | 0 | 0:03.47 | 4208136 | 454266880 |
| R33-2d-replay-AspisR33WordStability | AspisR33WordStability | 0 | 0:03.20 | 4206236 | 449400832 |

### Continuation handoff

Established: NEW early-row decoding, all-row first-hit adapter, accepted checks,
extractor word alignment, clean accepted-event/no-third-route join, both NEW top
model theorems with the unchanged written hypotheses and RHSs, their complete
OLD/NEW printed statements, one standard-axioms audit, an independent zero-class-iii
constant walk, and one passing 42-module coherent NEW top-closure replay.
Full statements, source references, failed attempts and receipts are linked above.
The ignored-slot and row-35 counterexample boundaries remain in force.

Reused: the accepted 2a/2b/2c/2d prefix, OLD R1 first-33 decoding and generic
first-hit/follow/append/word-recovery/acceptance algebra, unchanged density and
weighted union-bound mathematics, and AspisNumeric's arithmetic. New evidence is
the causal event joins, NEW top declarations, exact statement/axiom/constant
outputs, matching final hashes and this focused replay. No new query, decoder,
stored-proof, freshness, or hidden correctness premise was introduced.

Remaining: lead review of this completed model closure; Rust/source-to-model
refinement (including rejected-suffix and shared-oracle/event/extractor transport),
deployed artifact connection and campaign accounting remain out of scope and
unproved. Neither a per-experiment model bound nor this coherent overlay replay
establishes the release security contract for the Rust artifacts or an unlimited
campaign. Next: review these model theorems and evidence, then carry the accepted
NEW model endpoint into the separate refinement plan. No push or merge.

Model record, nothing about the Rust proved.

Status: target not yet established.

## Lead review of phase 2d part 2: row-33 model correction closed at model level (zk-11, 15 November 2026)

Accepted (750043e45e9). Checked independently:
- **Statements.** The printed elaborated statements (evidence/r33-phase2d/part2/top-statements.txt) of `AspisR33.FailureBoundModel.failure_bound40P_model` and `failure_le_per_query_model` are identical to the OLD `AspisFailureBoundModel` ones once `AspisFailureBound.exp` is replaced by `AspisR33.exp`; the only other difference is one blank line between sections. The hypotheses are only `hq`, plus `hQ : Q ≤ 2^150` for the per-query form. The right-hand sides are unchanged: kappa(Q+1111) + (Q·capMax + verifierCharge40) + 2^-126 + 2^-454, and (Q+1)/2^100. The intermediate `FinalDecoding40` is discharged in-file by `ChargedFinalDecoding.final_decodes`.
- **Experiment.** `AspisR33.exp` is the causal experiment reviewed in 2b. The verifier derives the row-33 message from the stored proof and its first 33 transcript entries, and the prover's slot 33 is dead input.
- **Host receipts.**
  - R33-2d-audit-part2-1 exits 0, and both top theorems depend on [propext, Classical.choice, Quot.sound].
  - R33-2d-constant-walk-1 exits 0 and reaches 0 class-iii (two-transaction) modules (model_bound: 1035 project modules and 12278 project constants; model_per_query: 1039 and 12412).
  - The NEW top-closure replay ran 42 modules, all exit 0, with peaks around 4.2 GB.
- **Holes.** No sorry, axiom, raised limit or fact-carrying structure appears in any AspisR33 module.

What this closes: the readiness row "Model: the row-33 message is derived by the verifier". In the corrected model the reduction from a Rust attacker makes no extra queries (c = 0), and the bound at Q = 0 is the old model figure (0.150672·2^-100, by gateA.py's terms), not 1.085·2^-100.

What it does not close:
- Rust-to-model refinement, including the row-33 byte layout `claims_bytes` against `encodeWide`, the absorb/squeeze/advance order, and the transport of rejected executions;
- the connection to the pinned artifacts;
- campaign accounting;
- the release contract.
The OLD theorems stay under their old names as history. Model-level result only.

Status: target not yet established.
