# Aspis privacy: claims and gaps (draft skeleton, 24 November 2026; revised 25 November)

Status: **target not yet established.** This file fixes what the privacy artefact (version A) will claim, on what assumptions, and what is open. It is a skeleton: every entry cites a theorem by name, file and commit; nothing here is a claim beyond those theorems. Branches are local unless marked pushed. All statements describe client source 881b95545d0 (65-byte Merkle node input); the re-key to the source of record c88da9f6fbd (66-byte node, owner item 29) is owed and listed under gaps.

## 1. The claim (version A)

For the written model of the one-transaction prover call (`honestCallGuarded21`), in the random-oracle model, an observer who sees the call's output (publication plus the replay log it can recompute) and makes Q1 hash queries before and Q2 after publication distinguishes the real output from a witness-independent, publicly samplable baseline with advantage at most

    [ Q1/2^186 + (Q2 + 1,256)/2^159 + 2^-108 + 2^-200 + 8·epsChk ]  +  56/2^190

for the wallet's real key law. The bracket is the bound under the law conditioned on the eight nonce coordinates being pairwise distinct (the event `NonceDistinct65`); the additive 56/2^190 is the probability that they are not (`nonceNondistinct_charge67`, `decondition_advantage67`). epsChk is the probability that a valid spend fails one of the prover's own arithmetic self-checks (kept as an explicit term; not claimed zero in version A). Constants: `privacy_numbers55`, `total_numeric46`, `key_dominates55`, `wallet_numeric_charged67`.

**This bound is still conditional.** The compiled statement (`privacy_native_wallet69_charged_conditional`, part 4 branch) carries the premise `HitInterface68`: three constructions for the real call (cover, stability, equal simulator output at two good same-case endpoints). Cover is proved (`cover_distinct69`); stability and output equality for the publishing case are open (gap 3).

Superseded: the 24 November form `(Q1 + Q2 + 1,256)/2^158 + 2^-108 + 8·epsChk + 2^-200 (before the 1/δ distinct-keys factor)`. The change is in the proof and its reporting (the conditioning is now charged additively and explicitly), not in the protocol.

## 2. Assumptions the final statement carries (by design)

| Assumption | Kind | Where stated |
|---|---|---|
| Hash functions are a random oracle (lazy table) | model | PrivacyGame5; Coll30 = choose(28,427,056, 2)/256^32 |
| KeysProduct55: the wallet's eight keys are independent of the witness and of each other; each unpublished key has min-entropy h ≥ 190 bits | wallet key generation (source reading of the wallet at 881b95545d0) | AspisPrivacyCertificate55*, 51 |
| IssuedRecordIsEmitted g variant: the model's public record is the record the code issues | issuing side; linking lane constructs an inhabitant | lean/IssuedRecordIsEmitted.lean, codex/pv-record-contracts-20261124 (landing lead) |
| CompileReturn32: the private data is the successful compile of this payment and a witness (definition of an honest spend) | input validity | CompilerRowBindEntry32b.lean |
| Public input check (length divisible by 4, first byte 0 or 1); statement lengths 1520 / 1524 | input validity | CausalGuard.lean `sourcePublicCheck` |
| Adopted standard-library rows | owner decisions: 16 Nov batch (client-new-rows), items 11, 14+23, 15, 16, 30 | explicit hypotheses, never axioms |
| Allocation failure outside the model | named exclusion | LateAllocationFailureOutsideModel32 |
| PlatformWord64 | platform | I1 |
| Emitted external `core.num.U32.reverse_bits` (opaque constant in the axiom lists of three record-linking headlines) | standard-library row StdU32ReverseBits, an explicit hypothesis | codex/pv-record-contracts-20261124 (landing lead) |

## 3. Headline theorems (what is machine-checked today)

Environment: Lean 4.36.0-rc2, Mathlib 9d581dff, build host, capped scopes. Axioms of every item: propext, Classical.choice, Quot.sound (plus emitted externals as opaque constants in the code-attached items).

| # | Theorem | File | Branch @ commit | Says | Open hypotheses | Model / code |
|---|---|---|---|---|---|---|
| 1 | `compose_finalX` (lean/ComposeReplayXvr.lean; `compose_finalX_gen` in ComposeReplayXvm.lean); successor `compose_finalW` @ 50d1e8150a2 (validity premise weakened to validCov) | lean/ComposeReplayXvr.lean | codex/pv-compose-20261118 @ 0c2e87b0843 | real call output (publication + replay log) is within 8·(4096·fibre45/2^256 + epsChk) of the public call law, off the collision event, for any observation predicate | terminalShape, hfacts + hcode, w26, geometry, chart (record facts, linking lane); hpre, degree, validClear, hChk (prover correctness); guard | model |
| 2 | `privacy_final58`, `privacy_final58_distinct` | lean/AspisPrivacyCertificate58e.lean | codex/pv-instance-20261119 @ 471e1fc9053 | the bound of section 1 on the game's own space and events | lane (B1 for the decoder), hitBound, approxUp / approxLo (from item 1), key premises | model |
| 3 | `total_numeric46`, `stop_bound45` / StopBoundExec46 | lean/ComposeStop45.lean, ComposeStop46.lean | pv-compose @ 0c2e87b0843 | pole stop mass ≤ 4096·fibre45/2^256 per attempt (≈ 2^-112), witness-independent | L3 (epsChk) | model |
| 4 | `preany_reads51`, `fresh_hit_bound_w55`, `hit_bound_guarded55_obs51` | lean/AspisPrivacyCertificate51.lean, 55b | pv-instance @ 471e1fc9053 | PreAny and Hit bounds with non-uniform key coordinates | cover and transport for the real call (Hit) | model |
| 5 | `class_count21`, `different_kinds35`, `unintended_hit_implies_collision36s` | lean/ComposeInterface21.lean, ComposeWidths35.lean, ComposeSeparation36.lean | pv-compose @ 0c2e87b0843 | the prover model's exits (9 refusals, 20 terminals, 1 publish); 30 address kinds pairwise separated at actual widths; an unintended equal address forces an answer collision | publicWidth P % 4 = 0 | model |
| 6 | `replayLogX_member`, publish50 / `publish50_eq` | lean/ComposeReplayX*.lean, ComposeReadback50*.lean | pv-compose @ 0c2e87b0843 | publication and all 1,437 replay entries are explicit functions of the published attempt's own coordinates and are reads it made | none added | model |
| 7 | `composeFinalV_degree42` (via `terminal_match42`, ModelOracleMatch42) | evidence/pv-i3-20261118/lean/ComposeDegree42.lean | codex/pv-cref-poseidon-20261121 @ 28dc9bea91d | the degree premise of item 1 for the model terminal defined from the emitted terminal | OraclePublicRecord42 (three record contracts; to become IssuedRecordIsEmitted) | code-attached |
| 8 | `entry_sumcheck_corollary38`, `checks_never_fire38`, `bind_entry32`, `hpre_join39` | evidence/pv-i3-20261118/lean/Reach38k.lean, Never38m.lean, CompilerRowBindEntry32b.lean, ModelJoin39a.lean | pv-cref-poseidon @ 28dc9bea91d | from the client entry's Ok on a compiled payment: build equations, terminal cube sum zero, sumcheck Ok; no checked site fires (check-site form); witness lanes typed | per-execution antecedents; Embedding39 | code-attached |
| 9 | `top_code_pivot`, `searchColumns_rank_eq`, chart lemmas (`chart_rank`, `subblock_surjective`), `early_guard_of_full_guard` | lean/PivotInstanceTop.lean, SearchRankIsLinearRank.lean, GuardChart*.lean, EarlyTraceGuard.lean | codex/pv-ptheory-20261118 @ 8cd9abe1f89 (pushed) | specification completeness, boundary validity and field privacy at a pivot parameter; guard conditions as linear-rank statements | DomainInactiveFacts (discharged by the linking lane's DomainPivotAttach) | specification |
| 10 | FieldInstance54*, `instV` | lean/FieldInstance54*.lean, FieldInstanceV.lean | pv-compose @ 0c2e87b0843 | the real fields (M31, CM31, QM31, wide E) checked against field.rs; item 1's chain instantiated there | instantiation is degenerate (zero terminal, epsChk = 1) | model |

### 3a. Rebuild from committed sources (25 November)

Each environment now compiles from sources committed and pushed on its branch, with a root list, a manifest, a build order and a recipe; closure check reports no missing module.

| Environment | Branch @ commit | Project modules | Failed | Recipe |
|---|---|---|---|---|
| Specification (row 9) | codex/pv-ptheory-20261118 @ 9c0df5bf43e | 35 | 0 | on branch |
| Code-attached (rows 7, 8) | codex/pv-cref-poseidon-20261121 @ 84d7fb237ab | 3,114 | 0 | evidence/repro-20261124/code/ |
| Composition (rows 1, 3, 5, 6, 10) | codex/pv-compose-20261118 @ 47a33a7680e | 1,985 | 0 | evidence/repro-20261124/compose/ |
| Certificate (rows 2, 4) | codex/pv-instance-pack-20261124 @ 931f76314fe | 2,240 | 0 | evidence/repro-20261124/instance/ |

Source changes made to get there, all recorded: about 45 proof-only repairs, one library-name migration, one instance body rewrite, explicit imports, removal of unused imports, and one backported library definition in a compatibility file. No statement, premise or axiom changed.

Not yet done: (i) one environment on a single source per module (the shared modules of the soundness lane, patched Aeneas library): first walk 1,084 of 3,286 modules compiled, the eight specification headlines re-measured with statements and axiom lists unchanged, the other thirteen not yet measured; (ii) a literal fresh clone built on a clean machine.

### 3b. Part 4 interface of record (25 November)

`HitInterface68` := `stable_added : StableGood65`, `cover_added : SelectedCoverGood65`, `output_added : CellOutputGood68`. It is the weakest interface the after-publication transport consumes: from the third construction only equality of the simulator's OUTPUT at two good same-case endpoints of one extension cell. "Good" means no charged collision and distinct nonce coordinates. Compiled from it: `hitBoundDistinct69`, `privacy_native_final69_distinct_conditional`, `privacy_native_wallet69_charged_conditional`. Supporting census: on the good set a hidden read answered from memory is a same-attempt reread or the shared statement (`distinct_cached_kind68`).

Refuted routes, retained: `consumedInventory_counterexample64` (the first inventory form), `common_inventory_impossible66` (the read-by-read comparison interface is unsatisfiable even with distinct keys; its contradiction uses an answer clause the transport never consumes), `allHiddenFreshDistinct_false67` (not every hidden read is fresh: the model rereads the attempt-binding address within one attempt).

## 4. Gaps (in order of weight)

0. **Reproducibility.** Closed per environment (section 3a). Open: the single unified environment and the fresh-clone test. Until the unified build finishes, the four environments carry their own copies of 140 shared modules that differ in bytes from the soundness lane's.

1. **Model attempt = code attempt.** No machine-checked refinement from the extracted prover to `honestCallGuarded21` (ModelEmissionAttempt39 is stated, not proved). Consequence: epsChk stays a symbol; the code-attached results (items 7, 8) support, but do not discharge, the model premises hChk and validClear.
2. **Validity on covered challenges.** Item 1's successor `compose_finalW` needs only validCov, and validCov, hpre and the degree premise are proved from the emitted code (roots ValidJoin49ay, ModelJoin39a, ComposeDegree42). What remains of prover correctness is hChk, which is gap 1.
3. **The Hit bound for the real call.** The decoder condition and the approximation premises have compiled forms on the pivot files (`b1_finite62`, `extended_approxW62`, `wholeCallCover62`); their own premises are listed in the certificate rebuild report. Open: two of the three constructions of `HitInterface68` (stability; output equality in the publishing case) for one common selection of hidden values on the good set. Until they close, the bound of section 1 is conditional.
4. **Not assembled, old pin.** Items 1, 2, 7, 8, 9 live on four branches in three environments; no single theorem and no coherent replay yet. Everything describes the 65-byte node of 881b95545d0; the re-key to c88da9f6fbd touches the model's node frame and about 160 dependents and is planned once, at the final replay.
5. **Non-vacuity.** The only joint instantiation is degenerate; a real-record satisfier depends on IssuedRecordIsEmitted's inhabitant and on gap 1.

Out of scope of the proved claim (measured side channels): timing, local stderr, the nonce folder; multi-instruction and other transactions; the wallet's unextracted steps (spend.rs calling the binding function; transfer()/withdrawal() compiling from the payload).

## 5. Corrections made on the way (kept on record)

Reporting correction, 25 November: earlier statements of the bound omitted the additive 56/2^190 for the wallet's real key law (section 1). Three part 4 interface routes were refuted and are retained (section 3b).

Five modelling errors were found and repaired between 23 and 24 November: fixed dependent row (now a pivot parameter, per family); secret nonce (now public for the published attempt; key term 2^-190); unlinked prover inputs (owner item 26 client function); abstract field only (real fields built); validity false at poles (restricted to clear challenges). Design gap repaired: the replay log is part of the call output.
