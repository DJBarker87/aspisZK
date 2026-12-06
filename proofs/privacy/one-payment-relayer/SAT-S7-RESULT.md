any-store real-payment headline proved

## bz-store — arbitrary wallet state (2 December)

The exported fee-37 payment at pair index 9 satisfies all twenty published headline premises at **every** `history : AspisRR.History` and `store : PVSim.Prelude.Store`, with no history-validity, nonce-freshness or empty-store assumption. `SatStoreInhabited.privacy_one_spend_any_store_inhabited` states and proves the full conjunction. `SatStoreHeadline.real_payment_privacy_any_store` applies the literal published `privacy_one_spend_final_eps` at those parameters, for any finite publication type, publisher, two-phase observer and nonnegative `epsPole`. The resulting bound is unchanged:

```
Q1/2^186 + (Q2+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole + 56/2^190.
```

There is no store-independence obstruction at this pin. Exactly **degree** and **valid** mention the store in the published hypothesis list: their observer-domain types, issued records, covered prefixes, pole predicate and witness map use that store. They are discharged by the stronger call/store-generic `SatPaymentDegree.issued_degree` and `SatCloseTargets.valid_general`, respectively. **instance_added** mentions history; `atWalletState` rebuilds the call as `I52` at that history, so this binding is `rfl`.

The other seventeen hypotheses are store/history-free: `terminalShape`, `hfacts`, `hcode`, `guard`, `w26`, `hpre`, `geometry`, `chart`, `nodes_distinct_added`, `helper_balance_added`, `material_degree_added`, `material_cube_clear_added`, `padding_support_added`, `padding_total_added`, `weights_total`, `evaluation_total`, `walletKeys_added`. [HYPOTHESES.tsv](../bz-store-20261202/HYPOTHESES.tsv) records each of the twenty full published binders, full concrete statement, individual proof, real-payment basis/limits and state dependence. No premise bundle is left as an assumption of the concrete headline.

The payment's witness, index, variant, fee, public bytes, attempt data and protocol callbacks are retained. The independently supplied state consists of the model's nonce ledger and oracle history, matching the many-payment adapter's binding. In particular the original `AttemptData.store` field remains as exported; this is not a different witness export. The conclusion is the published privacy comparison, not a claim that an already-used ledger accepts or settles this payment again.

The three explicit contracts remain exactly I1.PlatformWord64, I2.StdRangeInclusiveContains and I3.StdU16TrailingZerosAdopted16Nov, expanded in the historical SAT section below. The wallet key premise is discharged by the same uniform independent model law, including all eight nonce coordinates; no OS entropy claim is added. Allocation premises remain the model's always-true functions. The checked exported bank is the same auxiliary carrier; it is not asserted to be the native compiler's returned Compilation.

### Sources and receipts

All new Lean source bytes are in source snapshot **7557d625f98** and remain unchanged. Only the three targets in `evidence/bz-store-20261202/MANIFEST.tsv` were compiled, once each. All exited 0 on their first attempt; no old target was replayed.

| Target | Wall seconds | Peak RSS KiB | Swap |
|---|---:|---:|---:|
| AspisStoreUniform | 2.54 | 4586852 | 0 |
| SatStoreInhabited | 3.00 | 4906196 | 0 |
| SatStoreHeadline | 2.69 | 4901216 | 0 |

`LEDGER.tsv` includes target, exit status, source revision and SHA256. `AXIOMS.tsv` records all seven axiom audits; `HEADLINE-AUDIT.tsv` retains the printed arbitrary-state conclusion. The generic adapter and two ported lemmas use only propext, Classical.choice, Quot.sound. The concrete results additionally reach exactly the thirteen translated-library constants listed below in the prior SAT audit; their sets match the existing fresh-payment result. No new axiom, sorry or native_decide was introduced. The inferred proposition uses the existing satisfier's `def` convention; Lean's only warning advises spelling it as `theorem`.

`AspisStoreUniform.original_any_store` and `statement_any_store` are the requested port from archive/wip/privacy/pv-ms-embed at 43546c5b8b73472db28e59abb53a6926c9f20241, evidence/ms-embed-20261130/lean/AspisStoreUniform.lean, SHA256 84482596031adaff75cb4a8ce699b9cd4b6ec95458f33a04c1cf11705cc0ee25. Their native AspisData formulation removes the unrelated candidate adapter and generalizes to independent store/history parameters. `SatStoreInhabited.original_any_wallet` instantiates the transport; `statement_any_wallet` also supplies the derived StatementHypotheses at zero charge.

New headline files: `evidence/bz-store-20261202/lean/AspisStoreUniform.lean`, `SatStoreInhabited.lean`, `SatStoreHeadline.lean`. Source milestone 7557d625f98; transport receipt milestone 3414fb8d0dc; concrete twenty-premise receipt milestone 439b4622baf. The headline receipt milestone is 7e00802eb11. Each named headline file was compiled from 7557d625f98; all remain byte-identical at these receipt commits.

### Rebuild path and closure

Host lane: `project-offloads/codex-pv-bz-store-20261202`; frozen new sources: `tree-7557d625f98/evidence/bz-store-20261202/lean`. `tools/run.py` checks the selected source hash, refuses any repeated source/target receipt, and invokes each target through `~/streamb-slots/turn.sh` alone, then a scope with MemoryHigh=5G / MemoryMax=6G / MemorySwapMax=0. Disk was above the 64 GiB floor. No second admission check or temperature wait was used.

The exact invocation pattern is:

```
python3 tree-7557d625f98/evidence/bz-store-20261202/tools/run.py LABEL 7557d625f98 tree-7557d625f98 MODULE
systemd-run --user --scope --expand-environment=no -p MemoryHigh=5G -p MemoryMax=6G -p MemorySwapMax=0 /usr/bin/time -f '%e\t%M\t%W' -o RECEIPT.time timeout -k 5s 600s lake env env LEAN_PATH=ROOTS lean --root=SRC -j1 -M5500 -DElab.async=false -o OBJECT SOURCE
```

Labels/modules in order: uniform-a1/AspisStoreUniform, inhabited-a1/SatStoreInhabited, headline-a1/SatStoreHeadline. Compiler cwd is the pinned Aeneas Lean library. `SRC`, `OBJECT`, `SOURCE` and receipt paths are under the new lane. `ROOTS` order, with each existing project object root consumed by reference:

1. New lane `objects`.
2. `project-offloads/codex-pv-sat-v2-20261201/clean-sat-c1/objects` (the existing 91 passing targets).
3. `project-offloads/codex-pv-v1s7-20261201/clean-c1/objects`.
4. `project-offloads/codex-pv-v2carry-20261127/clean-s5-c2/objects`.
5. `project-offloads/rootswitch/objects-emission`, then `objects`.
6. `project-offloads/codex-pv-unify-20261125/objects`, then `codex-pv-unify-cert-20261125/objects`.
7. Pinned Aeneas library `.lake/packages/{Cli,batteries,Qq,aesop,proofwidgets,importGraph,LeanSearchClient,plausible,mathlib}/.lake/build/lib/lean`, in that order.
8. `project-offloads/future-version-20261111/x20/aeneas-objs`.

Toolchain leanprover/lean4:v4.36.0-rc2, Mathlib 9d581dfff2e4. `CLOSURE.tsv` selects the exact source mapping for 4571 modules, all present in this branch with checked hashes; MISSING 0, ambiguous selected sources 0. The existing source corpus is reused; no duplicate source is added to the active path. The mandatory global closure-check.py invocation on the three new roots at 439b4622baf printed:

```
commit 439b4622baf: roots 3, closure modules found 4507
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 690
```

Exit status 3 reflects historical basename duplicates across the repository, as in the prior SAT pass. These are excluded by the active selected mapping. This is not a claim that the global ambiguity check passed. The selected-closure validator (`python3 evidence/bz-store-20261202/tools/manifest.py --check`) reports closure modules 4571, MISSING 0, ambiguous selected sources 0, new targets 3. All imported project sources are present in the receipt commits, exactly once on the selected path; toolchain, Mathlib and Aeneas remain external. No source changed after the checked snapshot, so this is also the source closure of the final report commit.

### Successor / completed proof state

All requested proofs and their axiom audits are compiled. Do not recompile any of these unchanged modules or replay the 91-target suite. The global closure summary is recorded above; no unfinished deliverable remains. No failed compile, residual goal or lead ruling occurred. Reports have been mirrored to the lead's SAT-S7-RESULT.md after each compiled milestone and at completion. Push only archive refs/heads/wip/privacy/pv-sat-v2. Keys and funded authorities remain retained; no secret file changed. Historical SAT record follows unchanged.

---

FINDING / STATUS (2 December): the fixture-only all-empty selector lemma is false at pair index 9 (compiled counterexample retained). All 91 added targets now have passing focused host receipts, including the published privacy headline, its real-payment inhabitant, both 100-bound forms and the sixteen waiting V1 modules. The one final clean replay completed: 91/91 targets, exit 0, committed snapshot 1830de5d16f; all required deliverables are compiled. Secrets retained; archive-only branch.

## Successor / completed state

No unfinished proof or replay step remains. Do not restart the replay. Source milestone ce8a8c907fd contains every current added Lean source; the frozen final replay snapshot is 1830de5d16f. MANIFEST-ADD-SAT-S7.tsv and PLAN-REPLAY-SAT-S7.tsv select those exact source hashes. There are 4652 source modules in the import closure and 91 added replay targets. Do not recompile a passing unchanged source for development.

COMPLETED: committed replay inputs are frozen under `tree-replay-sat-c1/` in host lane `project-offloads/codex-pv-sat-v2-20261201`; launched once, with snapshot revision 1830de5d16f:

```
nohup bash tree-replay-sat-c1/evidence/satisfier-v2-20261201/tools/launch_clean_s7.sh clean-sat-c1 1830de5d16f tree-replay-sat-c1 > launch-clean-sat-c1.log 2>&1 < /dev/null &
```

Both final DONE markers exist and both EXIT markers are 0. SAT-LEDGER-CLEAN-S7.tsv records all 91 target receipts (exact target, exit, wall, peak RSS, swap, source revision, source SHA256); SAT-CLEAN-STATUS-S7.tsv is 91 compiled / 0 failed / 0 blocked; SAT-CLEAN-AXIOMS-S7.tsv records 509 structured axiom-print results, with no sorryAx. All source hashes match the replay plan and every source revision is 1830de5d16f. Compiler wall sum 596.72 s (excluding admission queues), peak RSS across targets 5067296 KiB, swap 0. The five concrete headline axiom sets exactly match the focused audit. SAT-AUDIT-S7.tsv and SAT-V1-AUDIT-S7.tsv were derived again from the final clean audit outputs, without another compile.

The final run created a new empty object directory and used no own development objects. Each target was admitted through turn.sh alone in a MemoryHigh=5G / MemoryMax=6G / MemorySwapMax=0 scope. No temperature wait, second admission check, cap increase, unchanged failed retry or repeated full replay occurred. This was the explicitly requested missing release replay artifact after the focused receipts. Raw logs, timing files and admission transcripts remain on the host. There is no next compile command: consume the committed manifest and receipts. The source snapshot and final records were pushed only to the private archive branch.

## Published-headline reconciliation

The predecessor's SatEpsFinal was not literally the published statement: it imported OneSpendFinalEpsS5, renamed the result to privacy_one_spend_final_eps_clear and called that imported headline, omitting publish0 in its application. Discarded that restatement. SatEpsFinal is now byte-identical to codex/pv-v2carry-20261127 at 5b1904ad2fa58feed7c038014a016eee0a7b6910, v1-s7/lean/SatEpsFinal.lean. All four SatEps dependencies from v1-s7/closure-src match our active copies byte-for-byte. The published form derives the checked-cut bound at clear materials and applies privacy_native_wallet69_charged directly. Its original name is preserved. OneSpendFinalEpsS5 is not imported anywhere on this selected chain because both files define PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps.

The source statement differs from the original published SAT source only in the carried enumeration numeral 28427056 -> 28423216 (corrected 2 December after the hostile audit: 28427312 was the old value of a different numeral, PreAny, which becomes 28423472 in the V1 block). The published bound remains

```
Q1/2^186 + (Q2+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole + 56/2^190.
```

No premise was replaced by the carried conditional hChk headline. The checked-cut mass zero derivation remains under the published clear-restricted witness conditions.

## Real-payment hypotheses and state

SAT-HEADLINE-HYPOTHESES-S7.tsv lists all twenty full published binders, their concrete model statements, individual proof terms and the real-payment basis/limits. SatCloseFinal.privacy_one_spend_inhabited supplies them; SatClosePlug checks their application to the published headline, and SatBoundReal / SatBoundHundred give real_payment_privacy and real_payment_privacy_100 (epsPole=0). This is not an unexpanded hypothesis-bundle claim.

The supplied witness is the exported 16 x 1024 bank of the settled devnet payment: pair index 9, fee 37, 1596 semantic public bytes. The semantic bridge reserializes the new fee, payout, delivery digest and anchor sequence; the public.bin SHA256 is 38b5e24db8d44584afa12da2c338c431ddf75c7fda77e83f5de1088c2da21159. The auxiliary PaymentBank is a carrier for the checked exported cells and bank predicates; no theorem asserts it is the native compiler's returned Compilation value.

The check is at initialStore = [] and initialHistory = {table := FS.emptyTable, log := [], replies := []}. The recorded run used a fresh in-memory reservation store. Store-independence is not needed for this fresh-state instance. No transport to an arbitrary used durable wallet ledger is claimed. valid_general itself is store-polymorphic, while the assembled concrete headline fixes initialStore. walletMu / walletNu supply the explicitly uniform independent model law (including all eight nonce keys); the single recorded coin realization does not establish an OS entropy law. Allocation-total premises are supplied by the model's always-true allocation functions.

Three explicit platform/library contracts remain, exactly as in the published satisfier:

- I1.PlatformWord64: System.Platform.numBits = 64.
- I2.StdRangeInclusiveContains: for every lo, hi, x : Usize, the emitted fresh inclusive range followed by contains returns ok (decide (lo <= x and x <= hi)). Its contains argument is the emitted default function.
- I3.StdU16TrailingZerosAdopted16Nov: for every m : U16 there is n : U32 with core.num.U16.trailing_zeros m = ok n; m.val=0 implies n.val=16; otherwise n.val<16, bit n.val is true and every lower bit is false.

The model result is conditional on those contracts. No new axiom, sorry or native_decide was introduced.

## Findings and changed statements

SAT-STATEMENT-CHANGES-S7.tsv records 59 signature/data/application changes. It covers index 0 -> 9 (including line-broken occurrences and V1 audit applications); fee conservation at row 1015, 50000 = 49963 + 37; the thirty-bit partial-range block and ColumnsAgreePartial23 attachment; the 1596-byte input and 79+1596 public-record bound; and the restored published enumeration numeral.

Compiled finding: SatDigestSelectors.stale_empty_choice_false refutes the old fixture-only claim digestEmptyChoice ... 0 at the real payment. The headline has no such premise. At pair index 9 only levels 0 and 3 use occupied frontiers, and the trailing-ones carry is 1. Named symbolic selector/carry lemmas replace the old all-empty/carry-zero specialization; the digest certificate checks the corresponding two frontier families and carry-1 cell.

The generic bit lemma was developed over variables in the Mac Mathlib-only project before the host instantiation. Only the host receipts count as evidence. The five Poseidon packets were checked with the generator's new --check mode: all 57 blocks match regeneration, with round assertions. These are fixed-size one-round equations over supplied intermediate states (at most 16 lanes), not unfolded long recurrences. Partial-range and selector arithmetic are small bounded cells. Exceptional shapes use named bridges.

## Audit comparison

SatBoundAudit.lean is the published fully-qualified six-declaration audit with no open command. SAT-AUDIT-S7.tsv contains the derived full printed statements and axiom sets, and SAT-AUDIT-COMPARISON-S7.tsv compares them to 4362e3ea4821:evidence/satisfier-20261127/AUDIT-SAT-66.tsv. Every printed type matches exactly after only the expected pair-index/enumeration substitutions. SatS7Audit.lean adds fully-qualified checks and axiom prints for the V1 payment simulator and store definitions; SAT-V1-AUDIT-S7.tsv records those five headline audits.

The generic published headline and numeric bound use only propext, Classical.choice and Quot.sound. Each concrete inhabitant/bound/simulator also reaches thirteen selected translated-library opaque constants:

```
alloc.collections.TryReserveError
Pair.Insts.CoreCmpPartialEqPair.eq
alloc.vec.Vec.dedup
alloc.vec.Vec.reserve
alloc.vec.Vec.try_reserve_exact
core.num.U16.count_ones
core.num.U16.trailing_zeros
core.num.U32.reverse_bits
core.slice.Slice.sort_unstable
core.ops.range.RangeInclusive.contains
core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
core.option.Option.Insts.CoreOpsTry_traitTry.branch
core.iter.traits.iterator.Iterator.any.default
```

The published SAT concrete audit had eleven. SAT-OPAQUE-PROVENANCE-S7.tsv traces all thirteen concrete-headline opaque constants to their exact selected declarations. The two additions are Pair.Insts.CoreCmpPartialEqPair.eq and core.iter.traits.iterator.Iterator.any.default, reached through the partial-range attachment. SAT-OPAQUE-DELTA-S7.tsv records their exact selected declaration text, hashes and prior-source provenance. They are existing translated-library declarations, not newly authored axioms; their implementation laws are not discharged. No headline audit contains sorryAx.

## V1 modules and source closure

The sixteen waiting modules came from the other branch's v1-s7 sources; SAT-V1-PROVENANCE-S7.tsv records the origin commit/path/hash for all copied prerequisites. Their generic prerequisites reuse the prior clean-c1 receipts by reference. The changed real-payment bindings are V1PinnedPayment.protocol.index / record.index (0 -> 9), AuditSimulator (one index) and AuditRetryHeadline (two indices). AuditRetryHeadline also isolates its validity premise as audit_valid; this changes the proof organization only. V1PinnedPrivacy.real_payment_full_simulated and its real_payment_privacy_100 form passed. It retains the published full-publication/replay observer and public-only simulator interface; relayer-service metadata is outside that interface.

The manifest selects one source per module and is closed under imports: 4652 modules, MISSING 0, ambiguous selected sources 0, 91 added replay targets. All selected source hashes are present in this branch. The final replay compiled only the added targets, using the prior carry and V1 clean receipts for unchanged prerequisites.

The required global closure-check.py invocation at frozen replay snapshot 1830de5d16f (roots SatEpsFinal, SatCloseFinal, SatBoundHundred, V1PinnedPrivacy) printed:

```
commit 1830de5d16f: roots 4, closure modules found 4565
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 692
```

Its exit is 3 because it scans historical copies by basename across the entire repository. Those historical copies are excluded from the selected chain. MANIFEST-ADD-SAT-S7.tsv supplies the unique active source mapping used by the runners; this is not a claim that the global basename scan passed. The carry brief explicitly requests these ports. The snapshot-specific final check is a missing release evidence artifact, not a Lean regression rerun.

Headline source files (all bytes present at ce8a8c907fd): v2lean/SatEpsFinal.lean, v2lean/SatCloseFinal.lean, v2lean/SatBoundReal.lean, lean/SatBoundHundred.lean, v1lean/V1PinnedPayment.lean, v1lean/V1PinnedPrivacy.lean, v2lean/SatS7Audit.lean, under evidence/satisfier-v2-20261201/. Module source mapping is exactly the manifest, not the historical flat source directories.

Development LEAN_PATH order: lane objects; prior V1 clean-c1/objects; prior carry clean-s5-c2/objects; rootswitch objects-emission; rootswitch objects; unify objects; unify-cert objects; pinned package object roots; native Aeneas objects. Final clean order replaced lane objects with clean-sat-c1/objects and uses no development object root. Pinned toolchain leanprover/lean4:v4.36.0-rc2, Mathlib 9d581dfff2e4. Full lane-relative root construction and exact `lake env ... lean` command are in satrun.py and clean_sat_s7.py. Host identifiers appear nowhere in committed records.

## Host results and repairs

SAT-LEDGER-S7.tsv records each focused target's exit, wall, peak RSS, swap, source revision label and source SHA256. The source revision labels ending -plus-* mean the exact hash-identified snapshot subsequently committed in the milestone commits. Raw output and admission/timing transcripts remain on the host. All 91 selected replay-source hashes have exit-0 focused receipts; SAT-PREFLIGHT-S7.tsv also records export/generator/shape checks. No unchanged failure or memory-stopped job was rerun; no limit was raised.

Recent pass totals (wall is sum of compiler jobs, excluding queue):

| Run | Passing / unsuccessful targets | Compiler wall seconds | Peak RSS KiB |
| --- | --- | --- | --- |
| a4r | 12 / 2 | 98.17 (interrupted target timing unavailable) | 4944092 |
| a5 | 2 / 1 | 10.78 | 4875876 |
| a6 | 6 / 0 | 15.80 | 4904352 |
| v1a1 | 2 / 1 | 88.76 | 4916384 |
| v1a2 | 5 / 1 | 54.16 | 4901364 |
| v1a3 | 10 / 0 | 24.77 | 4902276 |

Recorded compiler swap is 0 throughout those completed timings. a4 was an empty launcher invocation due to a missing host order-file path; no Lean target ran in it. a4r passed the fixed SatCloseCore and restored headline, then its SatCloseTargets scope was stopped after two stale line-broken index literals were identified; corrected source passed in a5. Old SatCloseDigest failed on index-0/all-empty/carry-zero statements; its replacement's finite checks passed, followed by a small 0+k conversion fix and the successful bridge in a6. AuditSimulator timed out while trying to unify index 0 with the index-9 instance; the corrected application passed in v1a2. AuditRetryHeadline then timed out at whnf/800000 heartbeats on its implicit validCov application; isolated audit_valid passed in v1a3 and all dependent audit modules passed. No residual Lean goal remains among the focused targets.

Milestones: 2f9f2980ee2 (published headline restored); 9f599d51d46 (index-9 selectors/finding); b4946fd55f6 (real-payment hypotheses/bounds); ce8a8c907fd (V1 attachment, audits and source closure); 1830de5d16f (frozen final replay inputs); d836a3c87bd (unattended job record). The final receipt/report commit contains the completed clean replay. Each was pushed only to archive refs/heads/wip/privacy/pv-sat-v2. No keys, wallets or funded authorities were deleted or altered. The export cert directory contains the sender's still-spendable devnet key material and must remain private.
