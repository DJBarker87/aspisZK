Repaired quick theorem proved: PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_quick_eps; bound Q1/2^186 + (Q2+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole + 56/2^190; real payment supplies 20 corresponding base arguments of 26 (21 of 27 including hEps at zero), subject to the explicit native-to-guard-layout attachment below; old premise false at the relayer-pin real payment: not shown.

# Quick theorem repair, job bz-quick

Started at bfc6b731447 on codex/pv-v2carry-20261127. Implementation pin remains e029f5d5622. All Lean/tool additions start QPCClear; no module with a passing receipt was edited. No guard replay, rank computation, Rust build, or Mac Lean compile was run. No cert/ file was read or copied; no wallet/account key was touched. Only archive is a push destination.

## Mathematical repair

New file: `lean/QPCClearCorollary.lean`. Full theorem name: `PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_quick_eps`.

For rational epsPole with hEps : 0 ≤ epsPole, the exact bound is

```text
((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159
 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190.
```

The left side is the same absolute difference between the quickNativeG063 Boolean-observer probability and the wallet-weighted baselineInput62/G4 law as in QPCCorollary; the exact tape parameter is N=28423216. All data, observer, store and query-budget binders are retained. epsPole=0 removes the additional term with hEps=le_rfl; the general theorem still displays the charge.

The replacement premise is, for every Material4 mat, letting z be the same arithmeticColumns23 value:

```lean
helperClear23 pre index variant (canonicalRep22 qmBase words tower z.2.lambda)
  (canonicalRep22 qmBase words tower z.2.chi) →
row14 (PTOP.GuardModel.installSourceLayout g).w
  (LateRowsPivot.extraCoefficients (PTOP.GuardModel.installSourceLayout g).order
    (PTOP.GuardModel.installSourceLayout g).first) z.1 =
  cube 10 (oracle23 (PTOP.GuardModel.installSourceLayout g)
    (canonicalRep22 qmBase words tower) terminal z)
```

Trace of use: QPCBinding.bound_sufficient consumes model_binding, installed_check and the five individually named public facts, with no material, cube or clearance argument. installed_check follows from instance_added. QPCNative.quick_native_eq then rewrites the complete quick Boolean experiment to nativeG063 for all challenges, not merely clear challenges. Only the final application consumes the cube premise; it is now SatEpsFinal.privacy_one_spend_final_eps. Its existing checked_cut_mass_zero_clear/oneSpend_cut_transport proof provides the checked-cut treatment and hEps bounds that zero mass. No non-clear guard case was discarded, no new pole hypothesis was assumed, and no additional guard rank certificate is required by this conditional theorem.

## All proof arguments and real-payment evidence

The audit counted 26 explicit proof arguments, including terminalShape and excluding data/typeclass binders. The repaired statement has those 26 with the cube premise replaced, plus hEps: 27. `QPCClearArguments.tsv` contains each complete exact new binder, the native payment target statement, proof expression, state quantifier and limitation. The table below summarizes all 27; it does not replace those full statements.

Sources are read-only Git blobs at archive/wip/privacy/pv-sat-v2, immutable pin 8226ed5149c. `QPCClearPaymentEvidence.tsv` hashes the source/receipt files. Fresh-state record: `evidence/satisfier-v2-20261201/v2lean/SatCloseFinal.lean`, privacy_one_spend_inhabited. Any-state record: `evidence/bz-store-20261202/lean/SatStoreInhabited.lean`, privacy_one_spend_any_store_inhabited. The latter quantifies over arbitrary AspisRR.History and PVSim.Prelude.Store without freshness/validity restrictions; callAt rebuilds the call with that history. Its passing receipt is reused: source 7557d625f98, exit 0, 3.00 s, peak RSS 4,906,196 KiB, swaps 0; SHA256 98a90898e03f33db157e2238e4468c59690c87be68cfe26ad74955eb22f13793. This job does not recompile or import that record.

**Count and binding qualification.** “Supplied” below means the corresponding SatEpsFinal proof argument at the native payment's own binding (Native.pivot, Native.g, Satisfier.base, paymentLayout). It is not a compiled instantiation of all 20 into the guard-specialized quick theorem. That theorem retains the old code-determined binding physicalRow 0 / installSourceLayout g / GuardModel.qmBase. Native.g.w is I3.publicWeight42, whereas installSourceLayout installs sourceAWeights on A lanes; no equality/transport between those whole layouts is supplied by either inhabitant theorem. Concrete attachment must establish that identification (including the chosen base, words/tower and resulting call) before reusing the native proofs. LEAD TO CONFIRM: the preserved guard specialization is the intended binding. No alternate binding is silently substituted and no new lead ruling is needed for the conditional repair.

| # | Proof argument | Supplied by native real-payment record? | Evidence / remaining obligation |
|---|---|---|---|
| 1 | terminalShape | Yes, at native binding | Native.terminal_shape: last inactivity, shifted points, inactive-copy condition. |
| 2 | hfacts | Yes | Native.family: pivot exclusion and insert-pivot equality with code. |
| 3 | hcode | Yes | Native.code_card: exactly 810. |
| 4 | instance_added | Yes, at native binding | instance_binding for call; original_any_wallet.instance_added for callAt history store. Whole I52 call equality, not just two callbacks. |
| 5 | guard | Yes | Payment.guard checks the exported 1596-byte public record. |
| 6 | w26 | Yes | Native.w26, every input. |
| 7 | hpre | Yes, at native base | Payment.hpre: exported columns in typedColumns base. |
| 8 | geometry | Yes, at native binding | Native.native_geometry, GeoPoint52. |
| 9 | chart | Yes | Native.native_chart, ChartPoint52. |
| 10 | degree | Yes, including any store | Payment.issued_degree for every call/store/challenge, stronger than the conditional target. |
| 11 | valid | Yes, including any store | Close.valid_general through payment_bank, under the three contracts below, for every environment/coin pair and coverage/non-pole prefix. |
| 12 | nodes_distinct_added | Yes | Native.native_nodes. |
| 13 | helper_balance_added | Yes | Clear helper-balance theorem from the native bank; no assertion at poles. |
| 14 | material_degree_added | Yes | For every Material4 and alpha, the native arithmetic oracle has Degree27. |
| 15 | material_cube_clear_added | Yes | Close.material_cube_clear_of_bank platform std trailing _ (payment_bank platform std); for every clear material. |
| 16 | padding_support_added | Yes | real_payment_padding.1 for every ready and active coordinate. |
| 17 | padding_total_added | Yes | real_payment_padding.2 for every ready. |
| 18 | weights_total | Yes, model callback | allocateWeights is constant true; not native allocator success. |
| 19 | evaluation_total | Yes, model callback | allocateEvaluation is constant true; not native allocator success. |
| 20 | walletKeys_added | Yes, model probability law | wallet_product at walletMu/walletNu: independent normalized law and 190-bit key atom bound; not an OS entropy proof. |
| 21 | hEps | Yes at epsPole=0, independently | le_rfl; for a general rational epsPole, nonnegativity remains explicit. |
| 22 | model_binding | No | For EVERY challenge, s.traceGuard and s.guard4 equal decide of the mathematical guards at sourceIssued. Native Rust-to-model attachment remains separate. |
| 23 | NodeEmbedding | No | For every CheckReached challenge and every n, node = algebraMap M31 WideE (lineNode n), for one common lineNode. |
| 24 | Geometry | No | SpecAttemptPivot.geo at every CheckReached challenge. |
| 25 | GeometryBase | No | TypedSpecPivot.geoBase qmBase at every CheckReached challenge. |
| 26 | Embedding | No | g.embedding = algebraMap QM31 WideE. |
| 27 | LastInactive | No | Physical row 1023 inactive at every CheckReached challenge. |

The six guard obligations are not supplied by either real-payment inhabitant. CheckReached means exactly both Boolean guards equal true; it does not assert existence of a passing challenge. Existing candidate results at one challenge are not universal payment discharges. GeometryBase/LastInactive have conditional public-fact derivations in the guard cone; their concrete attachment still needs the same data binding. The conditional theorem remains valid in the all-refusal case. No fast Rust real-payment privacy theorem is claimed here.

Native real-payment facts retain explicit contracts I1.PlatformWord64, I2.StdRangeInclusiveContains, I3.StdU16TrailingZerosAdopted16Nov. Their recorded trust footprint also includes, besides propext/Classical.choice/Quot.sound, the already-named translated-library constants alloc.collections.TryReserveError; Pair.Insts.CoreCmpPartialEqPair.eq; alloc.vec.Vec.dedup; alloc.vec.Vec.reserve; alloc.vec.Vec.try_reserve_exact; core.num.U16.count_ones; core.num.U16.trailing_zeros; core.num.U32.reverse_bits; core.slice.Slice.sort_unstable; core.ops.range.RangeInclusive.contains; core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual; core.option.Option.Insts.CoreOpsTry_traitTry.branch; core.iter.traits.iterator.Iterator.any.default. They are not new axioms introduced by this pass. Export-to-model identity remains the native record's script/hash boundary.

## Optional old-premise control

**Not shown vacuous at the relayer-pin real payment.** No new counterexample is claimed or compiled. The previous payment's c759faef539d95728d1031dc2aca656f443ce51f SatMaterialDecision.material_cube_incompatible_with_trailing concerns index 0 and its old payment data, and states incompatibility with the explicit trailing-zeros contract. SatPoleMaterial fixes lambda=0, chi=1124073481 and a point44 selector, using native terminal/selector lemmas. The requested new payment uses index 9 and changed public/semantic data. Those old pole modules are not present in the selected relayer closure; importing their old objects would neither re-key them nor satisfy source closure. Porting the native terminal/selector cone and attachment is beyond a cheap single control. No large concrete cube was reduced.

Exact optional residual at the native relayer payment: prove `I3.StdU16TrailingZerosAdopted16Nov → ¬ (∀ mat : Material4, let z := arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep Payment.pre 9 .privateTransfer (restrictMaterial21 mat); row14 Native.g.w (LateRowsPivot.extraCoefficients Native.g.order Native.g.first) z.1 = cube 10 (oracle23 Native.g rep Payment.terminal z))`, then attach the same binding to the quick specialization. No unsuccessful Lean proof attempt is being presented as evidence of falsehood.

## Compilation and source closure

Focused source revision: c1f32c67c893d73d1c39b79bdfe55fb68279f82d. Lean target: QPCClearCorollary only. First and only Lean compile: exit 0, wall 4.52 s, peak RSS 4,600,508 KiB, swaps 0. QPCClearLedger.tsv records source SHA256 566f6ef727bbb1a19f8b6077e72b5b93fe645d79dc7a31ae35a38da6a7467ccb. The same compile printed `#check` and `#print axioms`: propext, choice (= Classical.choice under the open namespace), Quot.sound only; QPCClearAxioms.tsv records both printed and qualified names. No translated-library opaque constant is in this conditional theorem's axiom footprint. The initial runner preflight stopped before admission/Lean because the optional Cli object root was absent; its corrected runner uses only existing package roots, as the passing guard/V1 runners do. No failed Lean compile was retried.

Lane: `project-offloads/codex-pv-bz-quick`. Portable command, from that lane:

```sh
python3 tree/c1f32c67c893d73d1c39b79bdfe55fb68279f82d/evidence/v2carry-20261127/tools/QPCClearRun.py c1f32c67c893d73d1c39b79bdfe55fb68279f82d QPCClearCorollary
```

Each Lean invocation runs through ~/streamb-slots/turn.sh and then systemd-run --user --scope with MemoryHigh=5G, MemoryMax=6G, MemorySwapMax=0; `/usr/bin/time` records elapsed seconds, peak RSS KiB and swaps. Exact inner command is `lake env env LEAN_PATH=<ordered roots> lean --root=<source root> -j1 -M5500 -DElab.async=false -o objects/QPCClearCorollary.olean <source root>/QPCClearCorollary.lean`, under a 600-second timeout. No other admission check or temperature wait. Free disk at launch preflight was 159 GiB, above the 64 GiB floor. The source is transferred from git archive, and the runner records its SHA256. Raw launch/admission/output/timing files remain on the host; only the short portable ledger and parsed axiom result enter the repository.

Source root: `tree/c1f32c67c893d73d1c39b79bdfe55fb68279f82d/evidence/v2carry-20261127/lean`. LEAN_PATH order (project-offloads prefix on all roots after the first):

1. This lane's `objects`.
2. `codex-pv-guard7-20261201/clean-c1/objects`.
3. `codex-pv-v1s7-20261201/clean-c1/objects`.
4. `codex-pv-v2carry-20261127/clean-s5-c2/objects`.
5. `unified-20261126/objects`.
6. `rootswitch/objects-emission`, then `rootswitch/objects`.
7. `codex-pv-unify-20261125/objects`, then `codex-pv-unify-cert-20261125/objects`.
8. Pinned Mathlib package roots under `future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/`: batteries, Qq, aesop, proofwidgets, importGraph, LeanSearchClient, plausible, mathlib, each suffixed `.lake/build/lib/lean`. Cli is absent and excluded.
9. `future-version-20261111/x20/aeneas-objs`.

Toolchain leanprover/lean4:v4.36.0-rc2, Mathlib 9d581dfff2e4. Existing successful dependency objects are reused by reference; none of the 260 guard modules is recompiled. `QPCClearImportClosure.tsv` supplies exactly one source/hash/import binding for every project module in the headline closure. All 3298 selected modules are sources in this branch, checked from committed Git blobs, with MISSING 0, duplicate selected bindings 0 and source/hash mismatches 0. Selection combines the existing V2, V1 and guard manifests plus the new headline; no duplicate source was copied.

Required global checker on the compiled milestone commit 3acf96cfbcb (exit 3; theorem/dependency sources unchanged from the compile revision):

```text
commit 3acf96cfbcb: roots 1, closure modules found 3291
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 747
```

The global checker chooses historical copies by basename without the runner's selection. This is disclosed as an ambiguous global check, not a pass. The selected source check above disambiguates the runner's actual imports. The selected closure check also passed at 3acf96cfbcb with the same 3298 source bindings; regenerating the argument tables produced no diff. No full-manifest replay was requested or run.

## Successor

The conditional repair and complete proof-argument table are finished. One new Lean module compiled once, exit 0; no host compile remains running. Do not edit or recompile QPCClearCorollary unchanged. Compiled milestone commit 3acf96cfbcb contains the theorem source, its runner, exact source selection, receipt, axiom result, table generator and payment-source hashes; only archive/wip/privacy/pv-v2carry is pushed. This report is mirrored to the lead at every milestone.

The optional relayer counterexample is explicitly not shown, after the cheapness assessment above; it is not a failed or pending required compile. Native-to-guard layout attachment and the six guard obligations remain concrete-payment composition work, not assumptions discharged by this repair. A successor tackling that separate attachment should first isolate the equality of I3.publicWeight42 and the installed A weights, establish the base/tower and call transport, then attach both callbacks for every challenge; successful rank certificates at one challenge alone do not suffice. No six-attempt blocker or lead ruling is asserted. Before final publication, preserve the supplied-versus-attached distinction in the first line and table.
