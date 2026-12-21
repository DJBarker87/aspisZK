# Independent adversarial referee report on `B3REPLAY.md`

**Verdict: ACCEPT-WITH-SCOPE.** I audited [B3REPLAY.md](B3REPLAY.md) at commit `83c1b9886b7` against [V2-PIN-5](V2-PIN-5.md) (`bash docs/v2-128/pin_check5.sh .` passed `38/38`, `python3 -B docs/v2-128/b3sound/stage.py --check` passed `6/6`, and `python3 -B docs/v2-128/b3replay/generate.py --check` passed `40/40`, **measured**). In a fresh sibling directory on `BUILD_HOST` with zero pre-existing target `.olean` objects, all `105` Lean modules compiled cleanly inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes (`7` `b3sound`, `53` `b3replay`, `45` bridge; `105/105` source SHA-256 matches, `437/437` standard-axiom records, `0` swaps, **measured**, **proved**). Independently rerunning `v2_pin5_chain_fixtures` against the pinned verifier and pool ELFs reproduced every output file byte-for-byte inside `1,299,999` CU (**measured**).

The `ASPIS5F5` port, unconditional Lean `acceptsB3 2517` replays of both 65,372-byte chain proofs, non-trivial `V2Model.B3.GoodKey`, removal of `formatAccept`, retirement of `joint/{Example,Settled,Witness96}.lean`, and direct invocation of `V2Model.B3.Joint3.joint` inside `wired_pin5_joint3` all withstand adversarial inspection. Three substantive claims remain scoped or open:

1. `LinkedExtract.extractFromAir` and `extractFromAirOpt` still accept the witness `w : Witness M` and its validity proof `hw` as external arguments supplied by the caller rather than reading `w` from the exchange trace or proof bytes. Lean reports an unused-variable warning on `hw` at `LinkedExtract.lean:29:21`, and `B3ReplayRefProbe.probe_extractFromAirOpt_returns_caller_witness` proves that supplying two distinct valid witnesses on the identical trace `tr` and proof `offers i` returns two distinct `SpendEntryB3` values (**proved**).
2. `wired_pin5_joint3` genuinely invokes `V2Model.B3.Joint3.joint` itself, yet constrains the game `g` to `B3Replay.tr` and `B3Replay.offers` only at one arbitrary pair `(x0, v0)` and leaves every campaign-level hypothesis unconstructed, including an unconstrained `gap : ℝ` (`probe_joint3_gap_one_vacuous` proves `1 ≤ limit ... 1`, **proved**) and `BatchClosure` (`check_batch_closure_arbitrary_steps` proves `recorded_of_base` accepts any `steps : Ω → ℕ`, **proved**). No witness replaces the retired `Witness96`.
3. `coupleGame` and `fixtureGame` still use zero-change `Build.wData` (rejected by the PIN-5 prover change guards), `fixturePool.slots` still ignores `b1`, `chainGame` still accepts empty-proof offers with tape-independent ledger and `recover = none`, and `front/Fixture.lean` remains untouched with unused coordinate `x 1` and zero `.inr` campaign slots.

Target not yet established. Establishing more than 128 bits of classical attack-work security without grinding within 1,300,000 CU for verification and pool settlement in one Solana transaction after proof staging against [V2-PIN-5](V2-PIN-5.md) requires closing the obligations in Section 5.

## 1. Fixture provenance and signed LiteSVM rerun

All `31/31` entries in [b3replay/chain-fixtures.tsv](b3replay/chain-fixtures.tsv) matched their recorded byte lengths and SHA-256 digests locally (**measured**). Decoding `transferStatement`, `withdrawalStatement`, `transferProof`, and `withdrawalProof` directly out of [b3replay/FixtureBlobs.lean](b3replay/FixtureBlobs.lean) reproduced the corresponding `.bin` files byte-for-byte (`2,037` bytes for each statement, `65,372` bytes for each proof, **measured**).

In a new sibling directory on `BUILD_HOST`, I ran the existing release binary `v2_pin5_chain_fixtures` (`d0eda169…`) with `SIM_SIGNER` pointing at the existing simulator signer keypair inside a `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scope against the pinned ELFs (`aspis_r1_cost_probe_program.so` `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19`, `1,761,064` bytes; `aspis_pool.so` `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765`, `505,272` bytes; `spl_noop.so` `79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9`, `18,592` bytes). The run exited `0` in `13.11` s with `70,760` KiB peak RSS and `0` swaps (**measured**), and `diff -rq` confirmed every output file was byte-identical to `b3replay-20261221/chain-out`.

| Fixture | Bytes | Header | SHA-256 | LiteSVM CU (measured) | Check |
|---|---:|---|---|---:|---|
| `AS2I` pool init | — | — | — | `105,587` | `tx_bytes=808` |
| `AS2D` deposit `1,000` | — | — | — | `750,856` | `tx_bytes=620` |
| `step2_transfer_A_to_R_C1.proof.bin` | `65,372` | `ASPIS5F5\x02` | `8434fcae4683369229630444e47140101702ef4ebbfec5c4aa0aa55b50c4a071` | `1,252,748` | `672/672` muts, replay unchanged |
| `step3_withdrawal_C1_to_C2.proof.bin` | `65,372` | `ASPIS5F5\x02` | `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` | `1,264,808` | `672/672` muts, replay unchanged |

The zero-change fixture CU values (`1,242,148` and `1,248,805`) appear in `v2-pin5-evidence/v2_pin5_negative.json` at lines `1172` and `1290`, while their statement-tag filenames (`a4f0baf5a836fa90`, `8e5c8d4cd692efc9`) come from the `v2_pin5_negative.rs` harness rather than the proof SHA-256 digests (`6a45d4f7…`, `d99d9c22…`). One minor provenance defect carries over from `pin5/v2_pin5_chain_fixtures.rs`: `chain_summary.json` is byte-identical to `v2-pin5-evidence/v2_pin5_chain_summary.json` and retains the stale string `"profile": "V2-PIN-4 (Option D1 / B1_packed)"` at line `118`, along with `pin4` seed labels at lines `134` and `136`, even though the ELFs, headers, and digests are V2-PIN-5.

## 2. `Pin5Air`, `b3sound`, and unconditional replay

Comparing `b3replay/Pin5Air.lean`'s `64`-word `activeMasksB3` list directly against `pin5/sentinel_v2_pin5.py::build_copy_schedule_24_pin5()` confirmed an exact match across all `64` blocks, with popcount `213`, `138` copy links, rows `427`, `444`, `492`, and `1017` active, and rows `1018` and `1019` inactive (**calculated**). `b3sound/wire.py` replaces `ASPIS5FG` and `q21-fg"` with `ASPIS5F5` (`0x35, 0x46, 0x35`) and `q21-fg5"` at header length `74` (`2,143` initial transcript bytes), and all five header theorems in [b3sound/HeaderCheck.lean](b3sound/HeaderCheck.lean) depend on zero axioms (**proved**).

Both acceptance theorems `tAccepts` ([b3replay/TAccept.lean](b3replay/TAccept.lean)) and `wAccepts` ([b3replay/WAccept.lean](b3replay/WAccept.lean)) prove `V2Model.B3Replay.acceptsB3 2517 tr (offers i)` unconditionally from `parseProof`, `traceScanTuple`, `Run.Nodes`, claim equalities, and `OrderedAccept` over the shared `2,517`-query trace `tr` (`535 + 535 + 535 + 532 = 2,137` Merkle queries plus `380` transcript queries). Inspecting `fwd8/OrderedScaled.lean` confirmed that `OrderedAccept` reads `terminal`, `weight`, `inactive`, `finalEval`, `queryWeight`, and `maskTotal`, and does not read `rows`, `sums`, or `link`. Inspecting [b3replay/Terminal.lean](b3replay/Terminal.lean) confirmed that `evalTerminalF5_toF` proves equality against the genuine Option B3 `terminalAtB3` (`occB3`, `suffixB3F5` with tweak `0x41531006` on blocks `4` and `33`, `atSlotF5` over `edgesB3` and `enabledB3`, and no `Pin3.sentinel`).

Three minor hygiene defects remain in `b3replay`:

- `completeAirB3` leaves the three `Air` fields unused by `OrderedAccept` (`rows`, `sums`, `link`) pointing to the PIN-3/PIN-4 definitions `Pin3.rows s`, `Pin3.sums`, and `Pin3.allZero s` (`139` links, sentinel row `1019`), confirmed by `probe_completeAirB3_unused_fields_are_pin3` (**proved**).
- Stale docstrings in `Terminal.lean` (lines `6`–`7`, naming D1, `141` edges, `paymentD1`, and `Pin3.sentinel`) and `ReplayCore.lean` (lines `8`–`13`, naming PIN-4 / D1 and `Pin3.accepts`), as well as private helper names `paymentPin3F5` and `initialD1F5`, reflect their D1 ancestry despite implementing Option B3.
- `b3replay/LinkedReplay.lean` and `b3witness/ChainFixture.lean` prove `fakeProofB3 ≠ tProof ∧ fakeProofB3 ≠ wProof` rather than `¬ acceptsB3 2517 tr (proofOffer ... fakeProofB3)`.

## 3. Extractor, `GoodKey`, and `wired_pin5_joint3` audit

`LinkedExtract.extractFromAir` and `extractFromAirOpt` ([b3replay/LinkedExtract.lean](b3replay/LinkedExtract.lean)) eliminate the hardcoded two-proof lookup against `offers 0` and `offers 1`, yet they do not extract witnesses from the exchange trace or proof bytes. Both functions take `w : Witness M` and `hw : Valid (baseB3 a.pay.toStatement v2Geometry) w` as external inputs, return `V2Model.B3.readRows a.pay.toStatement w` as `.wit`, and ignore `z`, `a.proof`, `a.claims`, `a.counters`, `a.order`, and `a.env`. Even Lean emits `warning: Variable name hw is not explicitly referenced` at `LinkedExtract.lean:29:21`. `B3ReplayRefProbe.probe_extractFromAir_wit_ignores_trace_and_proof` and `probe_extractFromAirOpt_returns_caller_witness` formalise both facts (**proved**).

`V2Model.B3.GoodKey` ([b3model/Privacy.lean](b3model/Privacy.lean)) is genuinely non-trivial: it changes from `True` to `∀ j : Fin h, x j ≠ zeroDigest24`, rejects the all-zero key vector (`goodKey_nontrivial`), gives zero abort mass for laws supported on `GoodKey` (`delta_of_supported`), and bounds uniform abort mass by `h / p^10` (`delta_uniform`). That predicate is separate from `D1Route.GoodKey` (Option B3 omits `cm[9] != 0` sentinels), and downstream privacy theorems take `hsupp : ∀ x ∈ law.support, GoodKey x` as an explicit premise.

`wired_pin5_joint3` ([b3replay/Joint3Wired.lean](b3replay/Joint3Wired.lean)) directly instantiates `V2Model.B3.Joint3.joint` (not `D1Route.secureD1Adaptive`), setting `g.accept = acceptsB3 2517`, `v0.1 = B3Replay.tr`, and `(plan g x0).submit v0 = B3Replay.offers`. The following table classifies its remaining premises:

| Premise group | Exact arguments | Status and risk |
|---|---|---|
| Single-point binding | `hacc`, `x0`, `v0`, `htr`, `hoff` | `hacc` holds for `acceptsB3 2517` (`tAccepts`, `wAccepts`); `x0` need not lie in `law.support` and `v0` need not be reachable in the campaign. |
| Campaign and extractor | `menu`, `normalised`, `P`, `unused`, `report`, `law`, `meter`, `shape`, `data` | Explicit unconstructed hypotheses. `Joint3.joint` reads witnesses from `menu`, not from `extractFromAir`. |
| Ledger and view transport | `j : Journal`, `complete : Complete`, `proj : compareViews`, `route : Route`, `gap : ℝ` | Explicit unconstructed hypotheses; `gap` is completely unbounded (`probe_joint3_gap_one_vacuous` gives `1 ≤ limit ... 1`). |
| Collision and closure | `nfRun..zeroRun`, `nfSecure..pairCR`, `nfClos..zeroClos`, `serial..vacant` | `BatchClosure` lets `steps` be arbitrary (`check_batch_closure_arbitrary_steps`); `BaseCosted` logs are not derived from the verifier or extractor execution. |
| Numerical cap | `cap : Q ≤ 2^96`, `pos : 0 < n`, `hcap` | Satisfiable at `Q = 2^96`, `n = 2^20`, `u = auxiliary`, `reserve = reserveExt`. |

Joint satisfiability of the full `wired_pin5_joint3` premise bundle has not been exhibited anywhere in the repository, because `joint/Witness96.lean` was retired without a replacement. As noted in `B3REPLAY.md`, `b3sound` and `b3replay` import zero `d1sound`/`d1replay`/`d1inst`/`d1route` objects, while `Joint3Wired` imports `joint3.Combined`, which transitively imports `b3model.Ledger` and the generic routing module `d1route.Adaptive`.

## 4. Clean capped recompile, `#print axioms`, and probe reruns

A lexical scan across all `73` `.lean` files added or edited in `83c1b9886b7` found zero `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` tokens outside `#print axioms` lines, and zero private host, login, or local-directory strings across all non-binary changed files (**measured**).

In a new sibling directory on `BUILD_HOST` with zero pre-existing target `.olean` objects (symlinking only untouched upstream dependencies and linking `bridge-lib/b3replay/*.olean` to our freshly built `pure-lib/b3replay/*.olean`), all `105` target modules compiled inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes using Lean `4.36.0-rc2` (`b35cb10c`) (**measured**):

| Target set | Modules | Exit | Summed wall (s) | Peak RSS (KiB) | Swaps | Warnings | Axioms | Source SHA-256 match |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `b3sound` (sequential, pure PIN-5) | `7/7` | `0` | `33.95` | `3,861,056` | `0` | `0` | `68/68` standard (`5/5` header = `∅`) | `7/7` |
| `b3replay` (`2` workers, pure PIN-5) | `53/53` | `0` | `1,441.65` | `6,482,336` (`TSemantic`) | `0` | `18` | `164/164` standard | `53/53` |
| `bridge` (sequential) | `45/45` | `0` | `122.26` | `5,654,736` (`Couple.Noise`) | `0` | `3` | `205/205` standard | `45/45` |
| `b3replayref.B3ReplayRefProbe` | `1/1` | `0` | `1.99` | `5,062,948` | `0` | `0` | `8/8` standard | — |

The three bridge warnings are `2` in `Couple.Interface` and `1` in `b3replay.LinkedExtract:29` (`hw` unused). All `105/105` source digests matched the committed receipt manifests (`b3sound/sources.tsv`, `b3replay/sources.tsv`, `b3replay/bridge-sources.tsv`); `.olean` digests differ (`0/105`) because Lean embeds absolute file paths in compiled objects.

Representative recompiled modules matched `B3REPLAY.md` closely: `Pin5Air` (`2.48` s, `4,578,452` KiB), `Trace` (`2.08` s, `4,612,856` KiB), `TSemantic` (`227.01` s, `6,482,336` KiB), `TFinal` (`166.24` s, `5,495,336` KiB), `TAccept` (`2.81` s, `4,625,272` KiB), `WSemantic` (`227.82` s, `6,479,304` KiB), `WFinal` (`169.20` s, `5,495,888` KiB), `WAccept` (`1.76` s, `4,634,124` KiB), `LinkedReplay` (`1.94` s, `4,667,880` KiB), `LinkedExtract` (`1.98` s, `4,854,484` KiB), `B3Chain2Probe` (`2.45` s, `5,046,168` KiB), and `Joint3Wired` (`2.69` s, `5,069,228` KiB).

Verbatim predecessor probe reruns and retired-stub checks produced the expected outcomes (**measured**, **proved**):

| Target | Exit | Result |
|---|---:|---|
| `b3chain2ref.B3Chain2RefProbe` (verbatim) | `1` | Fails on all targeted closures: `b3_goodKey_is_literally_true` (no longer defeq to `True`), `fakeProof_accepted_in_fixturePool` (`Payment.validate` ≠ `acceptsB3.1`), `formatAccept_ignores_trace` (`Unknown identifier formatAccept`), `coupleGame_zero_change_and_empty_offers`, and `fixtureGame_zero_change_and_external_bytes`. Still compiles on unchanged items (`fixturePool_ignores_b1`, `chainGame_accepts_empty_proofs`, `chainGame_hardcoded_recovery_and_tape_independent`, `front_fixture_still_zero_inr`, `front_fixture_slot0_disabled_and_slot1_unused`, `pay1_frontier_and_cleared_bit0`). |
| `joint3ref.Joint3RefProbe` (verbatim) | `1` | Fails at import because `joint3.ReplayWired` is excluded from the PIN-5 bridge. |
| `check_batch_closure_arbitrary_steps` | `0` | Confirms `Joint3.recorded_of_base` still accepts arbitrary `steps : Ω → ℕ` (`[propext, Classical.choice, Quot.sound]`). |
| `joint.Witness96` (retired stub) | `0` | Empty namespace compiles cleanly (`1.77` s, `4,895,260` KiB). |
| `joint.Example`, `joint.Settled` (retired stubs) | `1` | Fail at import because they still import the excluded `joint.Dialogue`. |

[b3replayref/B3ReplayRefProbe.lean](b3replayref/B3ReplayRefProbe.lean) establishes eight standard-axiom theorems confirming: `extractFromAir` ignores trace/proof and returns the caller's `w`; `extractFromAirOpt` distinguishes distinct caller-supplied witnesses on identical `tr`/`offers i`; `completeAirB3`'s three unused fields remain `Pin3.*`; `Joint3.limit ... 1 ≥ 1`; `GoodKey` is non-trivial while `front.Fixture` stays unchanged with zero `.inr` slots; `coupleGame` still runs zero-change `Build.wData` with empty proofs; `fixtureGame` still runs zero-change `Build.wData` and ignores `b1`; and `chainGame` still accepts empty proofs with `recover = none` and tape-independent ledger.

## 5. Remaining obligations

1. Implement a genuine trace/proof-reading witness extractor that derives `w : Witness M` and `Valid (baseB3 ...)` directly from `z : Exchange.Trace` and `a.proof` (including PIN-5 `OrderedTables` construction) instead of taking `w` and `hw` as caller arguments, and wire it into `wired_pin5_joint3`.
2. Construct 1,024-row symbolic Option B3 traces for nonzero-change `pay0` (transfer, change `363`) and `pay1` (`appendIndex = 1` withdrawal, change `76`) so `coupleGame`, `fixtureGame`, and `chainGame` unify on one valid game with non-empty verified offers and non-vacuous `.inr` pool slots in `front/Fixture.lean`.
3. Instantiate or discharge the campaign-level premises of `wired_pin5_joint3` (`menu`, `normalised`, `P`, `j`, `complete`, `meter`, `proj`, `shape`, `data`, `route`, `BaseCosted`, and `BatchClosure`), bound `gap` strictly below `1`, prove `¬ acceptsB3 2517 tr (proofOffer ... fakeProofB3)`, and exhibit a non-degenerate satisfiability witness replacing `Witness96`.
4. Clean up the minor hygiene items: point `completeAirB3.rows/.sums/.link` at Option B3 equivalents, fix the stale PIN-4/D1 strings in `pin5/v2_pin5_chain_fixtures.rs`, `chain_summary.json`, `Terminal.lean`, and `ReplayCore.lean`, and remove the unused `hw` warning in `LinkedExtract.lean:29` and the two warnings in `Couple.Interface`.
5. Instrument `memWrite` and `publicBytes` in `CostM`, prove memoised `50`-call cost for `findNodePair`, prove the operational conversion replacing `BatchClosure`, bound journal history length, root-history rollover eviction, and `assetId` separation, close the SHA-256 `2^128` birthday limit and Plonky3 `0.6.1` Poseidon2-24 assumptions, separate `d1route.Adaptive` from `b3model.Ledger`, and prove model-to-code refinement against the pinned V2-PIN-5 Aeneas translations (`AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, `AspisV2Pool/Funs.lean` `5b6689ea`) and ELFs (`72256713`, `48502802`) inside `1,299,999` CU.

## Where this comes from

This report audits branch `v2-128-b3replay` at commit `83c1b9886b7` from referee branch `v2-128-b3replayref` against [V2-PIN-5](V2-PIN-5.md) (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). The audited specification is [docs/v2-128/B3REPLAY.md](B3REPLAY.md), and the new adversarial Lean probe is [docs/v2-128/b3replayref/B3ReplayRefProbe.lean](b3replayref/B3ReplayRefProbe.lean). No Rust source, overlay, pin manifest, release file, or file outside `docs/v2-128` was modified.
