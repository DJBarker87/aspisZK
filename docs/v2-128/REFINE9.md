# Pointwise verifier refinement ported to V2-PIN-5

This document records the port of the pointwise verifier-equivalence proofs under `docs/v2-128/refine/` from V2-PIN-3 (`AspisV2/Funs.lean` `fe9969cc`) to V2-PIN-5 (`AspisV2/Funs.lean` `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d`). Under V2-PIN-5, the verifier uses Option B3 with an explicit pair-leaf occupancy bit, Faerie Gold D1, the native proof magic `ASPIS5F5`, the domain suffix `...-fg5`, `138` copy links, `12` copy patterns, `N_GL = 29`, `N_SCRATCH = 74`, `45` group-pattern slots, `276` tag entries, `213` active rows, and `12` inactive groups. The preflight gate `bash docs/v2-128/pin_check5.sh .` passed with `38 passed, 0 failed`.

On the dedicated build host (`BUILD_USER@BUILD_HOST`), I staged a fresh workspace from `docs/v2-128/port5b/stage.py` with a fresh object directory and reused only the compiled V2-PIN-5 object cache (`AspisV2/Funs.lean` `323ccaad`) and the pin-independent BCH library object cache on `LEAN_PATH`. I excluded all 14 `rev.*` modules from any older cache so no object from an earlier pin entered the build. Out of `319` staged compilation targets in the refinement dependency graph, `303` compiled with exit code `0`, `0` swaps, peak RSS `6,430,768 KiB` (below the `8 GiB` cgroup cap with `MemorySwapMax=0`), and zero `sorryAx` references. The full per-target receipt log sits in [refine9-receipts.tsv](refine/refine9-receipts.tsv). Sixteen targets remain uncompiled, comprising twelve PIN-3 concrete binary fixture modules, two probe files that import those fixtures, and two campaign-level files (`Forward` and `Audit`) whose staged copies come from the campaign directory rather than from `refine/`.

The headline equivalence and soundness theorems compile against V2-PIN-5 with zero `sorryAx`. Because SBF-to-LLVM correspondence, the Solana syscall boundary, the Pool program (`5b6689ea`), the concrete V2-PIN-5 binary fixture proofs, and the `BCH25_Theorem_4_6 G` coding assumption remain open at this layer, the overall contract of more than 128 bits of classical security without grinding within 1,300,000 compute units in one transaction is Target not yet established.

## Scope and changes from V2-PIN-3

Between V2-PIN-3 and V2-PIN-5, the Rust verifier changed in five ways that touch the refinement proofs. First, the proof header and magic are now native (`ASPIS5F5` and the `74`-byte header ending in `...-fg5`), so the involutive wire relabellings that mapped PIN-3 traces onto PIN-2 (`swapHeader`, `swapMagic`, `mapTrace`, `swapUser`) collapse to identities in `Pin3Wire.lean`. The `DOMAIN_TAG` byte length grew from `26` to `27`, which shifted the header slice endpoints in `SliceWrites.lean`, `SliceInitial.lean`, and `rev/RevSemantic.lean` from `68/69/73/81` to `69/70/74/82`. Second, the pair-leaf occupancy bit and removal of the recipient-salt offset term changed the copy-constraint tables from `139` links, `16` patterns, `N_GL = 32`, `N_SCRATCH = 83`, `51` group-pattern slots, and `278` tag entries to `138` links, `12` patterns, `N_GL = 29`, `N_SCRATCH = 74`, `45` group-pattern slots, and `276` tag entries, with `pattern_values_and_offsets_24` replaced by `pattern_values_windowed_24` in `CopyPairRefine.lean` and `rev/RevSemantic.lean`. Third, `Selectors24.active` now partitions the active blocks into six classes rather than five, because blocks `29` and `32` use `low 0 + low 11` while blocks `53` and `56` use `low 0 + low 12`, which required updating `SelectorsRefine.lean`. Fourth, the folded-weight inactive groups shrank from `14` to `12`, which required updating `FoldedWeightMath.lean` (while `FoldedWeightRefine.lean` and `SemanticRunningRefine.lean` recompiled cleanly on top of the updated module). Fifth, `extractTrace` in the PIN-5 model returns `V2Model.D1AirRelation` rather than `V2Model.Pin3AirRelation`, so `fwd8/OrderedScaledPin3.lean`, `fwd8/Compose8.lean`, `rev/SoundTransport.lean`, `rev/WireBound.lean`, and `iff/TopIff.lean` now state their extracted witnesses against `V2Model.D1AirRelation`, and `SemanticPackedRefine.lean` proves the D1 semantic lane packing including the occupancy bit and lane `22`/`23` adjustments.

In addition to those semantic ports, fifteen helper modules received disambiguation or deduplication edits so they type-checked against the V2-PIN-5 `P4`–`P10` imports without duplicate declarations or namespace collisions (`PrepFrames`, `ExternalModel`, `PackGroup`, `ShortPosition`, `InternalRound`, `InternalConstants`, `ResidualModel`, `AuxiliaryPack`, `ParseRows`, `ClockExcerpt`, `ClockRows`, `RecordedParse`, `RootRecord`, `HostRecorded`, `HostWindow`, `ProbeRead`, `ProbePrefix`, `OpeningWindow`, and `SourceRows`), and six downstream files (`fwd8/SupertraceLift`, `fwd8/TopForward8`, `rev/RevFormat`, `iff/InterfaceBridge`, `iff/ForwardExport`, and `iff/ReverseContains`) replaced `List.mem_map` steps on `Pin3Wire.mapTrace` with direct identity terms.

On the build host, three generated online modules absent from the repository tree (`OnlineRoots.lean`, `OnlineSlices.lean`, and `OnlineReports.lean`, corresponding to the output of `docs/v2-128/refine/online_sources.py`) were supplied as single-line re-export shims (`import RecordedRoots`, `import SuppliedRequest`, and `import ExactOpenings`) inside the staged scratch workspace. Those three shims were not committed as source files because `online_sources.py` is the repository generator for them.

## Headline equivalence and soundness theorems on V2-PIN-5

All theorems below were compiled against V2-PIN-5 (`AspisV2/Funs.lean` `323ccaad`) with zero `sorryAx` and re-checked by [Refine9Probe.lean](refine/Referee/Refine9Probe.lean) (`rc=0`, wall `1.80 s`, peak RSS `4,718,032 KiB`, `0` swaps, SHA-256 `71b8b836e44a...`). Because `Pin3Wire.mapTrace` and `Pin3Wire.swapMagic` are now identities on V2-PIN-5, `ModelAccepted` evaluates directly on the native trace `z` and proof bytes `x`.

The headline verifier equivalence theorem in `iff/TopIff.lean` is proved as follows:

```lean
theorem verify_iff_model_recorded_pure {Q : ℕ}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace}
    (alloc : VerifierAllocations)
    (caller : CommonCaller pub o pay env)
    (hClean : CleanTrace Q z) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      ModelAccepted pay env Q z (bytes b.val)
```

Its axioms are `[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact]`, with zero `solana_hash` axioms and zero `sorryAx`. The same file also proves `verify_iff_model_recorded`, `verify_iff_model_from_publicMatch_pure`, `verify_iff_model_from_publicMatch`, `verify_iff_model_byteRun_pure`, `verify_iff_model_byteRun`, `verify_iff_model_all_interfaces`, and `verifierWireFailure_implies_wireMiss_on_clean`.

The matching adaptive soundness theorem in `iff/TopIff.lean` binds the exact same `ModelAccepted` predicate (`WireAcceptance`) to extraction of a valid `Payment.Pin3.relation pay.toStatement v2Geometry wit` and `V2Model.D1AirRelation pay.toStatement v2Geometry wit` witness:

```lean
theorem iff_adaptive_soundness_bound (pay : Payment.Public) (alloc : VerifierAllocations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y : Words Q =>
        AdaptiveIffFailure pay Q (byteRun u Q [] y)) ≤
      Q * (RO.factor * readLimit) + J Q
```

Its axioms match `verify_iff_model_recorded_pure` (`[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact]`). The fixed-envelope corollary `iff_soundness_bound` and the numerical evaluations `iff_soundness_bound_at_2_96` (`< 1 / 2^37`), `iff_soundness_bound_at_2_127` (`< 2 / 5`), `iff_adaptive_soundness_bound_at_2_96`, and `iff_adaptive_soundness_bound_at_2_127` all compiled with the same axiom set. On the forward and reverse branches individually, `V2.Refine.Fwd8.forward_extracts` and `V2.Refine.Fwd8.forward_failure_bound_at_2_96` carry `[propext, Classical.choice, Quot.sound, solana_hash.Hash, solana_sha256_hasher.hashv, alloc.collections.TryReserveError, solana_hash.Hash.to_bytes, alloc.vec.Vec.try_reserve_exact]`, and `V2.Refine.Rev.wire_bound` carries `[propext, Classical.choice, Quot.sound]`.

The probe `Refine9Probe.lean` also verified six V2-PIN-5 concrete constants directly against the translated verifier: `COPY_LINKS_24_COUNT = 138#usize`, `N_SCRATCH = 74#usize`, `N_GL = 29#usize`, `COPY_PATTERNS_24_COUNT = 12#usize`, `pin3Header.length = 74`, and `pin3MagicBytes = "ASPIS5F5".toUTF8.data.toList`. The first four depend only on `[propext, Classical.choice, Quot.sound]`; the last two depend on no axioms.

## Module status table

The repository holds `493` `.lean` files under `docs/v2-128/refine/` (`436` top-level, `15` in `fwd8/`, `17` in `iff/`, `18` in `rev/`, and `7` in `Referee/`). The staged V2-PIN-5 build graph covers `319` targets, listed individually with exit code, wall time, peak RSS, swaps, and source SHA-256 in [refine9-receipts.tsv](refine/refine9-receipts.tsv). The table below summarises every edited module, every headline module across `fwd8/`, `rev/`, and `iff/`, the remaining unchanged compiled targets, and every uncompiled target.

| Module | PIN-3 status | PIN-5 status | Key theorems / notes |
|---|---|---|---|
| `Pin3Wire` | Proved (relabelling) | Ported (`0`, `2.30 s`, `3,714,380 KiB`) | `pin3Header_length` (`74`), `pin3MagicBytes_length`, identity `swapHeader`, `swapMagic`, `mapTrace`, `swapUser` |
| `SliceWrites` | Proved (`81`) | Ported (`0`, `1.57 s`, `4,289,800 KiB`) | Updated `read_header` slice bound from `81` to `82` |
| `SliceInitial` | Proved (`68..81`) | Ported (`0`, `2.28 s`, `4,324,864 KiB`) | `domain_lengths` (`42`, `27`), `69/70/74/82` header offsets |
| `FoldedWeightMath` | Proved (`14` groups) | Ported (`0`, `23.02 s`, `5,001,760 KiB`) | Updated to `12` inactive groups (`s0..s7`) |
| `FoldedWeightRefine` | Proved | Compiled (`0`, `16.11 s`, `4,895,416 KiB`) | Recompiled cleanly on `12` inactive groups |
| `SelectorsRefine` | Proved (`5` classes) | Ported (`0`, `17.05 s`, `4,928,168 KiB`) | Six `activeClass`/`activeLow` classes including `29, 32` |
| `SemanticRunningRefine` | Proved | Compiled (`0`, `23.14 s`, `4,835,420 KiB`) | Recompiled cleanly against updated folded weights and selectors |
| `CopyPairRefine` | Proved (`139`, `83`, `16`) | Ported (`0`, `55.21 s`, `5,560,952 KiB`) | `pattern_values_windowed_24_refines`, `evaluate_pair_with_selectors_24_refines` (`138` links, `74` scratch, `12` patterns, `29` GL, `45` GPL, `276` tag entries; zero `sorryAx`) |
| `SemanticPackedRefine` | Proved (PIN-3) | Ported (`0`, `68.16 s`, `5,721,004 KiB`) | `add_preweighted_refines`, `add_preweighted_shared_refines`, `bounded_append_carry_refines`, `add_path_lanes_24_refines`, `add_value_lanes_24_refines`, `add_occupancy_lanes_24_refines`, `add_public_digest_lanes_24_refines`, `add_schedule_lanes_24_refines`, `semantic_packed_24_refines` |
| `TerminalRefine` | Proved | Compiled (`0`, `4.95 s`, `4,718,800 KiB`) | Terminal refinement recompiled cleanly |
| `TopForward` | Proved | Compiled (`0`, `3.73 s`, `4,699,960 KiB`) | Top forward refinement recompiled cleanly |
| `PrepFrames`, `ExternalModel`, `PackGroup`, `ShortPosition`, `InternalRound`, `InternalConstants`, `ResidualModel`, `AuxiliaryPack`, `ParseRows`, `ClockExcerpt`, `ClockRows`, `RecordedParse`, `RootRecord`, `HostRecorded`, `HostWindow`, `ProbeRead`, `ProbePrefix`, `OpeningWindow`, `SourceRows` | Proved | Ported (`0`, `1.57–2.86 s`, `4.06–4.32 GiB`) | Disambiguated `pieces`/`pack`/`step`, removed duplicate definitions already imported from `P4`–`P10`, updated `sampleBasisOF` and `v2 e i` counts |
| `239` remaining top-level & helper targets in `targets319.txt` | Proved | Compiled (`0`, see TSV) | Unchanged declarations re-verified by single-file compile against PIN-5 |
| `fwd8.OrderedScaledPin3` | Proved (`Pin3AirRelation`) | Ported (`0`, `4.03 s`, `4,575,388 KiB`) | Updated witness relation to `V2Model.D1AirRelation` |
| `fwd8.SupertraceLift` | Proved | Ported (`0`, `5.37 s`, `4,728,060 KiB`) | `orderedStates_of_clean_lift`, `uncontested_of_clean_lift`, `leafInjective_of_clean_lift`, `supertrace_lift_reader` |
| `fwd8.TopForward8` | Proved | Ported (`0`, `16.45 s`, `4,713,728 KiB`) | `logsWith_det`, `executes_iff_logsWith`, `supertrace_coins`, `emitted_accepts_v8`, `emitted_accepts_v8_library4` |
| `fwd8.Compose8` | Proved (`Pin3AirRelation`) | Ported (`0`, `5.06 s`, `4,680,600 KiB`) | `orderedScaledRunExtractable_pin3`, `forward_extracts`, `forward_failure_uncovered`, `forward_failure_bound`, `forward_failure_bound_at_2_96` |
| `fwd8.Adaptive8` | Proved | Compiled (`0`, `1.92 s`, `4,691,980 KiB`) | Adaptive failure bound |
| `fwd8.Oracle8`, `fwd8.Interleave8`, `fwd8.RealOrder8`, `fwd8.ScaledLineRefine`, `fwd8.DecoderBridge`, `fwd8.OrderedScaled`, `fwd8.TraceFromClean`, `fwd8.StrictFormat` | Proved | Compiled (`0`, peak `6,389,592 KiB`) | All non-fixture `fwd8/` modules green on PIN-5 |
| `rev.RevFormat` | Proved | Ported (`0`, `2.84 s`, `4,687,944 KiB`) | `traceSound_mapTrace`, `traceSound_of_pin3H_mapTrace`, `verifierAllocations_iff`, `slot_order_unique` |
| `rev.RevSemantic` | Proved (`139`, `83`, `16`) | Ported (`0`, `23.06 s`, `5,550,984 KiB`) | Updated copy-table totality (`138`, `74`, `29`, `12`, `45`, `276`, `pattern_values_windowed_24_refines`), removed recipient-salt offset steps, updated `DOMAIN_TAG` offsets to `69/70/74/82` |
| `rev.RevPrep`, `rev.RevRelations`, `rev.RevFinal`, `rev.RevMerkle`, `rev.RevLeaves`, `rev.RevParents`, `rev.RevSort`, `rev.RevSweep`, `rev.QueryOrderModel`, `rev.ScanExecutable`, `rev.FixtureScan` | Proved | Compiled (`0`, `1.76–11.21 s`) | All `rev/` submodules compiled cleanly on PIN-5 |
| `rev.SoundTransport` | Proved (`Pin3AirRelation`) | Ported (`0`, `14.36 s`, `4,762,472 KiB`) | Updated witness relation to `V2Model.D1AirRelation` |
| `rev.TopReverse` | Proved | Compiled (`0`, `1.76 s`, `4,686,596 KiB`) | Reverse headline theorem |
| `rev.WireBound` | Proved (`Pin3AirRelation`) | Ported (`0`, `1.70 s`, `4,681,572 KiB`) | `wireMiss_included`, `wire_bound` (`[propext, Classical.choice, Quot.sound]`) |
| `iff.InterfaceBridge` | Proved | Ported (`0`, `4.49 s`, `4,739,736 KiB`) | `CleanTrace.consistent_mapTrace`, `cleanTrace_of_clean_lift`, `statementValid_of_terminal` |
| `iff.ForwardExport` | Proved | Ported (`0`, `12.52 s`, `4,896,764 KiB`) | `forward_exports_statementValid`, `forward_exports_inputBytesMatch`, `forward_exports_wireAcceptance_library4` |
| `iff.ReverseContains` | Proved | Ported (`0`, `8.27 s`, `4,871,760 KiB`) | `reverse_ok_and_contains_library4` |
| `iff.OracleIff` | Proved | Compiled (`0`, `53.60 s`, `6,430,768 KiB`) | `recordedHandler_iff_sha_contains` |
| `iff.TopIff` | Proved (`Pin3AirRelation`) | Ported (`0`, `2.75 s`, `4,752,076 KiB`) | `verify_iff_model_recorded_pure`, `iff_adaptive_soundness_bound`, `iff_soundness_bound`, `_at_2_96`, `_at_2_127` |
| `Referee.Refine9Probe` | New (PIN-5) | Compiled (`0`, `1.80 s`, `4,718,032 KiB`) | Checks six PIN-5 constants and headline axioms with zero `sorryAx` |
| `fwd8.Fixture8`, `fwd8.Withdrawal8` | Proved (PIN-3 `.bin`) | Not ported | Reference frozen PIN-3 `ASPIS5FG` withdrawal fixture (`SPL-withdrawal-fee37.bin`), absent from staged tree |
| `iff.Pin3AlgebraCore`, `iff.Pin3AlgebraData`, `iff.Pin3Algebra`, `iff.Pin3MerkleData`, `iff.Pin3ParseNodes`, `iff.Pin3TraceData`, `iff.Pin3Trace`, `iff.NonVacuity`, `iff.TransferNonVacuity`, `iff.AcceptingFixture` | Proved (PIN-3 `.bin`) | Not ported | Generated concrete proof data and non-vacuity theorems for frozen PIN-3 `ASPIS5FG` fixtures (`5406a314...`, `aae7ac78...`) |
| `iff.Referee.IffProbe`, `iff.Referee.BchDischargeProbe` | Proved (PIN-3) | Not compiled | Blocked in the staged runner because they import `iff.NonVacuity` |
| `Forward`, `Audit` (staged) | Campaign modules | Not ported | Staged from `campaign/` (shadowing `refine/Forward.lean`); failed on PIN-5 fee-check branches inside `PaymentPublic24.validate` |
| `refine/Forward.lean` (unshadowed) | Obsolete R1 wrapper | Not ported | Direct compile failed (`rc=1`, `1.86 s`, `4,595,676 KiB`) because it references pre-PIN-3 `Payment.completeAir` and `Online.accepted`; superseded by `TopForward` and `fwd8.TopForward8` |

## What remains

Four categories of work stay open after this port.

First, the concrete binary fixture modules (`fwd8.Fixture8`, `fwd8.Withdrawal8`, `iff.Pin3Algebra*`, `iff.Pin3MerkleData`, `iff.Pin3ParseNodes`, `iff.Pin3Trace*`, `iff.NonVacuity`, `iff.TransferNonVacuity`, and `iff.AcceptingFixture`) still encode frozen V2-PIN-3 `ASPIS5FG` proofs. Porting them requires regenerating the algebra, Merkle, and trace data from the native V2-PIN-5 `ASPIS5F5` withdrawal (`b48fa299...`) and transfer (`9f67d85f...`) fixtures, after which `iff.Referee.IffProbe` and `iff.Referee.BchDischargeProbe` will compile directly. Second, `campaign/Forward.lean` and `campaign/Audit.lean` need their `PaymentPublic24.validate` case splits updated for the PIN-5 fee-amount and fee-payout-account checks; `refine/Forward.lean` is superseded by `TopForward` and `fwd8.TopForward8`. Third, the three `online_sources.py` generated modules (`OnlineRoots`, `OnlineSlices`, `OnlineReports`) should be emitted directly into the staged workspace rather than represented by re-export shims. Fourth, the verification boundary above the translated verifier remains unchanged: `BCH25_Theorem_4_6 G` is an explicit mathematical hypothesis, `alloc.vec.Vec.try_reserve_exact` and `alloc.collections.TryReserveError` remain opaque boundary axioms (plus `solana_hash.*` in the non-pure wrappers), SBF/LLVM correspondence to the Aeneas translation is unproved, and the Pool program (`5b6689ea`) and multi-submission campaign soundness sit outside `docs/v2-128/refine/`.

## Provenance

Branch `v2-128-refine9`, based on `25d11f06ca776e0b7505abc3a24909da1e567f00`. Verifier pin `AspisV2/Funs.lean` SHA-256 `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d`, verifier ELF `72256713`, Pool ELF `48502802`. Measurements recorded in [refine9-receipts.tsv](refine/refine9-receipts.tsv) were produced with single-file `lean -j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` on `BUILD_USER@BUILD_HOST`. The build-host scratch workspace was removed after exporting receipts.
