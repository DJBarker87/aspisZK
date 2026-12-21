# Funds pass 8 on the frozen V2-PIN-3 Pool and verifier

**Target not yet established.** The V2 objective requires more than 128 bits of classical security without grinding and at most 1,300,000 compute units (CU) for verification and settlement in one Solana transaction after proof staging. In this pass we repaired both defects reported in [REFEREE-FUNDS7.md](REFEREE-FUNDS7.md) against frozen [V2-PIN-3](V2-PIN-3.md) (`AspisV2Pool/Funs.lean` `d9243c1d`, `AspisV2/Funs.lean` `fe9969cc`, Pool ELF `f1eb3289`, verifier ELF `682fb573`) without modifying any Rust source, overlay, toolchain pin, or release manifest, and left `UnsignedCopyTwoCallReadbackProposed24` strictly proposed only. Establishing the full V2 objective on frozen V2-PIN-3 still requires porting the 409-module verifier refinement (`refine/` and `iff/TopIff`) from `d43f8547` to `fe9969cc` on the PIN-3 wire format, proving intermediate physical-state correspondence for primitive writes and transfers, proving the checkpoint decode round trip and rollback history provenance, proving V1 and other-pool frame decomposition and SPL CPI-to-row dispatch binding, discharging the Poseidon2-24 collision premise and SHA-256 birthday scale, and establishing compiled SBF ELF and runtime correspondence.

Throughout this report, quantities are labelled as **measured** (observed directly from compiler, script, or Lean runs on `BUILD_HOST` or locally), **estimated** (derived from rational arithmetic or cost formulas), or **proved** (established by the Lean 4.36.0-rc2 kernel).

## Summary of the pass-8 repairs

### 1. Genuinely initialised `payout250_s0`, whole-structure inhabitation, and two-checkpoint extension

In pass 7, `NarrowSdkPayoutExecution24.hMatchD` pinned the `AS2D` entry state to a zero-byte `payout250_s0`, making `NarrowSdkPayoutExecution24` uninhabited under V1-adopted `sdk : AdoptedV1SdkRows24` because `hLoadD` requires `load_deposit_inputs_24` to decode a 384-byte master account (`Funds7RefProbeMain.probe_narrow_sdk_unsat_empty_s0` in [REFEREE-FUNDS7.md](REFEREE-FUNDS7.md)). In pass 8 we replaced the empty-data genesis state with a genuinely initialised Pool genesis state and proved both live `d9243c1d` decoding and whole-structure inhabitation including a two-checkpoint extension.

First, in the new module [InitState.lean](funds5p/InitState.lean) we proved pure symbolic encode-decode round-trip theorems on frozen `d9243c1d` (standard axioms `[propext, Classical.choice, Quot.sound]` only, zero opaque SDK axioms): `digest24_encode_decode_roundtrip` (40 bytes), `empty_tree_24_valid` (`IncrementalMerkleTree24.empty` and `validate`), `tree24_encode_decode_roundtrip` (848 bytes), `lane24_encode_decode_roundtrip` (928 bytes), `pool_identity_v1_encode_decode_roundtrip` (144 bytes), `verifier_policy_v1_encode_decode_roundtrip` (104 bytes), `master_v1_encode_decode_roundtrip` (384 bytes), `checkpoint24_encode_decode_roundtrip` (200 bytes), `checkpoint24_encode_ne_of_seq_ne`, and `deposit24_ix_1000_live` (building a 64-byte `AS2D` v2 instruction buffer and proving both `classifyPoolMagic = .as2d` and `decode_pair_forest_deposit_w24_instruction`, **proved**). We defined the concrete `AS2I` genesis master (`payout250_init_master`, `payout250_master0_bytes`), post-checkpoint masters (`payout250_master1`, `payout250_master2`), and all eight empty genesis lanes (`payout250_init_lane 0..7`, `payout250_lane0_bytes 0..7`), proved in `payout250_as2i_genesis_lane_images_exact` that frozen `d9243c1d` `pair_forest_w24.genesis_lane_images_24` emits those exact eight 928-byte lane images, and constructed `payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys` holding the 890,880-lamport native vault (`payout250_s0_vault_safe`), the 384-byte master account (`payout250_s0_master_decodes`), all eight 928-byte lane accounts (`payout250_s0_lanes_decode`), a 100 SOL funded depositor (`payout250_s0_depositor_funded`, matching `plan_native_deposit_transfer_from_identity_v1`'s `checked_sub` guard), and zero occupied nullifier markers (`payout250_s0_no_markers`, **proved**).

Second, in [PayoutWitness.lean](funds5p/PayoutWitness.lean) we updated `NarrowSdkPayoutExecution24` to pin `hMatchD` and `hPagePrepCpi` to `V2.Funds5P.InitState.payout250_s0` (with `hKeysDist : Payout250GenesisKeysDistinct`), while preserving all per-call pinned `tx0`–`tx2` fields (`CkCallWriteLinks24`, `CkCallHistory24`, zero target conclusions carried). We proved `payout250_is_native_sol_live` unconditionally from `sdk.pubkeyBytes` and proved `payout250_load_deposit_inputs_24_live` forwards on frozen `d9243c1d`, unfolding `pair_forest_w24.load_deposit_inputs_24` on `payout250_s0` and `payout250_ixD` under `sdk : AdoptedV1SdkRows24` to decode `payout250_init_master` and `payout250_init_lane 0` live (**proved**).

Third, we defined concrete 200-byte checkpoints `payout250_ck0` (`sequence = 0`) and `payout250_ck1` (`sequence = 1`) with live `d9243c1d` round trips (`payout250_ck0_encode_decode`, `payout250_ck1_encode_decode`) and distinct encodings (`payout250_ck0_ne_ck1`, standard axioms only, **proved**). In `payout250_two_checkpoint_state_chain_unconditional` (standard axioms plus `solana_pubkey.Pubkey` only, zero opaque SDK axioms), we explicitly constructed all 13 physical states `s0 → sPagePrep → sDepSettled → s1 → sCkCreated → sCkMid → s2 → sMarkerPrep → sTermSettled → s3 → sCk1Created → sCk1Mid → s4` on 17 pairwise-distinct keys via pure state combinators (`stateAllocPda`, `stateTransfer`, `stateWrite`, `statePageWrite`), proving all five `AtomPoolOwnerWriteRow24` transitions, live `d9243c1d` master, lane, and checkpoint decodes across `s0`–`s4`, `MarkerShape`, `MarkerOccupied24`, the `713,890,880`-lamport post-withdrawal vault balance, and simultaneous `ck0`/`ck1` persistence with `bytesAt s4 (keys 12) ≠ bytesAt s4 (keys 13)` (**proved**). Using a minimal atomic opaque-SDK outcome bundle `Payout250OpaqueSdkRuntime` (carrying zero physical states `s0`–`s4`, zero `AtomPoolOwnerWriteRow24`/`WriteAt`/`PageSteps`/`DepositWrites`/`TracksLanes`/`CkCallWriteLinks24`/`CkCallHistory24`/`MarkerShape`/`DebitSteps`/`TerminalWrites`, and zero `load_deposit_inputs_24` or master/checkpoint codec assumptions), we proved `narrow_sdk_payout_inhabited_with_two_checkpoints`, constructing a complete inhabitant `exec : NarrowSdkPayoutExecution24` on initialised `payout250_s0` together with the two-checkpoint extension `(sCk1Created, sCk1Mid, s4)` on the same runtime (**proved**). Feeding `exec` into `pin3_populated_prepFreeImageRun_250_37` in `pin3_populated_payout_nonvacuous_with_two_checkpoints` yields the non-vacuous 4-transaction `PrepFreeImageRun` (`1000 / 250 / 37`, `890,880` initial vault, `713,890,880` derived post-withdrawal vault floor, non-empty `tx3.roots`, live `d9243c1d` replay rejection) alongside the live two-checkpoint extension (**proved**).

Re-running both the verbatim referee probe (`Funds7RefProbeMain.lean`) and an adapted signature-updated probe (`ProbeEmptyS0Adapted.lean`, which derives `s = Array.to_slice payout250_master0_bytes` of length `384` rather than `0`) on `BUILD_HOST` fails with exit `1` as required (**measured**, table below).

### 2. Reconciling `campaign/Forward.lean` merge drift for verbatim replay at HEAD

Commit `8f8ded32731` updated manifest-pinned [campaign/Forward.lean](campaign/Forward.lean) (`df7dd787539f...`) to target PIN-3 `AspisV2` and `Pin3Wire.swapMagic`, which broke pass-7's clean-room replay at `Forward` on merge commit `acb2d80ccee` ([REFEREE-FUNDS7.md](REFEREE-FUNDS7.md) Defect 2). We inspected the `funds5p` import cone and found that `Forward` was imported only by `funds4/Cost3Soundness24.lean` (unused) and `funds4/AdaptiveCpiBridge24.lean` (legacy PIN-2 verifier bridge), and `funds4/NativePoolHandlers24.lean` imported `AdaptiveCpiBridge24` without using any of its declarations.

Without editing any manifest-pinned file (`campaign/Forward.lean` and `funds4/*.lean` remain untouched in the repository so `build_manifest.py --check` stays unchanged), we updated [funds5p/prepare.py](funds5p/prepare.py) to drop `Forward` from `wire_sources` (leaving 18 PIN-3 wire modules), strip the unused `import Forward` and `import funds4.AdaptiveCpiBridge24` lines from the staged copies of `funds4/NativePoolHandlers24.lean` and `funds4/Cost3Soundness24.lean` (inlining the 4-line `terminalCount24` function), exclude the four legacy PIN-2 verifier-coupled staged modules (`funds4/{AdaptiveCpiBridge24,TheoremA5V2Pin2V4,NonVacuityV4}.lean` and `funds5/Bound.lean`), and stage `funds5p/InitState.lean`. We also removed `import funds4.NonVacuityV4` and its PIN-2 re-export from `PayoutWitness.lean`, importing `funds2.NonVacuity24` directly. All 68 PIN-3 targets now replay verbatim from scratch on `HEAD` with zero stale `d43f8547` dependencies (**measured**).

### 3. Status of `UnsignedCopyTwoCallReadbackProposed24` (`PROPOSED ONLY`)

Per job instructions, [PrepVault.lean](funds5p/PrepVault.lean) is byte-for-byte unchanged (`b41f2d8ea10c...`): `UnsignedCopyTwoCallReadbackParam24` and `UnsignedCopyTwoCallReadbackProposed24` remain strictly **PROPOSED ONLY** and unused by any headline theorem pending the owner decision. The guard probe `ProbeUnsignedReadbackGuards` continues to pass with exit `0` (**measured**).

## Classification of proved statements (`CLOSED` / `REDUCED` / `OPEN`)

| Fact | Status | Scope, proved theorems, and remaining work |
|---|---|---|
| Initialised `payout250_s0` and live `d9243c1d` master/lane/checkpoint/deposit codecs | CLOSED | In [InitState.lean](funds5p/InitState.lean) we proved `master_v1_encode_decode_roundtrip`, `lane24_encode_decode_roundtrip`, `checkpoint24_encode_decode_roundtrip`, `deposit24_ix_1000_live` (standard axioms only), `payout250_as2i_genesis_lane_images_exact`, `payout250_s0_master_decodes`, `payout250_s0_lanes_decode`, `payout250_s0_depositor_funded`, and `payout250_s0_no_markers` (**proved**). |
| Non-vacuity and two-checkpoint inhabitation of `NarrowSdkPayoutExecution24` | CLOSED (relative to atomic opaque SDK outcomes) | `payout250_is_native_sol_live`, `payout250_load_deposit_inputs_24_live`, `payout250_two_checkpoint_state_chain_unconditional`, `narrow_sdk_payout_inhabited_with_two_checkpoints`, and `pin3_populated_payout_nonvacuous_with_two_checkpoints` give an inhabitant of the full structure on initialised `payout250_s0` alongside `ck0`/`ck1` (**proved**). Both `Funds7RefProbeMain` verbatim and `ProbeEmptyS0Adapted` fail with exit `1` (**measured**). Kernel evaluation of opaque `FunsExternal` SDK axioms remains **OPEN**. |
| Verbatim clean-room replay on post-`8f8ded32731` HEAD and wire-audit cleanliness | CLOSED | In `funds5p/prepare.py` we reconciled `campaign/Forward.lean` drift without touching manifest-pinned files; all 68 clean-room targets compile with exit `0`, zero warnings, zero `sorryAx`, and zero swaps, and `Funds8WireAudit` (`allowOpaque := true`, 34 main-env PIN-3 headlines, `54,869` decls) passes `125/125` unrecompiled wire consumers with `0` failures (**measured**). |
| Unsigned `AS2D` readback (`NativeCopy` and `CreditReadback`) | REDUCED (`PROPOSED ONLY`) | `UnsignedCopyTwoCallReadbackProposed24` in [PrepVault.lean](funds5p/PrepVault.lean) remains untouched and proposed only awaiting owner adoption; `ProbeUnsignedReadbackGuards` exits `0` (**measured**). |
| 139-link PIN-3 extraction and conditional funds bound on `PrepFreeImageRun` | CLOSED (model/batch bridge) / REDUCED (Rust-to-AIR link) | In `Pin3Bridge.pin3_conditional_funds_Q96` we proved failure probability `< (661/1000)·2^(-37)` at `Q = 2^96` and `≤ 2^20` events (`37.601650` raw bits, `133.601650` work-normalised bits, **estimated** and **proved** in Lean) using only V1-adopted runtime rows. |
| Intermediate write/transfer physical state links, `PhysicalForestDecodeOpenPremise`, `OtherPoolOrV1FrameOpenPremise`, `SplVaultCustody24` | REDUCED | Unchanged open `funds5` obligations on frozen `d9243c1d`. |
| Equivalence of frozen verifier `AspisV2.verify_unobserved_with_slices` (`fe9969cc`) with 139-link `V2.Campaign.Pin3.accepts` | OPEN | Porting the 409-module `refine/` and `iff/TopIff` refinement from `d43f8547` to `fe9969cc` on the PIN-3 wire format remains open. |
| Manifest indexing of frozen PIN-3 `funds5` / `funds5p` targets | OPEN | `replay/build_manifest.py --check` (`1,495` modules, `300` headlines for `SELECTION-V2.tsv` plus `SELECTION-MODEL4.tsv`) passes unchanged (**measured**). |

## Verification receipts, `#print axioms`, and probes

We ran `bash docs/v2-128/pin_check3.sh .` (`34 passed, 0 failed`, recorded in [pin3.txt](funds5p/pin3.txt), **measured**) and `python3 -B docs/v2-128/replay/build_manifest.py --check` (`OK: SELECTION-MODEL4.tsv matches the PIN-3 model sources` and `OK: SELECTION-V2.tsv matches (1495 compiled modules, 300 headlines)`, **measured**). A nested-comment-stripped lexical scan across all 27 Lean files in `docs/v2-128/funds5/` (`22` files) and `docs/v2-128/funds5p/` (`5` files) returned `0` hits for `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside `#print axioms` commands (**measured**).

In a fresh sibling directory on `BUILD_HOST` from exact committed source revision `40529f15a2c0f365986b1d08712eb17f94b9f94b`, we populated `lib/` strictly with non-target upstream symlinks (`0` of the 68 targets pre-populated), ran the 3-argument `funds5p/prepare.py` verbatim against the frozen V2-PIN-3 Pool and verifier emissions, compiled all 63 main-environment targets, deleted `lib/AspisV2` before `--pin3-cpi` so zero stale `d43f8547` files existed on `LEAN_PATH`, and compiled all 5 `--pin3-cpi` targets, each inside its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup with pinned Lean 4.36.0-rc2 (`-j1 -M7000 -DElab.async=false`, **measured**):

| Target group | Count | Exit | Summed wall (s) | Peak RSS (KiB) | Swaps | `#print axioms` reports | Source revision |
|---|---:|---:|---:|---:|---:|---:|---|
| PIN-3 wire-format modules (`P5.Grammar`–`model.Bridge.Batch`, excl. `Forward`) | 18 | `0` | `145.92` | `4,987,424` (`Transfer3`) | `0` | `118` (`113` + `5` zero-axiom) | `40529f15` (clean-room) |
| Ported frozen-PIN-3 Pool (`d9243c1d`) and `funds2`–`funds5` modules | 41 | `0` | `243.39` | `5,413,580` (`funds3.Poseidon24Match`) | `0` | `180` (`179` + `1` zero-axiom) | `40529f15` (clean-room) |
| Frozen PIN-3 `AspisV2` verifier modules (`fe9969cc`, `--pin3-cpi`) | 4 | `0` | `78.34` | `4,278,236` (`AspisV2.Funs`) | `0` | `0` | `40529f15` (clean-room) |
| Repaired `funds5p` modules (`PrepVault`, `Pin3Bridge`, `InitState`, `PayoutWitness`, `Pin3VerifierCpi`) | 5 | `0` | `209.30` | `5,541,572` (`funds5p.InitState`) | `0` | `64` (`63` + `1` zero-axiom) | `40529f15` (clean-room) |
| **Total (68 clean-room targets)** | **68** | **`0`** | **`676.95`** | **`5,541,572`** | **`0`** | **`362`** (`355` + `7` zero-axiom) | `0` `sorryAx` |

Per-target receipts for all 68 clean-room targets appear in [runs.tsv](funds5p/runs.tsv) (`funds5p.PrepVault`: `26.66 s`, `4,982,016 KiB`, `b41f2d8e`; `funds5p.Pin3Bridge`: `3.36 s`, `4,794,108 KiB`, `7cb57168`; `funds5p.InitState`: `153.46 s`, `5,541,572 KiB`, `0652bf63`; `funds5p.PayoutWitness`: `22.80 s`, `5,154,536 KiB`, `067b9225`; `funds5p.Pin3VerifierCpi`: `3.02 s`, `2,836,524 KiB`, `465cd9af`), all `362` `#print axioms` reports (`0` `sorryAx`, `0` stale `d43f8547` `AspisV2.*` axioms in `PrepVault`, `Pin3Bridge`, `InitState`, and `PayoutWitness`) appear in [axioms.txt](funds5p/axioms.txt), and all 41 clean V2-PIN-3 declarations (`34` main-environment and `7` `pin3-cpi`) appear in [HEADLINES-PIN3.tsv](funds5p/HEADLINES-PIN3.tsv).

All eight standalone referee probes and kernel wire checks ran directly against the clean-room `funds8-clean-20261221` build (using its freshly compiled PIN-3 `AspisV2.TypesExternal` with zero stale `d43f8547` files on `LEAN_PATH`) inside individual `6G/8G` zero-swap cgroups (**measured**):

| Probe / audit | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Observed outcome |
|---|---:|---:|---:|---:|---|
| `Funds7RefProbeMain` (verbatim) | `1` (expected) | `1.93` | `4,742,224` | `0` | Rejected (`NarrowSdkPayoutExecution24` now takes initialised `depositorKey`/`laneKeys`, empty `s0` gone). |
| `ProbeEmptyS0Adapted` (updated signature) | `1` (expected) | `2.76` | `4,754,160` | `0` | Rejected at `hSB2 : s = payout250_master0_bytes.to_slice` (`384 = 0` is unprovable). |
| `ProbeCkHistoryExact` (verbatim) | `1` (expected) | `2.78` | `4,744,220` | `0` | Rejected (per-call `CkCallHistory24` preserved). |
| `ProbeCkLinksExact` (verbatim) | `1` (expected) | `1.77` | `4,739,508` | `0` | Rejected (per-call `CkCallWriteLinks24` preserved). |
| `ProbeLegacyExcluded` (verbatim) | `1` (expected) | `1.62` | `4,682,088` | `0` | `Unknown identifier V2.Funds5P.prepFree_conditional_funds_Q96`. |
| `ProbeUnsignedReadbackGuards` | `0` | `1.81` | `4,693,700` | `0` | Guarded `UnsignedCopyTwoCallReadbackParam24` intact (`[propext, Classical.choice, Quot.sound, Pubkey, Rc, RefCell]`, `0` `sorryAx`). |
| `Funds8WireAudit` (`allowOpaque := true`, 34 headlines) | `0` | `8.59` | `4,856,612` | `0` | `CLOSURE=54869`, `UNRECOMPILED_WIRE_CONSUMERS=125`, `CHECKED=125`, `FAILURES=0`. |
| `Funds7RefProbeCpi` (`--pin3-cpi`, verbatim) | `0` | `1.12` | `2,745,376` | `0` | `probe_cpi_d1_and_stale` verified (`[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`). |

The signed LiteSVM lifecycle measurements on frozen ELFs `f1eb3289` and `682fb573` remain unchanged in [payout.json](funds5p/payout.json) (SHA-256 `b4262ca5d7b8a278f6dbb5f8f136b4b428364a6b7874235d527b19f0fee09029`, peak `1,277,726` CU on `SPL-withdrawal-fee37`, `22,274` CU headroom below `1,300,000`, `replay_unchanged = true`, **measured**), because no Rust source, overlay, or ELF changed in this pass.

## Clean-room replay

To replay all 68 PIN-3 targets verbatim from `HEAD` in a clean sibling workspace `WORK` on `BUILD_HOST` with `RAW_POOL`, `RAW_VERIFIER`, `AENEAS_LEAN`, `LEAN_BIN`, `FUNDS_DEPS`, and `BRIDGE_DEPS` set:

```bash
P="$PWD/docs/v2-128/funds5p"
python3 -B "$P/prepare.py" "$RAW_POOL" "$WORK/src" "$RAW_VERIFIER"
cd "$WORK"
mkdir -p lib
# Symlink non-target upstream siblings (.olean + .olean.server/.olean.private sidecars)
# from BRIDGE_DEPS, leaving all 68 targets and all legacy PIN-2 funds4/5/Forward modules absent:
python3 - "$P/runs.tsv" "$BRIDGE_DEPS" "$WORK/lib" <<'PY'
import csv, os, pathlib, sys
targets = {r["target"] for r in csv.DictReader(open(sys.argv[1]), delimiter="\t")}
targets.update({
    "Forward", "funds4.AdaptiveCpiBridge24", "funds4.TheoremA5V2Pin2V4",
    "funds4.NonVacuityV4", "funds5.Bound",
})
src_root, dst_root = pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
for p in sorted(src_root.rglob("*.olean*")):
    rel = p.relative_to(src_root)
    mod = str(rel).split(".olean", 1)[0].replace(os.sep, ".")
    if mod in targets or mod.startswith(("AspisV2Pool.", "funds2.", "funds3.", "funds4.", "funds5.", "funds5p.")):
        continue
    dst = dst_root / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    if not dst.exists():
        os.symlink(p, dst)
PY
# Compile the 18 PIN-3 wire modules, 41 Pool+funds2..5 modules, and 4 funds5p main modules:
BRIDGE_DEPS="$WORK/lib" bash "$P/check.sh" \
  $(awk -F'\t' 'NR>1 && $1 !~ /^AspisV2\./ && $1 != "funds5p.Pin3VerifierCpi" {print $1}' "$P/runs.tsv")
# Remove lib/AspisV2 before --pin3-cpi so zero stale d43f8547 files remain on LEAN_PATH:
rm -rf "$WORK/lib/AspisV2"
# Compile the 5 isolated pin3-cpi targets:
bash "$P/check.sh" --pin3-cpi AspisV2.TypesExternal AspisV2.Types AspisV2.FunsExternal \
  AspisV2.Funs funds5p.Pin3VerifierCpi
```

### Where this comes from

Produced on branch `v2-128-funds8` at proof revision `40529f15a2c0f365986b1d08712eb17f94b9f94b` from [funds5p/prepare.py](funds5p/prepare.py), [funds5p/check.sh](funds5p/check.sh), [funds5p/PrepVault.lean](funds5p/PrepVault.lean), [funds5p/Pin3Bridge.lean](funds5p/Pin3Bridge.lean), [funds5p/InitState.lean](funds5p/InitState.lean), [funds5p/PayoutWitness.lean](funds5p/PayoutWitness.lean), and [funds5p/Pin3VerifierCpi.lean](funds5p/Pin3VerifierCpi.lean), with full receipts in [funds5p/runs.tsv](funds5p/runs.tsv), [funds5p/axioms.txt](funds5p/axioms.txt), [funds5p/HEADLINES-PIN3.tsv](funds5p/HEADLINES-PIN3.tsv), and [funds5p/pin3.txt](funds5p/pin3.txt) against frozen [V2-PIN-3.md](V2-PIN-3.md) and [REFEREE-FUNDS7.md](REFEREE-FUNDS7.md).
