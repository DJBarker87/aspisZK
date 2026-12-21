# Funds pass 7 on the frozen V2-PIN-3 Pool and verifier

**Target not yet established.** The V2 objective requires more than 128 bits of classical security without grinding and at most 1,300,000 compute units (CU) for verification and settlement in one Solana transaction after proof staging. In this pass we repaired all three scope items identified in [REFEREE-FUNDS6.md](REFEREE-FUNDS6.md) against frozen [V2-PIN-3](V2-PIN-3.md) (`AspisV2Pool/Funs.lean` `d9243c1d`, `AspisV2/Funs.lean` `fe9969cc`, Pool ELF `f1eb3289`, verifier ELF `682fb573`) without modifying any Rust source, overlay, toolchain pin, or release manifest. Establishing the full V2 objective on frozen V2-PIN-3 still requires porting the 409-module verifier refinement (`refine/` and `iff/TopIff`) from `d43f8547` to `fe9969cc` with the PIN-3 wire format, proving intermediate physical-state correspondence for primitive writes and transfers, proving the checkpoint decode round trip and rollback history provenance, proving V1 and other-pool frame decomposition and SPL CPI-to-row dispatch binding, discharging the Poseidon2-24 collision premise and SHA-256 birthday scale, and establishing compiled SBF ELF and runtime correspondence.

Throughout this report, quantities are labelled as **measured** (observed from compiler, script, or Lean runs on `BUILD_HOST` or locally), **estimated** (derived from rational arithmetic or cost formulas), or **proved** (verified by the Lean 4.36.0-rc2 kernel).

## Summary of the three pass-7 repairs

### 1. Per-call `NarrowSdkPayoutExecution24` and two-checkpoint satisfiability

In pass 6, `NarrowSdkPayoutExecution24` in [PayoutWitness.lean](funds5p/PayoutWitness.lean) carried universally quantified fields `hCkLinks` and `hCkHistory` over arbitrary succeeding `write_checkpoint_accounts_24` calls, which made the structure uninhabited on any multi-checkpoint runtime (as verified by `probe_narrow_sdk_hCkHistory_unsat_two_checkpoints` and `probe_narrow_sdk_hCkLinks_unsat_two_encodings` in [REFEREE-FUNDS6.md](REFEREE-FUNDS6.md)). In pass 7 we eliminated every over-quantified field in `NarrowSdkPayoutExecution24` (lines 461–628) and corrected the docstring typo at line 31 (`NarrowSdkPayoutInputs24` to `NarrowSdkPayoutExecution24`).

First, in [PrepVault.lean](funds5p/PrepVault.lean) we proved three deterministic per-call root builders on frozen `d9243c1d`: `deposit_calls_exact` and `prepFree_deposit_root_exact` (lines 1285–1397), `checkpoint_calls_exact` and `prepFree_checkpoint_root_exact` (lines 1399–1589), and `TerminalVerifierCpiReturn24`, `terminalVerifierCpiReturn24_unique`, `terminal_calls_exact`, and `prepFree_terminal_root_exact` (lines 1591–1907). Each builder extracts the exact `AccountInfo` handles, encoded byte buffers, and return-data artefacts produced by that single `AS2D`, `AS2C`, or `ASQ2` call rather than quantifying universally over all possible call parameters.

Second, in [PayoutWitness.lean](funds5p/PayoutWitness.lean) we defined per-call predicates `CkCallWriteLinks24` (lines 432–439) and `CkCallHistory24` (lines 441–446) tied explicitly to one call's `(c, m, len, ckBytes, img)` and resulting physical state, and restated `NarrowSdkPayoutExecution24` so that `tx0` (`AS2D`), `tx1` (`AS2C`), and `tx2` (`ASQ2`) each pin their exact instruction artefacts (`hDepLinks`, `hCkLinks`, `hCkHistory`, and `hTermLinks`) with zero universal quantifiers over arbitrary `write_checkpoint_accounts_24` calls, arbitrary checkpoints, arbitrary deposit plans or modes, or arbitrary `Preparation` values. We updated `pin3_populated_prepFreeImageRun_250_37` (lines 662–979) to derive `wAs2d`, `wAs2c`, `wAsq2`, `images : ImageTrace`, the `713,890,880`-lamport vault lower bound, non-empty `tx3.roots`, and live replay rejection on frozen `d9243c1d` `prepare_marker_account_24` through `prepFree_*_root_exact` (**proved**).

Third, we proved four multi-checkpoint satisfiability theorems in [PayoutWitness.lean](funds5p/PayoutWitness.lean): `ckCall_sat_single` (line 1002), `narrow_sdk_ck_per_call_sat_two_checkpoints` (line 1070), `narrow_sdk_ck_per_call_sat_two_checkpoints_concrete` (line 1097, constructing two distinct 200-byte checkpoint encodings differing at byte 0 and proving that both succeed under the same `write_checkpoint_accounts_24` function while satisfying `CkCallWriteLinks24` and `CkCallHistory24`), and `narrow_sdk_payout_coexists_with_second_checkpoint` (line 1128, proving that any `NarrowSdkPayoutExecution24` instance coexists consistently with an arbitrary second distinct succeeding `write_checkpoint_accounts_24` call on another 200-byte encoding, **proved**). Finally, we re-ran both exact negative probes from [REFEREE-FUNDS6.md](REFEREE-FUNDS6.md) verbatim against the repaired module on `BUILD_HOST` (`ProbeCkHistoryExact` and `ProbeCkLinksExact`); both now fail with exit `1` as required (**measured**, table below).

### 2. Guarded, `AS2D`-scoped `UnsignedCopyTwoCallReadbackParam24` (`PROPOSED ONLY`)

In [PrepVault.lean](funds5p/PrepVault.lean) (lines 2091–2715) we kept the unsigned readback row strictly **PROPOSED ONLY** (not adopted, and unused by any headline theorem) while embedding both Agave 4.2.1 soundness guards directly inside the predicate, matching the self-contained convention of V1's adopted `UnsignedCopyTwoVaultReadback` (`proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:215-263`).

Specifically, we defined `SliceDistinctKeys24` (lines 2091–2099, requiring pairwise-distinct account keys across `infos`, which guarantees that index `j` is the unique first match looked up by `account_info_keys.iter().position(...)` in `solana-program-runtime-4.2.1/src/cpi.rs:1020-1021`), `InstructionAccountWritable24` (lines 2101–2107, requiring an `AccountMeta` entry in `ix.accounts` with matching `pubkey` and `is_writable = true`, matching `cpi.rs:1078-1083`), and `As2dSettleDepositCallSite24` (lines 2109–2145, scoping the proposed row to `AS2D` `pair_forest_w24.settle_deposit_transfer_24` call sites where `infos` comes from either frozen `exact_native_deposit_transfer_account_infos_v1` at `j = 1` or frozen `exact_transfer_account_infos_v1` at `j = 2`). We embedded both `SliceDistinctKeys24 infos` and `InstructionAccountWritable24 ix ai` inside `UnsignedCopyTwoCallReadbackParam24` (lines 2147–2161) and scoped `UnsignedCopyTwoCallReadbackProposed24` (lines 2163–2169) to `As2dSettleDepositCallSite24`.

On frozen `d9243c1d` we proved `exact_native_deposit_transfer_distinct_keys` (line 2296, unfolding `vault.rs:843-861` / `AspisV2Pool/Funs.lean` line 21009) and `exact_transfer_account_infos_distinct_keys` (line 2351, unfolding `vault.rs:244-273` / `AspisV2Pool/Funs.lean` line 21590), showing that both `AS2D` account-slice builders already establish `SliceDistinctKeys24` unconditionally under `PoolPubkeyEqRow` (**proved**). We retained and re-proved all satisfiability and refutability witnesses against the guarded predicate: `unsignedCopyTwoCallReadbackParam24_sat_single` (line 2448), `unsignedCopyTwoCallReadbackParam24_sat_two_deposits` (line 2477), `unsignedCopyTwoCallReadbackParam24_sat_transition_two_deposits` (line 2519), `unsignedCopyTwoCallReadbackParam24_sat_same_ix_distinct_infos` (line 2575, covering two identical-amount deposits whose `AccountInfo` slices differ), and `unsignedCopyTwoCallReadbackParam24_refutable` (line 2616, **proved**). Both `nativeCopy_of_proposed_unsigned_readback` (line 2634) and `creditReadback_of_proposed_unsigned_readback` (line 2681) now derive `SliceDistinctKeys24` from the frozen Pool builders and consume the guarded `AS2D`-scoped row (**proved**).

### 3. Exclusion of legacy `prepFree_conditional_funds_Q96` from the PIN-3 headline set

Legacy `V2.Funds5P.prepFree_conditional_funds_Q96` routed through `funds5.Bound` and the unported PIN-2 `refine/` and `iff/TopIff` modules, causing 28 kernel-check failures among 905 unrecompiled wire consumers inside the PIN-3 wire workspace ([REFEREE-FUNDS6.md](REFEREE-FUNDS6.md)). In pass 7 we removed `import funds5.Bound` and deleted `prepFree_conditional_funds_Q96` from [PrepVault.lean](funds5p/PrepVault.lean), documenting it strictly as superseded PIN-2 evidence until `refine/` is ported to `fe9969cc`. In [Pin3Bridge.lean](funds5p/Pin3Bridge.lean) we replaced the imported `terminalCount24` alias with a local definition `pin3TerminalCount24` (line 481) so `Pin3Bridge` has zero PIN-2 `refine/` open namespaces.

We verified that `prepFree_conditional_funds_Q96` is absent from [replay/HEADLINES.tsv](replay/HEADLINES.tsv), [replay/SELECTION-V2.tsv](replay/SELECTION-V2.tsv), and [replay/SELECTION-MODEL4.tsv](replay/SELECTION-MODEL4.tsv), added [HEADLINES-PIN3.tsv](funds5p/HEADLINES-PIN3.tsv) listing the 32 clean V2-PIN-3 `funds5p` headlines and witnesses (with `prepFree_conditional_funds_Q96` excluded), and dropped `funds5.Bound` from the PIN-3 target list in [runs.tsv](funds5p/runs.tsv) (`71` targets total). On `BUILD_HOST`, the negative probe `ProbeLegacyExcluded` (`#check V2.Funds5P.prepFree_conditional_funds_Q96`) failed as expected with `Unknown identifier` (exit `1`), and an opaque-proof kernel wire audit (`Funds7WireAudit`, `allowOpaque := true`) over the `53,560`-declaration transitive closure of all 18 PIN-3 main-environment headlines and witnesses passed `125/125` unrecompiled wire-module consumers with `0` failures (**measured**).

## Classification of proved statements (`CLOSED` / `REDUCED` / `OPEN`)

The table below records the post-pass-7 status against frozen V2-PIN-3 (`d9243c1d` and `fe9969cc`). `CLOSED` indicates a proved implication from the stated inputs and adopted V1 runtime rows; `REDUCED` identifies explicit remaining premises or proposed runtime facts; `OPEN` marks obligations with no Lean derivation from the frozen translations.

| Fact | Status | Scope, proved theorems, and remaining work |
|---|---|---|
| Per-call `NarrowSdkPayoutExecution24` and multi-checkpoint satisfiability | CLOSED | `CkCallWriteLinks24`, `CkCallHistory24`, and `prepFree_*_root_exact` pin every `tx0`–`tx2` artefact per call. `ckCall_sat_single`, `narrow_sdk_ck_per_call_sat_two_checkpoints`, `_concrete`, and `narrow_sdk_payout_coexists_with_second_checkpoint` establish two-checkpoint satisfiability (**proved**); re-running `ProbeCkHistoryExact` and `ProbeCkLinksExact` fails with exit `1` (**measured**). |
| PIN-3 headline cone free of unported PIN-2 `refine/` wire failures | CLOSED | `funds5.Bound` and legacy `prepFree_conditional_funds_Q96` removed from `PrepVault.lean` and `runs.tsv` (`71` PIN-3 targets), excluded from [HEADLINES-PIN3.tsv](funds5p/HEADLINES-PIN3.tsv), absent from `replay/{HEADLINES,SELECTION-V2,SELECTION-MODEL4}.tsv`, rejected by `ProbeLegacyExcluded` (exit `1`), and verified by `Funds7WireAudit` (`53,560` decls, `125/125` wire consumers passed, `0` failures, **measured**). |
| PIN-3 wire format, bound `RecordedPin3Asq2CpiRecord24.hPoolRet`, 10 D1 constants, adapter bindings, `StaleDepositLeafIndex`, `hPagePrepVaultSame`, `hMarkerPrepVaultSame` | CLOSED | Preserved unchanged from pass 6 across [Pin3Bridge.lean](funds5p/Pin3Bridge.lean), [Pin3VerifierCpi.lean](funds5p/Pin3VerifierCpi.lean), and [PrepVault.lean](funds5p/PrepVault.lean) with zero `d43f8547` axioms in Pool/bridge modules (**proved**). |
| Unsigned `AS2D` readback (`NativeCopy` and `CreditReadback`) | REDUCED | Guarded `UnsignedCopyTwoCallReadbackParam24` / `UnsignedCopyTwoCallReadbackProposed24` (**PROPOSED ONLY**, not adopted, unused by any headline) embeds `SliceDistinctKeys24` and `InstructionAccountWritable24`, scopes to `As2dSettleDepositCallSite24`, proves distinct keys on frozen `d9243c1d` (`exact_native_deposit_transfer_distinct_keys`, `exact_transfer_account_infos_distinct_keys`), and retains four satisfiability witnesses plus refutability (**proved**). |
| 139-link PIN-3 extraction and conditional funds bound on `PrepFreeImageRun` | CLOSED (model/batch bridge) / REDUCED (Rust-to-AIR link) | `Pin3Bridge.pin3_conditional_funds_Q96` proves failure probability `< (661/1000)·2^(-37)` at `Q = 2^96` and `≤ 2^20` events (raw/work-normalised bits `37.601650` / `133.601650`, **estimated** from exact rational arithmetic and **proved** in Lean) using only V1-adopted runtime rows. |
| Formal non-empty payout witness (`250 + 37` SOL) | CLOSED (pure forest & base-unit arithmetic) / REDUCED (opaque SDK execution) | `pin3_payout_base_units_live`, `payout250_spend_relation_proved`, and `payout250_valid_forest_trace` are unconditional (standard axioms only); `pin3_populated_prepFreeImageRun_250_37` derives `s0`, `wAs2d`, `wAs2c`, `wAsq2`, `images : ImageTrace`, `713,890,880 ≤ sAfter`, non-empty `tx3.roots`, and live replay rejection from per-call `NarrowSdkPayoutExecution24` (**proved**). Unconditional kernel evaluation of opaque `FunsExternal` SDK axioms remains **OPEN**. |
| Intermediate write/transfer physical state links, `PhysicalForestDecodeOpenPremise`, `OtherPoolOrV1FrameOpenPremise`, `SplVaultCustody24` | REDUCED | Unchanged open `funds5` obligations on frozen `d9243c1d`. |
| Equivalence of frozen verifier `AspisV2.verify_unobserved_with_slices` (`fe9969cc`) with 139-link `V2.Campaign.Pin3.accepts` | OPEN | Porting the 409-module `refine/` and `iff/TopIff` refinement from `d43f8547` to `fe9969cc` with the PIN-3 wire format remains open. |
| Manifest indexing of frozen PIN-3 `funds5` / `funds5p` targets | OPEN | `replay/build_manifest.py --check` (`1,494` modules, `300` headlines for `SELECTION-V2.tsv` plus `SELECTION-MODEL4.tsv`) passes unchanged (**measured**); extending the release manifest schema requires a separate lead pin decision. |

## Verification receipts, `#print axioms`, and probes

Before and after the edits we ran `bash docs/v2-128/pin_check3.sh .` (`34 passed, 0 failed`, recorded in [pin3.txt](funds5p/pin3.txt), **measured**) and `python3 -B docs/v2-128/replay/build_manifest.py --check` (`OK: SELECTION-MODEL4.tsv matches the PIN-3 model sources` and `OK: SELECTION-V2.tsv matches (1494 compiled modules, 300 headlines)`, **measured**). A nested-comment-stripped lexical scan across all four Lean files in `docs/v2-128/funds5p/` found zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside `#print axioms` commands (**measured**).

In a fresh sibling workspace on `BUILD_HOST` at proof revision `5b81966f31b050464119931af2f9b17e7f72fd0c`, we ran the 3-argument `funds5p/prepare.py` verbatim against the frozen PIN-3 Pool and verifier emissions. All `67` unchanged upstream staged sources (19 PIN-3 wire modules, 44 Pool and `funds2`–`funds5` modules excluding `funds5.Bound`, and 4 `pin3-cpi` `AspisV2` verifier modules) matched their pass-6 clean-room SHA-256 digests byte-for-byte (`67/67`), so we reused their pinned `.olean` cache per `AGENTS.md` rule 6 and compiled all `4` `funds5p` modules (`PrepVault`, `Pin3Bridge`, `PayoutWitness`, and isolated `Pin3VerifierCpi` with zero stale `d43f8547` on `LEAN_PATH`) freshly inside individual `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups with pinned Lean 4.36.0-rc2 (`-j1 -M7000 -DElab.async=false`, **measured**):

| Target group | Count | Exit | Summed wall (s) | Peak RSS (KiB) | Swaps | `#print axioms` reports | Source revision |
|---|---:|---:|---:|---:|---:|---:|---|
| PIN-3 wire-format modules (`P5.Grammar`–`model.Bridge.Batch`) | 19 | `0` | `163.95` | `4,985,104` (`Transfer3`) | `0` | `119` (`114` + `5` zero-axiom) | `1a03e7f9` (SHA-verified unchanged) |
| Ported frozen-PIN-3 Pool (`d9243c1d`) and `funds2`–`funds5` modules (excl. `funds5.Bound`) | 44 | `0` | `303.55` | `5,410,324` (`funds3.Poseidon24Match`) | `0` | `201` (`200` + `1` zero-axiom) | `1a03e7f9` (SHA-verified unchanged) |
| Frozen PIN-3 `AspisV2` verifier modules (`fe9969cc`, `pin3-cpi`) | 4 | `0` | `93.79` | `4,252,668` (`AspisV2.Funs`) | `0` | `0` | `1a03e7f9` (SHA-verified unchanged) |
| Repaired `funds5p` modules (`PrepVault`, `Pin3Bridge`, `PayoutWitness`, `Pin3VerifierCpi`) | 4 | `0` | `55.54` | `4,981,848` (`funds5p.PrepVault`) | `0` | `45` (`44` + `1` zero-axiom) | `5b81966f` (freshly compiled) |
| **Total (71 PIN-3 targets)** | **71** | **`0`** | **`616.83`** | **`5,410,324`** | **`0`** | **`365`** (`358` + `7` zero-axiom) | `0` `sorryAx` |

Per-target receipts for all 71 targets appear in [runs.tsv](funds5p/runs.tsv) (`funds5p.PrepVault`: `31.81 s`, `4,981,848 KiB`, `b41f2d8e`; `funds5p.Pin3Bridge`: `3.79 s`, `4,790,492 KiB`, `7cb57168`; `funds5p.PayoutWitness`: `15.89 s`, `4,880,592 KiB`, `11cd658b`; `funds5p.Pin3VerifierCpi`: `4.05 s`, `2,825,336 KiB`, `465cd9af`), and all `365` `#print axioms` reports (`0` `sorryAx`, `0` stale `d43f8547` `AspisV2.*` axioms in `PrepVault`, `Pin3Bridge`, and `PayoutWitness`) appear in [axioms.txt](funds5p/axioms.txt). The standalone probes and opaque-proof kernel wire audit ran in the same `6G/8G` zero-swap cgroups at revision `5b81966f` (**measured**):

| Probe / audit | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Observed outcome |
|---|---:|---:|---:|---:|---|
| `ProbeCkHistoryExact` (`probe_narrow_sdk_hCkHistory_unsat_two_checkpoints`) | `1` (expected) | `3.08` | `4,743,836` | `0` | Rejected with `Application type mismatch` on `exec.hCkHistory ck1` / `ck2` (per-call type requires `AccountInfo`, not arbitrary `Array U8 200#usize`). |
| `ProbeCkLinksExact` (`probe_narrow_sdk_hCkLinks_unsat_two_encodings`) | `1` (expected) | `2.09` | `4,728,672` | `0` | Rejected with `Function expected at exec.hCkLinks` (per-call conjunction is no longer universally quantified). |
| `ProbeLegacyExcluded` (`#check V2.Funds5P.prepFree_conditional_funds_Q96`) | `1` (expected) | `1.99` | `4,718,292` | `0` | Rejected with `Unknown identifier V2.Funds5P.prepFree_conditional_funds_Q96`. |
| `Funds7WireAudit` (`allowOpaque := true`, 18 PIN-3 headlines/witnesses) | `0` | `8.95` | `4,842,472` | `0` | `CLOSURE=53560`, `UNRECOMPILED_WIRE_CONSUMERS=125`, `CHECKED=125`, `FAILURES=0`. |

The signed LiteSVM lifecycle measurements on frozen ELFs `f1eb3289` and `682fb573` remain unchanged in [payout.json](funds5p/payout.json) (SHA-256 `b4262ca5d7b8a278f6dbb5f8f136b4b428364a6b7874235d527b19f0fee09029`, peak `1,277,726` CU on `SPL-withdrawal-fee37`, `22,274` CU headroom below `1,300,000`, `replay_unchanged = true`, **measured**), because no Rust source, overlay, or ELF changed in this pass.

## Clean-room replay

To replay all 71 PIN-3 targets from scratch in a clean sibling workspace `WORK` on `BUILD_HOST` with `RAW_POOL`, `RAW_VERIFIER`, `AENEAS_LEAN`, `LEAN_BIN`, `FUNDS_DEPS`, and `BRIDGE_DEPS` set, populate non-target sibling `.olean` files (and their `.olean.server` and `.olean.private` sidecars) for namespaces shared with `BRIDGE_DEPS` (`P5`, `P9`, `Cost2`, `Cost3`, `fwd8`, `Priv`, `model`) before invoking `check.sh`, because Lean 4 resolves a package namespace to the first matching directory on `LEAN_PATH`:

```bash
P="$PWD/docs/v2-128/funds5p"
python3 -B "$P/prepare.py" "$RAW_POOL" "$WORK/src" "$RAW_VERIFIER"
cd "$WORK"
mkdir -p lib
# Symlink non-target upstream siblings (.olean + .olean.server/.olean.private sidecars)
# for namespaces shared with BRIDGE_DEPS, leaving all 71 targets absent from lib/:
python3 - "$P/runs.tsv" "$BRIDGE_DEPS" "$WORK/lib" <<'PY'
import csv, os, pathlib, sys
targets = {r["target"] for r in csv.DictReader(open(sys.argv[1]), delimiter="\t")}
src_root, dst_root = pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
for ns in ("P5", "P9", "Cost2", "Cost3", "fwd8", "Priv", "model"):
    ns_dir = src_root / ns
    if not ns_dir.is_dir():
        continue
    for p in ns_dir.rglob("*.olean*"):
        rel = p.relative_to(src_root)
        mod = str(rel).split(".olean", 1)[0].replace(os.sep, ".")
        if mod in targets:
            continue
        dst = dst_root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        if not dst.exists():
            os.symlink(p, dst)
PY
# Compile the 19 PIN-3 wire modules, 44 Pool+funds2..5 modules, and 3 funds5p main modules:
bash "$P/check.sh" $(awk -F'\t' 'NR>1 && $1 !~ /^AspisV2\./ && $1 != "funds5p.Pin3VerifierCpi" {print $1}' "$P/runs.tsv")
# Compile the 5 isolated pin3-cpi targets (zero stale d43f8547 verifier on LEAN_PATH):
bash "$P/check.sh" --pin3-cpi AspisV2.TypesExternal AspisV2.Types AspisV2.FunsExternal \
  AspisV2.Funs funds5p.Pin3VerifierCpi
```

### Where this comes from

Produced on branch `v2-128-funds7` at proof revision `5b81966f31b050464119931af2f9b17e7f72fd0c` from [funds5p/prepare.py](funds5p/prepare.py), [funds5p/check.sh](funds5p/check.sh), [funds5p/PrepVault.lean](funds5p/PrepVault.lean), [funds5p/Pin3Bridge.lean](funds5p/Pin3Bridge.lean), [funds5p/Pin3VerifierCpi.lean](funds5p/Pin3VerifierCpi.lean), and [funds5p/PayoutWitness.lean](funds5p/PayoutWitness.lean), with full receipts in [funds5p/runs.tsv](funds5p/runs.tsv), [funds5p/axioms.txt](funds5p/axioms.txt), [funds5p/HEADLINES-PIN3.tsv](funds5p/HEADLINES-PIN3.tsv), and [funds5p/pin3.txt](funds5p/pin3.txt) against frozen [V2-PIN-3.md](V2-PIN-3.md) and [REFEREE-FUNDS6.md](REFEREE-FUNDS6.md).
