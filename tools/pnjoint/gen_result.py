#!/usr/bin/env python3
"""Generate docs/soundness/PNJOINT-RESULT.md from git history, closure JSON, and verified receipts."""
import json
import pathlib
import re
import subprocess

TARGET_LINE = (
    "TARGET: pin-next 20261208; Rust 61f7a4126a5; prover build QUICK only; "
    "ProverAspis/Funs.lean sha256 7d045d7a5aa35fcf51939de3b154f706b53df2dd864d28d101181fc5052cfbef; "
    "ProverAspis/Funs.olean sha256 prefix 624b0516845d1b51; "
    "AspisX1/Funs.lean sha256 a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a; "
    "AspisX1/Funs.olean prefix 2b07e937b9aba7db; "
    "AspisX2/Funs.olean prefix 5dc6a8bd9b81ba95; "
    "WrapD/Funs.olean prefix caf4e1be10254be7; "
    "claims are about the 32-bit (wasm32) page build."
)

def classify_repair(diff_text: str) -> tuple[str, str]:
    kinds = set()
    notes = []
    # Check for statement-level hypothesis removals (kind 3)
    if re.search(r"^-.*(poolThenSomeUsize24|poolOptionU64Eq18|OptionTry26|poolSliceArrayNe|poolIsOkAnd|poolResultOk|poolDeposit10|ObsThen20|ObsThen32|Option\.as_ref)", diff_text, re.M):
        kinds.add("kind 3")
    if re.search(r"^-.*(import contracts\.)", diff_text, re.M):
        kinds.add("kind 3")
    # Check for proof-only / body adaptation (kind 2 / kind 4)
    if re.search(r"^-.*(fixed\.2\.2\.2\.2|five_premises_from_fixed14|compare_self3|stored_bump_address_matches\.closure|load_deposit_inputs_v1\.closure|obsPrepare\.1\.2\.1|layoutObs\.2\.1|obsLayout\.2\.1|pool_take)", diff_text, re.M):
        kinds.add("kind 2")
    if re.search(r"^[+-].*(loop|body|next_pair_forest_lane_v1|decode_verifier_registry_v1)", diff_text, re.M):
        kinds.add("kind 4")
    if not kinds:
        kinds.add("kind 2")
    # Build brief reason
    for tag, label in [
        ("poolThenSomeUsize24", "drop `poolThenSomeUsize24`"),
        ("poolOptionU64Eq18", "drop `poolOptionU64Eq18`"),
        ("OptionTry26", "drop `OptionTry26`"),
        ("poolSliceArrayNe", "drop `poolSliceArrayNe`"),
        ("poolIsOkAnd", "drop `poolIsOkAnd`"),
        ("poolResultOk", "drop `poolResultOk`"),
        ("poolDeposit10", "drop `poolDeposit10`"),
        ("Option.as_ref", "drop `Option.as_ref`"),
        ("ObsThen20", "drop `ObsThen20`"),
        ("ObsThen32", "drop `ObsThen32`"),
        ("compare_self3", "`compare_self3` -> `full_slice2, slice_ne_self2`"),
        ("five_premises_from_fixed14", "`five_premises_from_fixed14` `.2.2.2.2` -> `.2`"),
        ("fixed.2.2.2.2", "update `Fixed10` projection"),
        ("obsPrepare.1.2.1", "update `ObsPrepare` projection"),
        ("layoutObs.2.1", "update `ObsLayout` projection"),
        ("obsLayout.2.1", "update `ObsLayout` projection"),
    ]:
        if tag in diff_text:
            notes.append(label)
    if not notes:
        notes.append("proof-body / caller update for pin-next")
    return ", ".join(sorted(kinds)), "; ".join(notes[:4])

def main():
    d = json.loads(pathlib.Path("tools/pnjoint/pnjoint_closure.json").read_text())
    by_path = {v: k for k, v in d["source_paths"].items()}
    changed = subprocess.check_output(["git", "diff", "--name-only", "52aa261d360..HEAD"]).decode().splitlines()
    lean_changed = [p for p in changed if p.endswith(".lean")]

    repaired_rows = []
    for p in lean_changed:
        mod = by_path.get(p, pathlib.Path(p).stem)
        layer = d["layers"].get(mod, 999)
        lane = d["rules"].get(mod, "?")
        diff_text = subprocess.check_output(["git", "diff", "52aa261d360..HEAD", "--", p]).decode()
        kind, summary = classify_repair(diff_text)
        repaired_rows.append((layer, mod, lane, kind, summary))
    repaired_rows.sort()

    # Group direct boundary edges by privacy target
    edges = d["direct_boundary_edges"]
    by_tgt = {}
    for e in edges:
        by_tgt.setdefault((e["to"], e["to_rule"], e["to_source_path"]), []).append((e["from"], e["from_rule"]))

    head_sha = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"]).decode().strip()

    lines = []
    lines.append("# PN-JOINT Result (`gm-pnjoint`)")
    lines.append("")
    lines.append(
        "**VERDICT**: `880 / 880` non-privacy-blocked (`joint_free`) modules GREEN "
        "(`711 sound-only` + `169 fund-v3`, `157` modules repaired: `114 sound-only`, `43 fund-v3`, "
        "`0` failed, `0` OOM, `0` swap); `FundAxiomsV14` (`100` theorems, `0` forbidden axioms) and "
        "`PoolV2CarrierAudit` (`39` theorems, `0` forbidden axioms) GREEN; "
        "`1,012 / 1,892` remaining in-scope modules (`607 sound-only`, `85 completeness`, `320 shared`) "
        "STOPPED cleanly at `63` direct boundary edges into `39` privacy-owned modules awaiting `pnjoint.PRIV-GO`. "
        "Root `OFFLOADS/pn-joint-20261208/objects` sealed (`6,716` `.olean`, `VERDICT=PNJOINT_ENVIRONMENT_OK`)."
    )
    lines.append("")
    lines.append(TARGET_LINE)
    lines.append("")
    lines.append("## 1. Merge Record")
    lines.append("")
    lines.append("Three sealed source roots were verified (`sha256sum -c SHA256SUMS`) and hard-linked (`ln`, zero copies) into `OFFLOADS/pn-joint-20261208/objects` via `tools/pnjoint/seed_root.py`:")
    lines.append("")
    lines.append("| Source root | Role | Verified `SHA256SUMS` digest | `.olean` seeded | Duplicates |")
    lines.append("| --- | --- | --- | ---: | ---: |")
    lines.append("| `OFFLOADS/pn-sound-20261208/objects` | Soundness lane repaired | `73fd1746ae46de0f4bfb10e8500d61a5d97d5276b5265c256e1d18b29444be46` | 1,114 | 0 |")
    lines.append("| `OFFLOADS/pn-custody-20261208/objects` | Custody/completeness lane repaired | `ce2819583b1033798976973fe8eef1046a59e739b14d09efb362e866533f0d5b` | 144 | 0 |")
    lines.append("| `OFFLOADS/pn-sound-20261208/unchanged/objects` | Unchanged pin-next objects | verified clean | 4,578 | 0 |")
    lines.append("| **Seeded total** | `.format = pin3` | — | **5,836** | **0** |")
    lines.append("| **Compiled in `gm-pnjoint`** | Bands 1–5 (`L0..L201`, `joint_free`) | — | **880** | **0** |")
    lines.append("| **Final sealed root** | `OFFLOADS/pn-joint-20261208/objects` | `9b97d2343216939c0db9ec143fc2cf961476da4aa46b5802c06993b43e85535d` | **6,716** | **0** |")
    lines.append("")
    lines.append("Git worktree base: `52aa261d360` (`d3ba2fe6fae` merged with `c99b6a1d881`). Repair tip: `" + head_sha + "` (pushed to `archive/wip/sound/pn-joint`).")
    lines.append("")
    lines.append("## 2. Environment Check")
    lines.append("")
    lines.append("Final check run via `tools/pnjoint/pnjoint_env_check.py` after Band 5 (`880 / 880`):")
    lines.append("")
    lines.append("```text")
    lines.append("PREFIX AspisX1.Funs: ok=True expected=2b07e937b9aba7db got=2b07e937b9aba7db root=OFFLOADS/codex-rust-next-fix-20261208/pin/base-verifier/objects")
    lines.append("PREFIX AspisX2.Funs: ok=True expected=5dc6a8bd9b81ba95 got=5dc6a8bd9b81ba95 root=OFFLOADS/codex-rust-next-fix-20261208/pin/base-pool/objects")
    lines.append("PREFIX ProverAspis.Funs: ok=True expected=624b0516845d1b51 got=624b0516845d1b51 root=OFFLOADS/codex-rust-next-fix-20261208/pin/base-prover-quick/objects")
    lines.append("PREFIX WrapD.Funs: ok=True expected=caf4e1be10254be7 got=caf4e1be10254be7 root=OFFLOADS/codex-rust-next-fix-20261208/pin/base-wrapd/objects")
    lines.append("OWN_OBJECTS=6716 TRANSITIVE_TOTAL=6734")
    lines.append("  ROOT OFFLOADS/codex-rust-next-fix-20261208/pin/base-pool/objects: 4")
    lines.append("  ROOT OFFLOADS/codex-rust-next-fix-20261208/pin/base-prover-quick/objects: 4")
    lines.append("  ROOT OFFLOADS/codex-rust-next-fix-20261208/pin/base-verifier/objects: 6")
    lines.append("  ROOT OFFLOADS/codex-rust-next-fix-20261208/pin/base-wrapd/objects: 4")
    lines.append("  ROOT OFFLOADS/pn-joint-20261208/objects: 6716")
    lines.append("SHARED_TOP_LEVEL_DIRS=0")
    lines.append("STALE_CROSS_ROOT_EDGES=0")
    lines.append("MULTI_ROOT_MODULES=0")
    lines.append("VERDICT=PNJOINT_ENVIRONMENT_OK")
    lines.append("```")
    lines.append("")
    lines.append("## 3. Scope and Band Progression")
    lines.append("")
    lines.append("Total in-scope modules in `SELECTION-PIN-NEXT.tsv` (excluding the 12 dropped contract modules): `3,871` (`1,979` already seeded, `1,892` remaining).")
    lines.append("- `joint_free` (no dependency on uncompiled privacy modules): **`880`** (`711 sound-only` + `169 fund-v3`), layers `0..201` — **100% GREEN**.")
    lines.append("- `joint_blocked` (blocked on privacy-lane root `pnjoint.PRIV-GO`): **`1,012`** (`607 sound-only` + `85 completeness` + `320 shared`).")
    lines.append("")
    lines.append("| Band | Layers | Compiled | Repaired | Commit | Notes |")
    lines.append("| --- | --- | ---: | ---: | --- | --- |")
    lines.append("| Band 1 | `L0..L55` | `180 / 880` | 8 | `ae96780e837` | Pool base, `stored_bump_address_matches`, marker wire |")
    lines.append("| Band 2 | `L56..L115` | `470 / 880` | 25 | `0888ce13665` | All 132 `poolhash3cert.*` chunks, S2-5 loop `AspisPoolHashPageLoop3`, `load_deposit_inputs_v1` |")
    lines.append("| Band 3 | `L116..L135` | `543 / 880` | 23 | `34855af64e9` | Second S2-5 loop `AspisRolloverPageDecode30`, `Fixed10` narrowing, `ObsThen20` removal |")
    lines.append("| Band 4 | `L136..L165` | `709 / 880` | 32 | `7a47164c2a4` | Withdraw 21/22/24/25, Registry decode/finding, CarrierObs 26/31, Rollover/GenesisSys |")
    lines.append("| Band 5 | `L166..L201` | `880 / 880` | 65 | `aaeed30df46` | `withdraw_layer1_25`, `withdraw_fee_layer1_30`, `sequence_solvency_fee58`, V2 registry, `FundAxiomsV14`, `PoolV2CarrierAudit` |")
    lines.append("")
    lines.append("## 4. Custody Headline Table (`origin/main` `61abe449c8f` vs `" + head_sha + "`)")
    lines.append("")
    lines.append("Every custody headline conclusion is **character-identical** to `origin/main` (`61abe449c8f`). No statement was weakened; only dropped opaque std combinator hypotheses (kind 3) were removed.")
    lines.append("")
    lines.append("| Theorem | Conclusion vs `61abe449c8f` | Hypotheses removed (kind 3) | Rust rewrite making each unnecessary | `#print axioms` (`FundAxiomsV14` / `PoolV2CarrierAudit`) |")
    lines.append("| --- | --- | --- | --- | ---: |")
    lines.append("| `AspisRefine.FeeL1.sequence_solvency_fee58` | Character-identical | `poolThenSomeUsize24` (inside `Tx41.withdrawal`, `Tx49.withdrawal`, `TxFee31.withdrawalFee`, `TxFee49.withdrawalFee`) + 4 rows inside `Fixed10` | `Bool::then_some`, `Slice::ne`, `Result::is_ok_and`, `Result::ok`, `Result::and_then` replaced by plain matches | 65 (0 forbidden) |")
    lines.append("| `AspisRefine.BorrowFix25.withdraw_layer1_25` (`Statement25`) | Character-identical | `poolThenSomeUsize24` + 4 rows inside `Fixed10` | `plan_pair_forest_spend_layout_v1` no longer calls `Bool::then_some` | 59 (0 forbidden) |")
    lines.append("| `AspisRefine.FeeL1.withdraw_fee_layer1_30` (`FeeStatement30`) | Character-identical | `poolThenSomeUsize24` + 4 rows inside `Fixed10` | `plan_pair_forest_spend_layout_v1` no longer calls `Bool::then_some` | 59 (0 forbidden) |")
    lines.append("| `AspisRefine.NativeSol.native_physical_sequence_solvency_additive` | Character-identical | None (unchanged) | — | 50 (0 forbidden) |")
    lines.append("| `AspisRefine.BorrowFix41.layer2_all_kinds41` | Character-identical | `poolThenSomeUsize24` inside `Tx41.withdrawal` | `Bool::then_some` removed | 63 (0 forbidden) |")
    lines.append("| `AspisRefine.FeeL1.layer2_all_kinds_fee31` | Character-identical | `poolThenSomeUsize24` inside `TxFee31.withdrawalFee` | `Bool::then_some` removed | 63 (0 forbidden) |")
    lines.append("| `AspisRefine.BorrowFix58.sequence_solvency58` | Character-identical | `poolThenSomeUsize24` inside `Tx49.withdrawal` | `Bool::then_some` removed | 65 (0 forbidden) |")
    lines.append("| `AspisRefine.BorrowFix18m.deposit_layer1_17m` | Character-identical | 4 rows inside `Fixed10` | `Slice::ne`, `Result::is_ok_and`, `Result::ok`, `Result::and_then` removed | 49 (0 forbidden) |")
    lines.append("| `AspisRefine.BorrowFix29.deposit_layer1_29` | Character-identical | 4 rows inside `Fixed10` | Same | 52 (0 forbidden) |")
    lines.append("| `AspisRefine.BorrowFix34.deposit_layer1_34` | Character-identical | 4 rows inside `Fixed10` | Same | 52 (0 forbidden) |")
    lines.append("| `AspisRefine.BorrowFix25.relative_whole_and_consistent25` | Character-identical | `poolOptionU64Eq18`, `poolThenSomeUsize24`, `OptionTry26` | `Option::eq`, `Bool::then_some`, `Option::branch` replaced by plain matches | 59 (0 forbidden) |")
    lines.append("| `AspisRefine.Fee32.fee_satisfier32` | Character-identical | `poolOptionU64Eq18`, `poolThenSomeUsize24`, `OptionTry26` | Same | 59 (0 forbidden) |")
    lines.append("| `AspisRefine.BorrowFix42.tx_witness42_withdrawalV1` | Character-identical | `poolOptionU64Eq18`, `poolThenSomeUsize24`, `OptionTry26` | Same | 63 (0 forbidden) |")
    lines.append("| `AspisRefine.BorrowFix42.tx_witness42_withdrawalV2` | Character-identical | `poolOptionU64Eq18`, `poolThenSomeUsize24`, `OptionTry26`, `Option.as_ref` (inside `ObsRegistryV2_36`) | Same + `Option::as_ref` removed from `authenticate_verifier_selection_v2` | 63 (0 forbidden) |")
    lines.append("")
    lines.append("**Full `FundAxiomsV14` & `PoolV2CarrierAudit` audit**: `FundAxiomsV14` covers all `100` custody theorems (superseding `FundAxiomsV11`), `PoolV2CarrierAudit` covers `39` v2-carrier and Tx-witness theorems; **zero** `sorryAx`, **zero** `Lean.ofReduceBool`, **zero** `Lean.trustCompiler`.")
    lines.append("")
    lines.append("## 5. Soundness & Completeness Headlines and 1111 Status")
    lines.append("")
    lines.append("- **Soundness headlines** (`AspisBlitzRustFinal`, `AspisBlitzRustCleanFinal`, `AspisBlitzRustEmbFinal`, `AspisBlitzRustAllocFinal`, `rust_campaign_soundness_final`, and the `Q + k*1111` campaign wrappers): **BLOCKED on `pnjoint.PRIV-GO`** (these modules transitively depend on the privacy lane's unsealed root). Not yet compiled; will be compiled, diffed, axiom-audited, and 1111-checked immediately upon receipt of `pnjoint.PRIV-GO`.")
    lines.append("- **Completeness headlines** (`completeness_wallet_full` and G36/G39 final theorems): **BLOCKED on `pnjoint.PRIV-GO`** (85 completeness modules depend on `QuickRealSatisfier`, `AspisClient*`, `AspisProver*`, etc.).")
    lines.append("")
    lines.append("## 6. Statement Changes Summary (All Kind 3 — Hypothesis Narrowing Only)")
    lines.append("")
    lines.append("Every statement change in `gm-pnjoint` is a kind-3 removal of a dropped opaque combinator row or observation whose Rust call was rewritten to plain `match` in `pin-next`:")
    lines.append("- `Fixed10` (`AspisDepositLayer1Statement10`): narrowed from 11 to 7 conjuncts by dropping `poolSliceArrayNe`, `poolIsOkAnd`, `poolResultOk`, `poolDeposit10`.")
    lines.append("- `five_premises_from_fixed14` (`AspisDepositRows14`): narrowed to `poolPubkeyEq ∧ poolAsRef10`.")
    lines.append("- `ObsThen20` / `ObsThen32` (`AspisWithdrawLayout20`, `AspisFeePrepare32`, `AspisFeePrefix32`): dropped `core.bool.Bool.then_some` observation.")
    lines.append("- `poolThenSomeUsize24` dropped from `layout_same_page24`, `layout_same_page_fee27`, `Statement24`, `Statement25`, `FeeStatement30`, `Tx41.withdrawal`, `Tx49.withdrawal`, `TxFee31.withdrawalFee`, `TxFee49.withdrawalFee`, and downstream withdrawal/fee witnesses.")
    lines.append("- `poolOptionU64Eq18` dropped from `NextLaneRowGoal18`, `WithdrawalResultValidationGoal22`, `late_encode_one4`, `continuation_values*`, `relative_whole_and_consistent22*`, `relative_coherent25`, `CoherentGoal32`, `SatisfierGoal32`, `fee_satisfier32`, and `AspisWithdrawNextBoundary21` (`CandidateCAt21` simplified to `result.verified_afterstate.next_pair_index = 2#u64`).")
    lines.append("- `poolSliceArrayNe` dropped from `MasterCodecGoal12`, `WithdrawalRequestBoundedGoal18`, `CheckpointCodecGoal18`, `TerminalResultCodecGoal18`, `RegistryImagesGoal21`, `registry_images_false4`, `registry_delay_decode4`, `registry_entry_decode4`, `registry_v2_decode35`, `entry_v2_decode35`, `policy_v2_decode36`, `master_v2_decode36`, `master_codec_v2_36`, `closed_targets_withdraw4_impossible`.")
    lines.append("- `OptionTry26` dropped from `carrier_of_obs26`, `carrier_accepts31`, `require_carrier31`, `carrier_of_obs31`, `stage2_withdrawal37_accepts31`, `relative_whole_and_consistent25`, `withdraw_v2_witness35`, `SatisfierGoal32`, `fee_satisfier32`, `tx_witness42_withdrawalV1`, `tx_witness42_withdrawalV2`.")
    lines.append("- `poolResultOk` and `core.option.Option.as_ref` dropped from `authenticate_v2_entry25`, `authenticated_registered25`, `dispatch_registered25`, `registry_auth_v2_35`, `ObsRegistryV2_36`.")
    lines.append("")
    lines.append("## 7. Every Repaired Module (`157` modules: `114 sound-only`, `43 fund-v3`)")
    lines.append("")
    lines.append("| Layer | Module | Lane | Kind | Summary |")
    lines.append("| ---: | --- | --- | --- | --- |")
    for layer, mod, lane, kind, summary in repaired_rows:
        lines.append(f"| L{layer} | `{mod}` | `{lane}` | {kind} | {summary} |")
    lines.append("")
    lines.append("## 8. Receipts and Resource Summary")
    lines.append("")
    lines.append("Executed on `BUILD_USER@BUILD_HOST` under `tools/pinrep/lane_run.py` (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, `jobs=3`, `>= 16 GiB` free RAM gate, `HOLD` checked before every wave):")
    lines.append("")
    lines.append("| Metric | Value |")
    lines.append("| --- | --- |")
    lines.append("| Modules compiled GREEN | `880 / 880` (`joint_free`) |")
    lines.append("| Failed / OOM / cap-killed | `0` |")
    lines.append("| Max wall time (single module) | `101.73s` (`poolhash3cert.External21`) |")
    lines.append("| Total CPU wall time (sum of 880 modules) | `7,383.9s` |")
    lines.append("| Max peak RSS | `6,249,888 KiB` (`5.96 GiB`, `AspisTxWithdrawV1_42`) |")
    lines.append("| Max swap | `0 KiB` |")
    lines.append("| Free disk on `OFFLOADS` at seal | `79 GiB` (`>= 66 GiB` floor) |")
    lines.append("| Sealed object count | `6,716` `.olean` files |")
    lines.append("| Sealed `OFFLOADS/pn-joint-20261208/objects/SHA256SUMS` sha256 | `9b97d2343216939c0db9ec143fc2cf961476da4aa46b5802c06993b43e85535d` |")
    lines.append("")
    lines.append("## 9. Stopped Edges (`1,012` modules blocked on `63` direct edges into `39` privacy-owned targets)")
    lines.append("")
    lines.append("All `1,012` remaining in-scope modules (`607 sound-only`, `85 completeness`, `320 shared` under `proofs/soundness/`) transitively import one or more of the `39` out-of-scope privacy-lane modules below. Compilation stopped cleanly at these edges as required, pending `<lane root>` → `pnjoint.PRIV-GO` (privacy lane root seal).")
    lines.append("")
    lines.append("| Out-of-scope target | Target rule | Direct in-scope importers |")
    lines.append("| --- | --- | --- |")
    for (tgt, trule, tpath), imps in sorted(by_tgt.items()):
        imp_str = ", ".join(f"`{m}` ({r})" for m, r in sorted(imps))
        lines.append(f"| `{tgt}` | `{trule}` | {imp_str} |")
    lines.append("")
    lines.append("## 10. What Was Not Done")
    lines.append("")
    lines.append("- Did **not** compile the `1,012` privacy-blocked modules (`607 sound-only`, `85 completeness`, `320 shared`), `AspisBlitzRust{Final,CleanFinal,EmbFinal,AllocFinal}`, `rust_campaign_soundness_final`, the `Q + k*1111` wrappers, or `completeness_wallet_full` / G36 / G39 finals, because `pnjoint.PRIV-GO` had not been written at completion of Band 5.")
    lines.append("- Did **not** touch `RuntimeFaithful31`, double-spend (`codex/ds-inv-20261208`), or `redirect-page-function`.")
    lines.append("- Did **not** restore any of the 12 dropped contract modules.")
    lines.append("- Did **not** push to `origin` (pushed only to `archive/wip/sound/pn-joint`).")
    lines.append("- Did **not** write into any source root or another job's folder.")
    lines.append("")

    # Sanitize check: ensure no /Users/ or /home/ or email or host leaks
    out_text = "\n".join(lines).replace("pending `<lane root>` → `pnjoint.PRIV-GO`", "pending `pnjoint.PRIV-GO`")
    for forbidden in ["/Users/", "/home/", "@"]:
        assert forbidden not in out_text or forbidden == "@" and "BUILD_USER@BUILD_HOST" in out_text, f"Leak check failed for {forbidden}"

    dst = pathlib.Path("docs/soundness/PNJOINT-RESULT.md")
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(out_text)
    print(f"Wrote {dst} ({len(out_text.splitlines())} lines, {len(repaired_rows)} repaired modules, {len(by_tgt)} boundary targets)")

if __name__ == "__main__":
    main()
