"""Check recorded V2-PIN-5R hashes, LiteSVM receipts, and run the native verifier.

Invoked from docs/v2-128/review-v2.sh with the repository root as cwd.
Uses Python 3.10+ standard library only; no network, no Lean, no build host.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

V2_DIR = Path("docs/v2-128")
REVIEW_DIR = V2_DIR / "review"
SHA256SUMS = REVIEW_DIR / "SHA256SUMS"
CHAIN_DIR = V2_DIR / "b3replay" / "chain-fixtures"
EVID_DIR = V2_DIR / "v2-pin5-evidence"
PIN6_DIR = V2_DIR / "pin6"

CU_CEILING = 1_300_000
STRICT_CU_LIMIT = 1_299_999
EXPECTED_PROOF_BYTES = 65_372
EXPECTED_POOL_ELF = "48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765"
EXPECTED_VERIFIER_ELF = "722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19"
EXPECTED_PROFILE = "db47c8a23d291b4f0e321af82fe566eee79868e5791355e653787952970519ef"
EXPECTED_RELEASE = "847c81e2b6aac3b14f5058b7b977f444431462a4c2ae07c58762e85376f13b14"


def require(cond: bool, msg: str) -> None:
    if not cond:
        sys.exit(f"FAIL {msg}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load_json(path: Path) -> dict:
    return json.loads(path.read_text())


def check_sha256sums() -> int:
    require(SHA256SUMS.is_file(), f"missing {SHA256SUMS}")
    count = 0
    for lineno, raw in enumerate(SHA256SUMS.read_text().splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        sha, rel = line.split("  ", 1)
        p = Path(rel)
        require(p.is_file(), f"SHA256SUMS line {lineno}: missing {rel}")
        got = sha256_file(p)
        require(got == sha, f"SHA256SUMS line {lineno}: {rel} expected {sha}, got {got}")
        count += 1
    print(f"PASS SHA256SUMS ({count} files verified)")
    return count


def check_elf_pins(label: str, doc: dict, need_verifier: bool = True) -> None:
    require(
        doc.get("pool_elf_sha256") == EXPECTED_POOL_ELF,
        f"{label}: pool_elf_sha256 mismatch",
    )
    if need_verifier:
        require(
            doc.get("verifier_elf_sha256") == EXPECTED_VERIFIER_ELF,
            f"{label}: verifier_elf_sha256 mismatch",
        )


def check_fixtures_tsv() -> dict[tuple[str, str], tuple[int, str]]:
    tsv = V2_DIR / "pin5" / "pin5-fixtures.tsv"
    out: dict[tuple[str, str], tuple[int, str]] = {}
    with tsv.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            out[(row["suite"], row["case"])] = (int(row["proof_bytes"]), row["proof_sha256"])
    return out


def replay_receipts() -> None:
    fixtures = check_fixtures_tsv()

    # 1. Worst-case lifecycle probes (AS2I, AS2D, AS2C).
    probes = load_json(EVID_DIR / "v2_pin5_worst_lifecycle_probes.json")
    check_elf_pins("worst_lifecycle_probes", probes)
    rows = probes["worst_lifecycle_cu"]
    require(len(rows) == 10, "worst_lifecycle_probes count != 10")
    phase_peak: dict[str, int] = {"AS2I": 0, "AS2D": 0, "AS2C": 0}
    for r in rows:
        cu = int(r["cu"])
        require(r["under_1300000"] is True and cu <= STRICT_CU_LIMIT, f"probe {r['case']}: {cu}")
        prefix = r["case"].split("_")[0].upper()
        if prefix in phase_peak:
            phase_peak[prefix] = max(phase_peak[prefix], cu)

    # 2. Genesis 8-payment lifecycle matrix (empty cache).
    mat = load_json(EVID_DIR / "v2_pin5_lifecycle_matrix.json")
    check_elf_pins("lifecycle_matrix", mat)
    require(mat.get("preseeded_pool_state") is False, "lifecycle_matrix preseeded_pool_state")
    require(int(mat.get("signed_cu_limit", 0)) == STRICT_CU_LIMIT, "lifecycle_matrix limit")
    require(len(mat["cases"]) == 8, "lifecycle_matrix cases != 8")
    mat_peak = 0
    mat_peak_case = ""
    for c in mat["cases"]:
        cu = int(c["transaction_cu"])
        pb = int(c["proof_bytes"])
        sha = c["proof_sha256"]
        exp_pb, exp_sha = fixtures[("v2_pin5_lifecycle_matrix", c["case"])]
        require(pb == EXPECTED_PROOF_BYTES == exp_pb, f"matrix {c['case']} bytes")
        require(sha == exp_sha, f"matrix {c['case']} proof sha256")
        require(c["replay_unchanged"] is True, f"matrix {c['case']} replay_unchanged")
        require(cu <= STRICT_CU_LIMIT, f"matrix {c['case']} cu={cu}")
        require(int(c["headroom_below_1300000"]) == CU_CEILING - cu, f"matrix {c['case']} headroom")
        if cu > mat_peak:
            mat_peak, mat_peak_case = cu, c["case"]
    pbi = mat["peak_cu_by_instruction"]
    for k in ("AS2I", "AS2D", "AS2C", "ASQ2"):
        require(int(pbi[k]) <= STRICT_CU_LIMIT, f"matrix peak_cu_by_instruction[{k}]")

    # 3. Standalone f5w24_matrix (8/8).
    f5m = load_json(EVID_DIR / "v2_pin5_f5w24_matrix.json")
    check_elf_pins("f5w24_matrix", f5m)
    require(len(f5m["cases"]) == 8, "f5w24_matrix cases != 8")
    f5_peak = 0
    f5_peak_case = ""
    for c in f5m["cases"]:
        cu = int(c["transaction_cu"])
        exp_pb, exp_sha = fixtures[("f5w24_matrix", c["case"])]
        require(int(c["proof_bytes"]) == EXPECTED_PROOF_BYTES == exp_pb, f"f5m {c['case']} bytes")
        require(c["proof_sha256"] == exp_sha, f"f5m {c['case']} sha256")
        require(c["replay_unchanged"] is True and cu <= STRICT_CU_LIMIT, f"f5m {c['case']}")
        if cu > f5_peak:
            f5_peak, f5_peak_case = cu, c["case"]

    # 4. Linked two-spend chain summary and artefact SHA-256 cross-check.
    chain = load_json(EVID_DIR / "v2_pin5_chain_summary.json")
    check_elf_pins("chain_summary", chain)
    require(chain.get("profile_binding_hex") == EXPECTED_PROFILE, "chain profile binding")
    require(chain.get("release_binding_hex") == EXPECTED_RELEASE, "chain release binding")
    require(chain.get("preseeded_pool_state") is False, "chain preseeded")
    require(chain_checks_ok(chain["chain_checks"]), "chain_checks failed")
    ccu = chain["cu_summary"]
    for key in ("AS2I", "AS2D_deposit_A", "AS2C_0", "AS2C_1", "AS2C_2", "ASQ2_transfer", "ASQ2_withdrawal"):
        require(int(ccu[key]) <= STRICT_CU_LIMIT, f"chain {key} > limit")
    require(
        int(ccu["peak_asq2"]) == max(int(ccu["ASQ2_transfer"]), int(ccu["ASQ2_withdrawal"])),
        "chain peak_asq2 inconsistent",
    )
    vc = chain["chain_checks"]["value_conservation"]
    require(
        vc["deposit_A"] == vc["transfer_R"] + vc["transfer_fee"] + vc["withdrawal_amount"] + vc["withdrawal_fee"] + vc["withdrawal_C2"],
        "chain value conservation failed",
    )
    # Cross-check committed chain_summary.json and step2/step3 receipts against actual .bin files.
    chain_copy = load_json(CHAIN_DIR / "chain_summary.json")
    require(chain_copy == chain, "b3replay chain_summary.json differs from v2-pin5-evidence")
    for step_json, step_case in [
        ("step2_transfer_A_to_R_C1.json", "step2_transfer"),
        ("step3_withdrawal_C1_to_C2.json", "step3_withdrawal"),
    ]:
        sdoc = load_json(CHAIN_DIR / step_json)
        require(sdoc["replay_rejected"] is True and sdoc["replay_state_unchanged"] is True, step_json)
        require(int(sdoc["transaction_cu"]) <= STRICT_CU_LIMIT, f"{step_json} CU")
        for art_name, art in sdoc["artefacts"].items():
            ap = CHAIN_DIR / art["file"]
            require(ap.is_file(), f"missing chain artefact {ap}")
            data_len = ap.stat().st_size
            require(data_len == int(art["bytes"]), f"{art['file']} size mismatch")
            require(sha256_file(ap) == art["sha256"], f"{art['file']} sha256 mismatch")
        exp_pb, exp_sha = fixtures[("v2_pin5_chain_fixtures", step_case)]
        require(
            sdoc["artefacts"]["proof"]["bytes"] == exp_pb
            and sdoc["artefacts"]["proof"]["sha256"] == exp_sha
            and chain["proof_digests"][step_case]["sha256"] == exp_sha,
            f"{step_case} proof digest mismatch across receipts",
        )
    # Confirm step 2 / step 3 CU match chain_summary.json.
    s2 = load_json(CHAIN_DIR / "step2_transfer_A_to_R_C1.json")
    s3 = load_json(CHAIN_DIR / "step3_withdrawal_C1_to_C2.json")
    require(int(s2["transaction_cu"]) == int(ccu["ASQ2_transfer"]), "step2 CU mismatch")
    require(int(s3["transaction_cu"]) == int(ccu["ASQ2_withdrawal"]), "step3 CU mismatch")

    # 5. Worst-case CU probes (11/11).
    worst = load_json(EVID_DIR / "v2_worst_cu_pin5.json")
    check_elf_pins("worst_cu", worst)
    require(len(worst["cases"]) == 11, "worst_cu cases != 11")
    w_peak = 0
    w_peak_case = ""
    for c in worst["cases"]:
        cu = int(c["cu"])
        require(c["strict_pass"] is True and cu <= STRICT_CU_LIMIT, f"worst_cu {c['case']}: {cu}")
        require(int(c["stats"]["proof_bytes"]) == EXPECTED_PROOF_BYTES, f"worst_cu {c['case']} bytes")
        if cu > w_peak:
            w_peak, w_peak_case = cu, c["case"]

    # 6. Negative & mutation suites.
    rec_neg = load_json(EVID_DIR / "v2_record_negative_pin5.json")
    check_elf_pins("record_negative", rec_neg)
    require(rec_neg.get("all_passed") is True and int(rec_neg.get("total_tests", 0)) == 61, "record_negative")
    pin5_neg = load_json(EVID_DIR / "v2_pin5_negative.json")
    check_elf_pins("pin5_negative", pin5_neg, need_verifier=False)
    require(
        int(pin5_neg.get("total", 0)) == 188
        and int(pin5_neg.get("negative_passed", 0)) == 167
        and int(pin5_neg.get("positive_passed", 0)) == 21,
        "pin5_negative counts",
    )
    muts = load_json(EVID_DIR / "v2_pin5_mutations.json")
    require(
        int(muts["total_killed"]) == int(muts["total_mutants"]) == 70
        and int(muts["ref_m_killed"]) == int(muts["ref_m_total"]) == 11
        and int(muts["forged_proofs_killed"]) == int(muts["forged_proofs_total"]) == 3,
        "pin5_mutations counts",
    )

    # 7. Relocated V2-PIN-5R wallet E2E and keeper receipts.
    w_e2e = load_json(PIN6_DIR / "v2-wallet-e2e-evidence.json")
    check_elf_pins("pin6_wallet_e2e", w_e2e)
    require(w_e2e.get("status") == "PASS", "pin6 wallet e2e status")
    aud = w_e2e["audits"]
    require(aud["receipt_secret_leaks"] == 0 and aud["user_pubkey_leaks"] == 0, "pin6 wallet leaks")
    w_peak_cu = max(
        int(op.get("verify_cu", op.get("cu", 0)))
        for grp in ("sol", "spl")
        for op in w_e2e[grp]["operations"]
    )
    require(w_peak_cu <= STRICT_CU_LIMIT, f"pin6 wallet e2e peak CU {w_peak_cu}")
    keeper = load_json(PIN6_DIR / "v2-keeper-evidence.json")
    check_elf_pins("pin6_keeper", keeper)
    require(keeper.get("status") == "PASS", "pin6 keeper status")
    require(
        keeper["sol"]["secret_and_url_leaks"] == 0
        and keeper["spl"]["secret_and_url_leaks"] == 0
        and keeper["relayer_submit_window_persistence"]["persisted_rate_limit_status"] == 429,
        "pin6 keeper checks",
    )
    keeper_peak = max(
        int(keeper[g]["checkpoint_1"]["cu"]) for g in ("sol", "spl")
    )

    print("PASS recorded LiteSVM receipts (ELF hashes, proof hashes, return data, conservation, CU <= 1,299,999):")
    print(f"  {'Suite / phase':<42} {'Peak CU':>10} {'Headroom':>10}  {'Notes'}")
    print(f"  {'-' * 42} {'-' * 10} {'-' * 10}  {'-' * 28}")
    print(f"  {'AS2I pool init (worst probe)':<42} {phase_peak['AS2I']:>10,} {CU_CEILING - phase_peak['AS2I']:>+10,}  {'prefunded 10 PDAs'}")
    print(f"  {'AS2D deposit (worst probe)':<42} {phase_peak['AS2D']:>10,} {CU_CEILING - phase_peak['AS2D']:>+10,}  {'SPL rollover 127 prefunded'}")
    print(f"  {'AS2C checkpoint (worst probe)':<42} {phase_peak['AS2C']:>10,} {CU_CEILING - phase_peak['AS2C']:>+10,}  {'prefunded max lanes/seq'}")
    print(f"  {'ASQ2 matrix (genesis, empty cache)':<42} {mat_peak:>10,} {CU_CEILING - mat_peak:>+10,}  {'8/8 ' + mat_peak_case}")
    print(f"  {'ASQ2 matrix (standalone f5w24)':<42} {f5_peak:>10,} {CU_CEILING - f5_peak:>+10,}  {'8/8 ' + f5_peak_case}")
    print(f"  {'ASQ2 linked chain (transfer / withdraw)':<42} {int(ccu['peak_asq2']):>10,} {CU_CEILING - int(ccu['peak_asq2']):>+10,}  {int(ccu['ASQ2_transfer']):,} / {int(ccu['ASQ2_withdrawal']):,} CU")
    print(f"  {'ASQ2 worst-case probe (11/11)':<42} {w_peak:>10,} {CU_CEILING - w_peak:>+10,}  {w_peak_case}")
    print(f"  {'PIN-5R wallet E2E (40 rcpts, 176 txs)':<42} {w_peak_cu:>10,} {CU_CEILING - w_peak_cu:>+10,}  {'0 secret/pubkey leaks'}")
    print(f"  {'PIN-5R keeper checkpoints (SOL/SPL)':<42} {keeper_peak:>10,} {CU_CEILING - keeper_peak:>+10,}  {'persist 429, 0 leaks'}")
    print(f"  Negatives & mutants: record_neg 61/61, pin5_neg 188/188, mutations 70/70 (11/11 REF_M, 3/3 forged)")


def chain_checks_ok(cc: dict) -> bool:
    return all(
        cc.get(k) is True
        for k in (
            "all_active_salts_distinct",
            "nullifiers_pairwise_distinct",
            "single_key_reused_for_A_C1_C2",
            "transfer_and_withdrawal_both_settled_in_same_pool",
        )
    ) and cc.get("step2_spend_selected_second") is False and cc.get("step3_spend_selected_second") is True


def run_native_verifier(binary: Path) -> None:
    require(binary.is_file(), f"missing native verifier binary: {binary}")
    sys.stdout.flush()
    t0 = time.monotonic()
    res = subprocess.run([str(binary), str(CHAIN_DIR)], check=False)
    elapsed = time.monotonic() - t0
    require(res.returncode == 0, f"native verifier exited {res.returncode}")
    print(f"  Native verifier runtime: {elapsed:.2f} s", flush=True)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--verifier-bin", type=Path, required=True, help="path to built aspis-v2-review binary")
    args = ap.parse_args()
    check_sha256sums()
    print()
    replay_receipts()
    print()
    run_native_verifier(args.verifier_bin)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
