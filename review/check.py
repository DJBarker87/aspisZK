"""Run from the repository root via review.sh."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

SELECTION = Path("build/proofs/selection/SELECTION-HVZK-20261210.tsv")
E2E_SELECTION = Path("build/proofs/selection/SELECTION-E2E-20261220.tsv")
E2E_SPL_SELECTION = Path("build/proofs/selection/SELECTION-E2E-SPL-20261220.tsv")
TARGETS = {
    "AspisRRKSC5Final": ["AspisRR.RoundKSC5.campaign_D4_final"],
    "AspisBlitzRustCleanFinal": ["AspisBlitzRustClean.rust_campaign_soundness_final"],
    "AspisHVZK": ["AspisHVZK.OneSpend.aspis_hvzk_one_spend", "AspisHVZK.Exact.aspis_hvzk_exact_algebraic", "AspisHVZK.Rust.aspis_hvzk_rust"],
    "Rel2RelRust": ["PTOP.R2L.Rel2.privacy_rust_page_release_rounded"],
    "AspisRRPageOut3Final7": ["AspisRRPageOut3Final7.redirect_resistance_wallet7_compiled"],
    "AspisRRPageOut3Contract": ["AspisRRPageOut3Contract.redirect_resistance_wallet7_contract_compiled"],
    "Rel2RelBrowser": ["PTOP.R2L.Rel2.privacy_browser_page_release_rounded"],
    "AspisCheckpointClass58": ["AspisRefine.BorrowFix58.sequence_solvency58"],
    "E2ENativeMultiIxSolvency": ["AspisE2E.Exhaustiveness.multiIx_sequence_solvency_from_runtime"],
    "CpAlignFinalAdopted": [f"CpAlign.prove_for_publication_freshWallet_complete_and_x1_verifies_{kind}_adopted"
                           for kind in ("transfer", "withdrawal")],
}
E2E_TARGETS = {
    "E2ETheoremA5": ["AspisE2E.TheoremA.theoremA5"],
    "E2ETheoremB6": [
        "AspisE2E.TheoremB6.theoremB6_unified",
        "AspisE2E.TheoremB6.theoremB6_inMemory",
    ],
    "E2ETheoremB6Release": [
        "AspisE2E.ReleaseBounds.a5_release",
        "AspisE2E.ReleaseBounds.b6_release",
    ],
    "E2EExtractionEventProbe": [
        "AspisE2E.ExtractionEventProbe.fresh_iff",
        "AspisE2E.ExtractionEventProbe.rust_iff",
    ],
    "E2ETheoremA5ConditionalNonVacuity": [
        "AspisE2E.TheoremA5ConditionalNonVacuity.nonvacuity_theoremA5_conditional",
    ],
    "E2ETheoremB6ConditionalNonVacuity": [
        "AspisE2E.TheoremB6ConditionalNonVacuity.nonvacuity_theoremB6_conditional",
    ],
}
E2E_SPL_TARGETS = {
    "E2ESplTheoremA5": [
        "AspisE2E.Spl.theoremA5_SPL",
        "AspisE2E.Spl.theoremA5_SPL_from_as8i_genesis",
    ],
    "E2ESplTheoremB6": [
        "AspisE2E.Spl.theoremB6_SPL_unified",
        "AspisE2E.Spl.theoremB6_SPL_inMemory",
        "AspisE2E.Spl.theoremB6_SPL_unified_from_as8i_genesis",
        "AspisE2E.Spl.theoremB6_SPL_inMemory_from_as8i_genesis",
    ],
    "E2ESplNonVacuity": [
        "AspisE2E.Spl.nonvacuity_theoremA5_SPL_conditional",
        "AspisE2E.Spl.spl_rows_jointly_satisfiable_unconditional",
        "AspisE2E.Spl.spl_rows_jointly_satisfiable_concrete",
    ],
    "E2ESplB6NonVacuity": [
        "AspisE2E.Spl.nonvacuity_theoremB6_SPL_conditional",
    ],
}


def require(condition, error):
    if not condition:
        sys.exit("FAIL " + error)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def check_files():
    for line in Path("review/SHA256SUMS").read_text().splitlines():
        sha, path = line.split("  ", 1)
        require(digest(path) == sha, path)
    print("PASS SHA-256 of fixtures, RPC record, selected Rust sources and build inputs")
    names = set()
    with SELECTION.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            name, path = row["module"], Path(row["source_path"])
            require(name not in names and digest(path) == row["sha256"], f"{name} in {path}")
            names.add(name)
            for declaration in TARGETS.get(name, []):
                require("theorem " + declaration.split(".")[-1] in path.read_text(), declaration)
    require(TARGETS.keys() <= names, str(TARGETS.keys() - names))
    e2e_names = set()
    with E2E_SELECTION.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            name, path = row["module"], Path(row["source_path"])
            require(name not in names and name not in e2e_names and digest(path) == row["sha256"], f"{name} in {path}")
            e2e_names.add(name)
            text = path.read_text()
            for declaration in E2E_TARGETS.get(name, []):
                short = declaration.split(".")[-1]
                require(any(kw + short in text for kw in ("theorem ", "abbrev ", "def ")), declaration)
    require(E2E_TARGETS.keys() <= e2e_names, str(E2E_TARGETS.keys() - e2e_names))
    spl_names = set()
    with E2E_SPL_SELECTION.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            name, path = row["module"], Path(row["source_path"])
            require(name not in names and name not in e2e_names and name not in spl_names and digest(path) == row["sha256"], f"{name} in {path}")
            spl_names.add(name)
            text = path.read_text()
            for declaration in E2E_SPL_TARGETS.get(name, []):
                short = declaration.split(".")[-1]
                require(any(kw + short in text for kw in ("theorem ", "abbrev ", "def ")), declaration)
    require(E2E_SPL_TARGETS.keys() <= spl_names, str(E2E_SPL_TARGETS.keys() - spl_names))
    print(f"PASS {len(names):,} base + {len(e2e_names):,} end-to-end + {len(spl_names):,} SPL Lean source hashes and selected declaration names")


def transaction(live):
    record = json.loads(Path("review/devnet.json").read_text())
    sig = record["transaction"]["signatures"][0]
    if live:
        request = dict(jsonrpc="2.0", id=1, method="getTransaction",
                       params=[sig, dict(encoding="json", commitment="finalized",
                                         maxSupportedTransactionVersion=1)])
        data = subprocess.check_output(["curl", "-fsS", "--max-time", "30",
                                        "https://api.devnet.solana.com",
                                        "-H", "Content-Type: application/json", "-d", json.dumps(request)])
        tx = json.loads(data).get("result")
        require(tx and tx["slot"] == record["slot"] and tx["transaction"]["signatures"][0] == sig
                and tx["meta"]["logMessages"] == record["meta"]["logMessages"], "devnet receipt unavailable or changed")
        record = tx
    meta = record["meta"]
    require(meta["err"] is None and meta["computeUnitsConsumed"] == 1200779, "transaction result")
    for key, cost in [("ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq", 1148227),
                      ("FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t", 1200345)]:
        logs = meta["logMessages"]
        require(f"Program {key} success" in logs and
                any(x.startswith(f"Program {key} consumed {cost} of ") for x in logs), key)
    print("PASS", "live" if live else "archived", "devnet transaction, 1,200,779 CU including 1,148,227 CU for verification")


def programs(directory):
    script = Path("build/programs/build-programs-devnet.sh").read_text()
    for name in ("aspis_pool.so", "aspis_r1_cost_probe_program.so"):
        require(f"{digest(directory / name)}  {name}" in script.splitlines(), name)
    print("PASS both devnet program hashes")


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--live", action="store_true", help="also fetch the finalised devnet transaction")
    group.add_argument("--programs", type=Path, metavar="DIR", help="check both devnet ELF files")
    group.add_argument("--sources", "--formal", action="store_true", help="check source hashes and imports without Lean")
    group.add_argument("--cached", type=Path, metavar="DIR", help="inspect declarations from compiled objects")
    group.add_argument("--rebuild", type=Path, metavar="NEW_DIR", help="compile project sources on a prepared Linux host")
    args = parser.parse_args()
    check_files()
    transaction(args.live)
    checked = ["hashes", ("live" if args.live else "archived") + " devnet receipt"]
    skipped = []
    if args.programs:
        programs(args.programs)
        checked.append("program binaries")
    else:
        skipped.append("program binaries")
    if args.sources or args.cached or args.rebuild:
        import formal
        formal.run([SELECTION, E2E_SELECTION, E2E_SPL_SELECTION], {**TARGETS, **E2E_TARGETS, **E2E_SPL_TARGETS}, args)
        checked.append("imports")
    if args.cached or args.rebuild:
        checked.append(("cached declarations" if args.cached else "source rebuild") + " and axioms")
    else:
        skipped.append("Lean")
    if not (args.sources or args.cached or args.rebuild or args.programs):
        for label, features in [("Baseline", "r1p-check"), ("Optimised", "r1p-check,aspis")]:
            print(f"\n{label} host verifier ({features})", flush=True)
            subprocess.run(["cargo", "run", "--quiet", "--locked", "--release", "-j2",
                            "-p", "aspis-r1-cost-probe", "--features", features,
                            "--example", "review"], check=True)
        checked.append("both host verifiers")
    else:
        skipped.append("host verifiers")
    print("\nChecked " + ", ".join(checked))
    print("Skipped " + ", ".join(skipped))
    print("Assumptions in TRUST.md")


if __name__ == "__main__":
    main()
