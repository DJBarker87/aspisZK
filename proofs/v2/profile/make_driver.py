#!/usr/bin/env python3
"""Generate the signed LiteSVM ASQ2 phase-profiler driver from the pinned
`v2_pin2_lifecycle_matrix.rs` without modifying any pinned V2 file.

Usage:
  python3 make_driver.py <v2_pin2_lifecycle_matrix.rs> <out_driver.rs>
"""
from pathlib import Path
import sys


def replace_once(s: str, old: str, new: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 match, got {cnt} for:\n{old}"
    return s.replace(old, new, 1)


def main() -> None:
    src_path = Path(sys.argv[1])
    dst_path = Path(sys.argv[2])
    s = src_path.read_text()

    # 1. Return logs alongside (cu, tx_bytes, return_data)
    s = replace_once(
        s,
        "fn send_signed_tx(\n"
        "    s: &mut LiteSVM,\n"
        "    ixs: &[Instruction],\n"
        "    signers: &[&Keypair],\n"
        "    cu_limit: u32,\n"
        ") -> Result<(u64, usize, Vec<u8>)> {\n",
        "fn send_signed_tx_logs(\n"
        "    s: &mut LiteSVM,\n"
        "    ixs: &[Instruction],\n"
        "    signers: &[&Keypair],\n"
        "    cu_limit: u32,\n"
        ") -> Result<(u64, usize, Vec<u8>, Vec<String>)> {\n",
    )
    s = replace_once(
        s,
        "    Ok((res.compute_units_consumed, tx_bytes, res.return_data.data))\n}\n",
        "    Ok((res.compute_units_consumed, tx_bytes, res.return_data.data, res.logs))\n}\n\n"
        "fn send_signed_tx(\n"
        "    s: &mut LiteSVM,\n"
        "    ixs: &[Instruction],\n"
        "    signers: &[&Keypair],\n"
        "    cu_limit: u32,\n"
        ") -> Result<(u64, usize, Vec<u8>)> {\n"
        "    let (cu, b, ret, _) = send_signed_tx_logs(s, ixs, signers, cu_limit)?;\n"
        "    Ok((cu, b, ret))\n}\n",
    )

    # 2. Thread runtime cu_limit, mode label, and trace log file into run_genesis_pool
    s = replace_once(
        s,
        "fn run_genesis_pool(\n"
        "    pool_elf: &[u8],\n"
        "    verifier_elf: &[u8],\n"
        "    noop_elf: &[u8],\n"
        "    cache_dir: &Path,\n"
        "    native: bool,\n"
        "    seed: u64,\n"
        ") -> Result<PoolRunOutput> {\n",
        "fn run_genesis_pool(\n"
        "    pool_elf: &[u8],\n"
        "    verifier_elf: &[u8],\n"
        "    noop_elf: &[u8],\n"
        "    cache_dir: &Path,\n"
        "    native: bool,\n"
        "    seed: u64,\n"
        "    asq2_limit: u32,\n"
        "    mode_label: &str,\n"
        "    trace_out: &mut std::fs::File,\n"
        ") -> Result<PoolRunOutput> {\n",
    )
    s = replace_once(
        s,
        "    cb.compute_unit_limit = STRICT_LIMIT as u64;",
        "    cb.compute_unit_limit = asq2_limit as u64;",
    )
    s = replace_once(
        s,
        "        let (cu, tx_bytes, ret_data) =\n"
        "            send_signed_tx(&mut s, &[carrier_ix.clone(), pool_ix.clone()], &[signer()], STRICT_LIMIT)?;\n"
        "        ensure!(cu <= STRICT_LIMIT as u64, \"{case_name}: CU {cu} > {STRICT_LIMIT}\");\n",
        "        let (cu, tx_bytes, ret_data, logs) =\n"
        "            send_signed_tx_logs(&mut s, &[carrier_ix.clone(), pool_ix.clone()], &[signer()], asq2_limit)?;\n"
        "        ensure!(cu <= asq2_limit as u64, \"{case_name}: CU {cu} > {asq2_limit}\");\n"
        "        {\n"
        "            use std::io::Write;\n"
        "            writeln!(trace_out, \"{mode_label} {case_name} {cu}\")?;\n"
        "            for line in &logs {\n"
        "                writeln!(trace_out, \"{line}\")?;\n"
        "            }\n"
        "            writeln!(trace_out, \"END_CASE\")?;\n"
        "        }\n",
    )
    s = replace_once(
        s,
        "    let sol = run_genesis_pool(&pool_elf, &verifier_elf, &noop_elf, &cache_dir, true, 0x2026_1220_0001)?;\n"
        "    let spl = run_genesis_pool(&pool_elf, &verifier_elf, &noop_elf, &cache_dir, false, 0x2026_1220_0002)?;\n",
        "    let mode_label = args.get(6).map(|s| s.as_str()).unwrap_or(\"baseline\");\n"
        "    let asq2_limit: u32 = args.get(7).and_then(|s| s.parse().ok()).unwrap_or(STRICT_LIMIT);\n"
        "    let trace_path = args.get(8).map(|s| s.as_str()).unwrap_or(\"measurements.txt\");\n"
        "    let mut trace_file = std::fs::OpenOptions::new().create(true).append(true).open(trace_path)?;\n"
        "    let sol = run_genesis_pool(&pool_elf, &verifier_elf, &noop_elf, &cache_dir, true, 0x2026_1220_0001, asq2_limit, mode_label, &mut trace_file)?;\n"
        "    let spl = run_genesis_pool(&pool_elf, &verifier_elf, &noop_elf, &cache_dir, false, 0x2026_1220_0002, asq2_limit, mode_label, &mut trace_file)?;\n",
    )
    s = replace_once(
        s,
        "    ensure!(peak_asq2 <= STRICT_LIMIT as u64);\n",
        "    ensure!(peak_asq2 <= asq2_limit as u64);\n",
    )

    dst_path.parent.mkdir(parents=True, exist_ok=True)
    dst_path.write_text(s)
    print(f"Wrote {dst_path}")


if __name__ == "__main__":
    main()
