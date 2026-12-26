#!/usr/bin/env python3
"""Create v2_devnet6_helper.rs (V2-PIN-6) from the committed V2-PIN-5 devnet helper.

usage: patch_helper_pin6.py DEVNET5_HELPER.rs OUT.rs

V2-PIN-6 adds `expiry_slot : u32` to both payment statements (the former zero pad at bytes 312..315 of the
316-byte statement). The only change to the helper is that `prove_payment` reads a required `expiry_slot`
request field and writes it into the two statement literals; the proof-cache file name changes with the pin
so a V2-PIN-5 proof cannot be picked up. Every edit asserts the exact V2-PIN-5 text it replaces.
"""
import sys
from pathlib import Path


def rep(s: str, old: str, new: str, count: int = 1) -> str:
    assert s.count(old) == count, (old, s.count(old))
    return s.replace(old, new)


def main() -> None:
    s = Path(sys.argv[1]).read_text()
    s = rep(s, "//! Host-side Rust helper for Aspis V2-PIN-5R deployment, lifecycle, and recovery tooling.",
            "//! Host-side Rust helper for Aspis V2-PIN-6 deployment, lifecycle, and recovery tooling.\n"
            "//! (V2-PIN-6: `prove_payment` takes the payment `expiry_slot`; otherwise the V2-PIN-5R helper.)")
    s = rep(s,
            '    let pay_amount = q["amount"].as_u64().ok_or_else(|| anyhow!("missing amount"))? as u32;\n    let asset_id = M31(q["asset_id"]',
            '    let pay_amount = q["amount"].as_u64().ok_or_else(|| anyhow!("missing amount"))? as u32;\n'
            '    let expiry_slot: u32 = u32::try_from(q["expiry_slot"].as_u64().ok_or_else(|| anyhow!("missing expiry_slot"))?)\n'
            '        .map_err(|_| anyhow!("expiry_slot above u32::MAX"))?;\n'
            '    let asset_id = M31(q["asset_id"]')
    s = rep(s, "        let pub_w = WithdrawalPublic24 {\n", "        let pub_w = WithdrawalPublic24 {\n            expiry_slot,\n")
    s = rep(s, "        let pub_t = PrivateTransferPublic24 {\n", "        let pub_t = PrivateTransferPublic24 {\n            expiry_slot,\n")
    s = rep(s, 'format!("v2pin5r-ops-{}.bin"', 'format!("v2pin6-ops-{}.bin"')
    Path(sys.argv[2]).write_text(s)


if __name__ == "__main__":
    main()
