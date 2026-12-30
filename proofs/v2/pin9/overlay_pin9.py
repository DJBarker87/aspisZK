#!/usr/bin/env python3
"""V2-PIN-9 source overlay on top of V2-PIN-8.

V2-PIN-9 = V2-PIN-8 + REDBL `mod_both` (`red_u64` and `red1` in
`crates/aspis-core/src/field/quintic.rs` become `(x % P_U64) as u32`;
`OOD_MAX_ATTEMPTS` stays 16) + versioned V2-PIN-9 adapter bindings (`v9`).

Nothing else changes in the protocol. Pool, Registry, and Upload sources are
never touched and remain byte-identical to V2-PIN-7 and V2-PIN-8.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "pin24"))
import overlay as pin8_ov  # noqa: E402

# Deterministic V2-PIN-9 bindings (same scheme as V2-PIN-8, version "v9").
PIN9_UNSALTED_PROFILE = sha256(b"aspis:v2-pin9:nksplit:f5w24:unsalted:profile-binding:v9").digest()
PIN9_UNSALTED_RELEASE = sha256(b"aspis:v2-pin9:nksplit:f5w24:unsalted:release-binding:v9").digest()
PIN9_SALTED_PROFILE = sha256(b"aspis:v2-pin9:nksplit:f5w24:profile-binding:v9").digest()
PIN9_SALTED_RELEASE = sha256(b"aspis:v2-pin9:nksplit:f5w24:release-binding:v9").digest()

# Pinned V2-PIN-9 production WASM SRI (`v2_browser_wallet_bg.wasm`, 2,305,599 bytes, e53e83b8).
PIN9_WASM_INTEGRITY = "sha256-5T6DuFNRK1nFaF2X22n04ZJ32EVxsTEgvOofSOBToLM="

ORIG_RED1 = """/// Exact single-fold reduction for any `x < P * 2^31` (holds for all raw outputs < 500 * P).
#[inline(always)]
pub const fn red1(x: u64) -> u32 {
    let v = fold_m31(x);
    (if v >= P_U64 { v - P_U64 } else { v }) as u32
}"""

ORIG_RED_U64 = """/// Exact reduction for any `x: u64`.
#[inline(always)]
pub const fn red_u64(x: u64) -> u32 {
    let v = fold_m31(fold_m31(x));
    (if v >= P_U64 { v - P_U64 } else { v }) as u32
}"""

MOD_RED1 = """/// Constant-instruction remainder reduction (`mod64` on sBPF v3) for any `x: u64`.
#[inline(always)]
pub const fn red1(x: u64) -> u32 {
    (x % P_U64) as u32
}"""

MOD_RED_U64 = """/// Constant-instruction remainder reduction (`mod64` on sBPF v3) for any `x: u64`.
#[inline(always)]
pub const fn red_u64(x: u64) -> u32 {
    (x % P_U64) as u32
}"""

fmt_u8_32 = pin8_ov.fmt_u8_32
once = pin8_ov.once


def patch_quintic(root: Path) -> Path:
    p = root / "crates/aspis-core/src/field/quintic.rs"
    s = p.read_text()
    s = once(s, ORIG_RED1, MOD_RED1, "quintic.rs red1")
    s = once(s, ORIG_RED_U64, MOD_RED_U64, "quintic.rs red_u64")
    p.write_text(s)
    return p


def patch_adapter_bindings(root: Path) -> Path | None:
    p = root / "programs/r1-cost-probe/src/r1_pool_adapter_w24.rs"
    if not p.is_file():
        return None
    s = p.read_text()
    old_block = (
        "// V2-PIN-8 split nullifier key deployment bindings (isolated from V2-PIN-1..7).\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const PROFILE_BINDING: [u8; 32] = {fmt_u8_32(pin8_ov.PIN8_UNSALTED_PROFILE)};\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const RELEASE_BINDING: [u8; 32] = {fmt_u8_32(pin8_ov.PIN8_UNSALTED_RELEASE)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const PROFILE_BINDING: [u8; 32] = {fmt_u8_32(pin8_ov.PIN8_SALTED_PROFILE)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const RELEASE_BINDING: [u8; 32] = {fmt_u8_32(pin8_ov.PIN8_SALTED_RELEASE)};"
    )
    new_block = (
        "// V2-PIN-9 branchless modular-reduction deployment bindings (isolated from V2-PIN-1..8).\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const PROFILE_BINDING: [u8; 32] = {fmt_u8_32(PIN9_UNSALTED_PROFILE)};\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const RELEASE_BINDING: [u8; 32] = {fmt_u8_32(PIN9_UNSALTED_RELEASE)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const PROFILE_BINDING: [u8; 32] = {fmt_u8_32(PIN9_SALTED_PROFILE)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const RELEASE_BINDING: [u8; 32] = {fmt_u8_32(PIN9_SALTED_RELEASE)};"
    )
    p.write_text(once(s, old_block, new_block, "r1_pool_adapter_w24 PIN-9 bindings"))
    return p


def patch_client_bindings(root: Path, wasm_integrity: str | None) -> list[Path]:
    changed: list[Path] = []
    old_p = fmt_u8_32(pin8_ov.PIN8_SALTED_PROFILE)
    old_r = fmt_u8_32(pin8_ov.PIN8_SALTED_RELEASE)
    new_p = fmt_u8_32(PIN9_SALTED_PROFILE)
    new_r = fmt_u8_32(PIN9_SALTED_RELEASE)

    lp = root / "v2-browser-wallet/src/local_payment_v2.rs"
    if lp.is_file():
        s = lp.read_text()
        s = once(
            s,
            f"pub const DEFAULT_PROFILE: [u8; 32] = {old_p};\n"
            f"pub const DEFAULT_RELEASE: [u8; 32] = {old_r};",
            f"pub const DEFAULT_PROFILE: [u8; 32] = {new_p};\n"
            f"pub const DEFAULT_RELEASE: [u8; 32] = {new_r};",
            "local_payment_v2 PIN-9 bindings",
        )
        lp.write_text(s)
        changed.append(lp)

    sp = root / "v2-wallet-service/src/bin/setup_v2.rs"
    if sp.is_file():
        s = sp.read_text()
        s = once(
            s,
            f"const PROFILE: [u8; 32] = {old_p};\n"
            f"const RELEASE: [u8; 32] = {old_r};",
            f"const PROFILE: [u8; 32] = {new_p};\n"
            f"const RELEASE: [u8; 32] = {new_r};",
            "setup_v2 PIN-9 bindings",
        )
        sp.write_text(s)
        changed.append(sp)

    rp = root / "v2-wallet-service/src/bin/relayer_v2.rs"
    if rp.is_file():
        s = rp.read_text()
        s = once(
            s,
            f"const DEFAULT_PROFILE: [u8; 32] = {old_p};\n"
            f"const DEFAULT_RELEASE: [u8; 32] = {old_r};",
            f"const DEFAULT_PROFILE: [u8; 32] = {new_p};\n"
            f"const DEFAULT_RELEASE: [u8; 32] = {new_r};",
            "relayer_v2 PIN-9 bindings",
        )
        rp.write_text(s)
        changed.append(rp)

    if wasm_integrity is not None:
        fw = root / "v2-browser-wallet/web/flow-worker.js"
        if fw.is_file():
            txt = fw.read_text()
            m = re.search(r"WASM_INTEGRITY='sha256-[A-Za-z0-9+/=_]+'", txt)
            if not m:
                raise ValueError("missing WASM_INTEGRITY in flow-worker.js")
            txt = txt[: m.start()] + f"WASM_INTEGRITY='{wasm_integrity}'" + txt[m.end() :]
            fw.write_text(txt)
            changed.append(fw)

    return changed


def patch_harness_bindings(root: Path) -> list[Path]:
    changed: list[Path] = []
    bins = root / "stage/proofs/emission/r1-cost-probe/src/bin"
    if not bins.is_dir():
        return changed
    old_p = f"const PROFILE: [u8; 32] = {fmt_u8_32(pin8_ov.PIN8_SALTED_PROFILE)};"
    old_r = f"const RELEASE: [u8; 32] = {fmt_u8_32(pin8_ov.PIN8_SALTED_RELEASE)};"
    new_p = f"const PROFILE: [u8; 32] = {fmt_u8_32(PIN9_SALTED_PROFILE)};"
    new_r = f"const RELEASE: [u8; 32] = {fmt_u8_32(PIN9_SALTED_RELEASE)};"
    for p in sorted(bins.glob("*.rs")):
        s = p.read_text()
        t = s
        if old_p in t:
            t = once(t, old_p, new_p, f"{p.name} PROFILE")
        if old_r in t:
            t = once(t, old_r, new_r, f"{p.name} RELEASE")
        if t != s:
            p.write_text(t)
            changed.append(p)
    return changed


def apply(root: Path, mode: str, wasm_integrity: str | None = PIN9_WASM_INTEGRITY) -> list[Path]:
    assert mode in ("verifier-pool", "sbf-n", "prover", "client", "harness")
    changed: list[Path] = []
    changed.append(patch_quintic(root))
    if mode in ("verifier-pool", "sbf-n", "client", "harness"):
        ad = patch_adapter_bindings(root)
        if ad is not None:
            changed.append(ad)
    if mode == "client":
        changed.extend(patch_client_bindings(root, wasm_integrity))
    if mode == "harness":
        changed.extend(patch_harness_bindings(root))
    for path in changed:
        print(sha256(path.read_bytes()).hexdigest(), "", path.relative_to(root).as_posix())
    return changed


def main() -> None:
    ap = argparse.ArgumentParser(description="Apply V2-PIN-9 overlay to a V2-PIN-8 source tree.")
    ap.add_argument("tree", type=Path)
    ap.add_argument("mode", choices=("verifier-pool", "sbf-n", "prover", "client", "harness"))
    ap.add_argument("--wasm-integrity", default=PIN9_WASM_INTEGRITY)
    ap.add_argument("--skip-wasm-integrity", action="store_true")
    args = ap.parse_args()
    sri = None if args.skip_wasm_integrity else args.wasm_integrity
    apply(args.tree, args.mode, wasm_integrity=sri)


if __name__ == "__main__":
    main()
