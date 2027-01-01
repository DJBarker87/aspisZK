#!/usr/bin/env python3
"""Build a standalone differential-test crate comparing V2-PIN-9 (`sbpf-mod64-fold` off)
with FOLDPIN (`sbpf-mod64-fold` on) from the exact same `overlay_foldpin.py` output.

usage: make_diff_foldpin.py PIN9_ROOT OUT_DIR

Compiles with `[profile.release] overflow-checks = true` so any u64 wrap in a lazy
accumulator panics immediately.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLDSAVE = HERE.parent / "foldsave"

CORE_CARGO = "crates/aspis-core/Cargo.toml"
PROBE_CARGO = "crates/aspis-r1-cost-probe/Cargo.toml"
VERIFIER_CARGO = "programs/r1-cost-probe/Cargo.toml"
Q = "crates/aspis-core/src/field/quintic.rs"
D = "crates/aspis-core/src/field/decic.rs"
F = "crates/aspis-core/src/field.rs"
O = "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"


def extract_cfg_fn(src: str, name: str, want_feature: bool) -> str:
    """Extract either the `not(feature = "sbpf-mod64-fold")` or `feature = "sbpf-mod64-fold"` copy."""
    marker = 'cfg(feature = "sbpf-mod64-fold")' if want_feature else 'cfg(not(feature = "sbpf-mod64-fold"))'
    pos = 0
    while True:
        idx = src.find(f"fn {name}", pos)
        if idx == -1:
            raise SystemExit(f"fn {name} (want_feature={want_feature}) not found")
        win_start = max(0, idx - 200)
        window = src[win_start:idx]
        if marker in window:
            start = idx
            depth = 0
            i = src.index("{", src.index(")", start))
            while True:
                c = src[i]
                depth += c == "{"
                depth -= c == "}"
                i += 1
                if depth == 0:
                    return src[start:i]
        pos = idx + 1


def strip_cfg_for_mode(src: str, enabled: bool) -> str:
    """Rewrite `feature = "sbpf-mod64-fold"` to `all()` or `any()` so both versions live in one crate."""
    if enabled:
        return src.replace('feature = "sbpf-mod64-fold"', "all()")
    return src.replace('feature = "sbpf-mod64-fold"', "any()")


def m31_bodies(field_src: str, enabled: bool) -> str:
    red = extract_cfg_fn(field_src, "reduce_u64", enabled).replace("fn reduce_u64", "pub fn reduce_u64")
    add = re.search(
        r'#\[cfg\(not\(feature = "r0-r91-audit"\)\)\]\s*\{(.*?)\n        \}',
        field_src[field_src.index("pub fn add(self, rhs: M31)") :],
        re.S,
    ).group(1)
    sub = re.search(
        r'#\[cfg\(not\(feature = "r0-r91-audit"\)\)\]\s*\{(.*?)\n        \}',
        field_src[field_src.index("pub fn sub(self, rhs: M31)") :],
        re.S,
    ).group(1)
    return (
        "pub const P: u32 = 0x7fff_ffff;\n"
        "#[inline(always)]\n"
        + red
        + "\n"
        + "pub fn add(a: u32, b: u32) -> u32 { let r = { "
        + add.replace("self.0", "a").replace("rhs.0", "b")
        + " }; r.0 }\n"
        + "pub fn sub(a: u32, b: u32) -> u32 { let r = { "
        + sub.replace("self.0", "a").replace("rhs.0", "b")
        + " }; r.0 }\n"
        + "#[derive(Clone, Copy)] pub struct M31(pub u32);\n"
    )


def write_version(overlaid: Path, out: Path, tag: str, enabled: bool) -> None:
    d = out / "src" / tag
    (d / "field").mkdir(parents=True)
    (d / "field" / "quintic.rs").write_text(strip_cfg_for_mode((overlaid / Q).read_text(), enabled))
    shutil.copy(overlaid / D, d / "field" / "decic.rs")
    (d / "field.rs").write_text("pub use crate::M31;\npub mod quintic;\npub mod decic;\n")
    lane = extract_cfg_fn((overlaid / O).read_text(), "lane_vals_f", enabled).replace(
        "fn lane_vals_f", "pub fn lane_vals_f"
    )
    (d / "lane.rs").write_text(
        "use super::field::quintic::{fold_m31, red_u64, Quintic as F, P_U64};\n"
        "pub const QUERIES: usize = 21;\npub const OPENING_BYTES: usize = 928;\n" + lane + "\n"
    )
    (d / "m31.rs").write_text(m31_bodies((overlaid / F).read_text(), enabled))
    (out / "src" / f"{tag}.rs").write_text("pub mod field;\npub mod lane;\npub mod m31;\n")


EXTRA_EDGE_TEST = """

#[test]
fn foldpin_u64_edges_and_tight_margin() {
    use cand::field::quintic as cq;
    use pin9::field::quintic as pq;
    let p64 = P as u64;
    let edges: &[u64] = &[
        0, 1, 2, 3,
        p64 - 2, p64 - 1, p64, p64 + 1, p64 + 2,
        2 * p64 - 1, 2 * p64, 2 * p64 + 1,
        (1u64 << 31) - 1, 1u64 << 31, (1u64 << 31) + 1,
        (1u64 << 32) - 1, 1u64 << 32, (1u64 << 32) + 1,
        (p64 << 31) - 1, p64 << 31, (p64 << 31) + 1,
        4 * p64 * p64 + 7 * (p64 - 1),
        4 * p64 * p64 + 8 * (p64 - 1), // 2^64 - 12
        (1u64 << 63) - 1, 1u64 << 63,
        u64::MAX - 12, u64::MAX - 11, u64::MAX - 1, u64::MAX,
    ];
    for &x in edges {
        assert_eq!(pin9::m31::reduce_u64(x), cand::m31::reduce_u64(x), "reduce_u64 edge {x}");
        assert_eq!(pq::red_u64(x), cq::red_u64(x), "red_u64 edge {x}");
        assert_eq!(pq::fold_m31(x) % p64, cq::fold_m31(x) % p64, "fold_m31 residue edge {x}");
        assert!(cq::fold_m31(x) < p64, "fold_m31 canonical edge {x}");
        assert!(cq::fold_m31(x) <= pq::fold_m31(x), "fold_m31 monotone edge {x}");
    }
    // Tightest study bound: limbs = P (even one past canonical) with canonical addend P - 1 -> r3 + add = 2^64 - 12.
    let all_p_pin9 = pq::Quintic([P; 5]);
    let all_p_cand = cq::Quintic([P; 5]);
    let all_pm1_pin9 = pq::Quintic([P - 1; 5]);
    let all_pm1_cand = cq::Quintic([P - 1; 5]);
    assert_eq!(
        all_p_pin9.mul_add(all_p_pin9, all_pm1_pin9).0,
        all_p_cand.mul_add(all_p_cand, all_pm1_cand).0,
        "tight margin r3 + add = 2^64 - 12"
    );
    assert_eq!(all_p_pin9.mul(all_p_pin9).0, all_p_cand.mul(all_p_cand).0, "all-P mul");
    assert_eq!(all_p_pin9.square().0, all_p_cand.square().0, "all-P square");
}
"""


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    pin9, out = Path(sys.argv[1]), Path(sys.argv[2])
    if out.exists():
        shutil.rmtree(out)
    (out / "src").mkdir(parents=True)
    with tempfile.TemporaryDirectory() as td:
        overlaid = Path(td)
        for rel in (CORE_CARGO, PROBE_CARGO, VERIFIER_CARGO, Q, D, F, O):
            (overlaid / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(pin9 / rel, overlaid / rel)
        subprocess.run([sys.executable, str(HERE / "overlay_foldpin.py"), str(overlaid)], check=True)
        write_version(overlaid, out, "pin9", enabled=False)
        write_version(overlaid, out, "cand", enabled=True)
    (out / "Cargo.toml").write_text(
        '[package]\nname = "foldsave-diff"\nversion = "0.1.0"\nedition = "2021"\n[workspace]\n'
        "[profile.release]\noverflow-checks = true\n"
        '[[test]]\nname = "diff"\npath = "tests/diff.rs"\n'
    )
    (out / "src" / "lib.rs").write_text(
        "#![allow(dead_code, unused_imports, clippy::all)]\n"
        "#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\npub struct M31(pub u32);\n"
        "pub mod pin9;\npub mod cand;\n"
    )
    (out / "tests").mkdir()
    (out / "tests" / "diff.rs").write_text((FOLDSAVE / "diff_main.rs").read_text() + EXTRA_EDGE_TEST)
    print("wrote", out)


if __name__ == "__main__":
    main()
