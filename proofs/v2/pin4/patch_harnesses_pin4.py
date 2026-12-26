#!/usr/bin/env python3
"""Adapt scratch harness copies (`f5h_diff.rs`, `v2_record_fixture.rs`,
`f5w24_matrix.rs`, `v2_record_negative.rs`, `v2_worst_cu.rs`) for V2-PIN-4
candidate (Option D1 / `B1_packed` of `SALT-OPTIONS.md`).

Reuses `pin3/patch_harnesses_pin3.py` and then updates:
- `f5h_diff.rs` step `6d` perturbation list to cover all active Option D1 salt
  squeeze, domain-absorb, and sentinel cells (rows 427, 464, 475, 476, 492,
  508, 512, 523, 524, 444, 460, 1019);
- `PROFILE` and `RELEASE` bindings in `f5w24_matrix.rs`, `v2_record_negative.rs`,
  and `v2_worst_cu.rs` from V2-PIN-3 to V2-PIN-4 (`a76c5825...` / `24b80457...`).

Applies ONLY to copied harnesses inside a scratch build directory so all frozen
V2-PIN-1 / V2-PIN-2 / V2-PIN-3 files remain byte-identical.
"""
from __future__ import annotations

import importlib.util
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PIN3_MOD_PATH = HERE.parent / "pin3" / "patch_harnesses_pin3.py"

spec = importlib.util.spec_from_file_location("patch_harnesses_pin3", PIN3_MOD_PATH)
pin3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pin3)

PIN3_PROFILE_RELEASE = pin3.PIN3_PROFILE_RELEASE
PIN4_PROFILE_RELEASE = """const PROFILE: [u8; 32] = [
    0xa7, 0x6c, 0x58, 0x25, 0x64, 0x31, 0xfa, 0x20, 0x9a, 0xfa, 0xf1, 0xd7, 0x48, 0xf7, 0x69, 0x35,
    0xb4, 0xad, 0x51, 0x1e, 0xb6, 0xbe, 0x68, 0x61, 0x8e, 0x31, 0xd5, 0xb9, 0xd8, 0x02, 0xac, 0x54,
];
const RELEASE: [u8; 32] = [
    0x24, 0xb8, 0x04, 0x57, 0xb2, 0x13, 0x0e, 0xc7, 0x78, 0xfa, 0x24, 0x9c, 0xd1, 0x76, 0xb7, 0x8b,
    0x9f, 0xe3, 0x2c, 0xb7, 0x76, 0xc2, 0x43, 0xf3, 0x04, 0x14, 0x92, 0xa8, 0x97, 0x31, 0x91, 0xe5,
];"""


def rep_once(s: str, old: str, new: str, label: str) -> str:
    if new and new in s:
        return s
    cnt = s.count(old)
    assert cnt == 1, f"{label}: expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def patch_f5h_diff_pin4(p: Path) -> None:
    pin3.patch_f5h_diff(p)
    s = p.read_text()
    s = rep_once(
        s,
        """        // 6d. Forged trace cells on Faerie Gold salt and sentinel rows (427, 444, 460, 492, 508, 1019)
        // break AIR constraints (each cell addresses an active salt or sentinel lane, not zero-padded lanes).
        for (label, row, col) in [
            ("nullifier_cap_head_427", 427usize, 14usize),
            ("nullifier_cap_tail_427", 427usize, 18usize),
            ("change_salt_head_492", 492usize, 10usize),
            ("change_salt_tail_508", 508usize, 0usize),
            ("recipient_salt_head_444", 444usize, 10usize),
            ("recipient_salt_tail_460", 460usize, 0usize),
            ("sentinel_in_cm9_1019", 1019usize, 0usize),
            ("sentinel_in_inv_1019", 1019usize, 1usize),
            ("sentinel_out_cm9_1019", 1019usize, 2usize),
            ("sentinel_out_inv_1019", 1019usize, 3usize),
        ] {""",
        """        // 6d. Forged trace cells on Option D1 parallel salt-squeeze, domain-absorb,
        // note-absorb, and sentinel rows (427, 464, 475, 476, 492, 508, 512, 523, 524, 444, 460, 1019).
        for (label, row, col) in [
            ("nullifier_state_lane0_427", 427usize, 0usize),
            ("nullifier_state_lane14_427", 427usize, 14usize),
            ("chg_salt_carry_in_464", 464usize, 0usize),
            ("chg_salt_dom_absorb_476", 476usize, 0usize),
            ("chg_salt_out_head_475", 475usize, 10usize),
            ("chg_salt_out_tail_475", 475usize, 0usize),
            ("change_salt_head_492", 492usize, 10usize),
            ("change_salt_tail_508", 508usize, 0usize),
            ("rec_salt_carry_in_512", 512usize, 0usize),
            ("rec_salt_dom_absorb_524", 524usize, 0usize),
            ("rec_salt_out_head_523", 523usize, 10usize),
            ("rec_salt_out_tail_523", 523usize, 0usize),
            ("recipient_salt_head_444", 444usize, 10usize),
            ("recipient_salt_tail_460", 460usize, 0usize),
            ("sentinel_in_cm9_1019", 1019usize, 0usize),
            ("sentinel_in_inv_1019", 1019usize, 1usize),
            ("sentinel_out_cm9_1019", 1019usize, 2usize),
            ("sentinel_out_inv_1019", 1019usize, 3usize),
        ] {""",
        "f5h_diff step 6d Option D1 cells",
    )
    p.write_text(s)


def patch_bindings_pin4(p: Path, pin3_fn) -> None:
    pin3_fn(p)
    s = p.read_text()
    s = rep_once(s, PIN3_PROFILE_RELEASE, PIN4_PROFILE_RELEASE, f"{p.name} PIN-4 bindings")
    p.write_text(s)


DISPATCH = [
    ("f5h_diff.rs", patch_f5h_diff_pin4, "V2-PIN-4 Option D1 differential + negatives"),
    ("v2_record_fixture.rs", pin3.patch_record_fixture, "V2-PIN-4 Option D1 derived salts + prover timing"),
    ("f5w24_matrix.rs", lambda p: patch_bindings_pin4(p, pin3.patch_matrix), "V2-PIN-4 Option D1 matrix"),
    ("v2_record_negative.rs", lambda p: patch_bindings_pin4(p, pin3.patch_record_negative), "V2-PIN-4 Option D1 record negative"),
    ("v2_worst_cu.rs", lambda p: patch_bindings_pin4(p, pin3.patch_worst_cu), "V2-PIN-4 Option D1 worst CU"),
]


def main() -> None:
    targets = [Path(a) for a in sys.argv[1:]]
    assert targets, "usage: patch_harnesses_pin4.py <dir_or_file>..."
    for target in targets:
        if target.is_file():
            for name, fn, msg in DISPATCH:
                if target.name == name:
                    fn(target)
                    print(f"Patched {target} for {msg}")
            continue
        for name, fn, msg in DISPATCH:
            p = target / name
            if p.exists():
                fn(p)
                print(f"Patched {p} for {msg}")


if __name__ == "__main__":
    main()
