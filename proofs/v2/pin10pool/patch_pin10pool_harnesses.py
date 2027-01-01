#!/usr/bin/env python3
"""Derive POOLCAP-aware probe, stack-probe, and upgrade-rehearsal harnesses from
the PIN-9 / swapgates harnesses by appending the deposit-limits PDA to `AS2D`.
"""
from __future__ import annotations

from pathlib import Path
import sys


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"{label}: expected 1 match, found {n}")
    return text.replace(old, new, 1)


def patch_probes(src: Path, out: Path) -> None:
    t = src.read_text()
    helper = (
        'const LIMITS_SEED: &[u8] = b"aspis-deposit-limits";\n'
        'fn cap_fix_as2d(ixs: &[Instruction]) -> Vec<Instruction> {\n'
        '    ixs.iter().map(|ix| {\n'
        '        let mut ix = ix.clone();\n'
        '        if ix.program_id == addr(POOL) && ix.data.len() >= 4 && &ix.data[..4] == b"AS2D" {\n'
        '            let master = Pubkey::new_from_array(ix.accounts[0].pubkey.to_bytes());\n'
        '            let lim = Pubkey::find_program_address(&[LIMITS_SEED, master.as_ref()], &POOL).0;\n'
        '            ix.accounts.push(meta(lim, false, false));\n'
        '        }\n'
        '        ix\n'
        '    }).collect()\n'
        '}\n\n'
    )
    t = once(t, "fn send_signed_tx(", helper + "fn send_signed_tx(", "probes helper")
    t = once(
        t,
        "    let config = v1::TransactionConfig::empty()",
        "    let fixed = cap_fix_as2d(ixs);\n    let ixs = &fixed[..];\n    let config = v1::TransactionConfig::empty()",
        "probes send_signed_tx",
    )
    out.write_text(t)
    print("wrote", out)


def patch_stack_probe(src: Path, out: Path) -> None:
    t = src.read_text()
    helper = (
        'const LIMITS_SEED: &[u8] = b"aspis-deposit-limits";\n'
        'fn cap_fix_as2d(ixs: &[Instruction]) -> Vec<Instruction> {\n'
        '    ixs.iter().map(|ix| {\n'
        '        let mut ix = ix.clone();\n'
        '        if ix.program_id == addr(POOL) && ix.data.len() >= 4 && &ix.data[..4] == b"AS2D" {\n'
        '            let master = Pubkey::new_from_array(ix.accounts[0].pubkey.to_bytes());\n'
        '            let lim = Pubkey::find_program_address(&[LIMITS_SEED, master.as_ref()], &POOL).0;\n'
        '            ix.accounts.push(meta(lim, false, false));\n'
        '        }\n'
        '        ix\n'
        '    }).collect()\n'
        '}\n\n'
    )
    t = once(t, "fn send_traced(", helper + "fn send_traced(", "stack helper")
    t = once(
        t,
        "    let config = v1::TransactionConfig::empty()",
        "    let fixed = cap_fix_as2d(ixs);\n    let ixs = &fixed[..];\n    let config = v1::TransactionConfig::empty()",
        "stack send_traced",
    )
    out.write_text(t)
    print("wrote", out)


def patch_upgrade(src: Path, out: Path) -> None:
    """Adapt v2_swap_upgrade.rs so Phase 2 runs on the upgraded POOLCAP+swap ELF with
    NO limits account ever created:
    - verifies old PIN-9 deposit account list is rejected on `upg` immediately after upgrade,
    - appends the uninitialised limits PDA to Phase 2 `AS2D` calls on `upg` only,
    - runs Phase 2 checkpoints and spends with NO limits account, verifying byte-identical
      state to the PIN-9 control instance across every Pool account.
    """
    t = src.read_text()
    t = once(
        t,
        'const STRICT_LIMIT: u32 = 1_299_999;',
        'const STRICT_LIMIT: u32 = 1_299_999;\nconst LIMITS_SEED: &[u8] = b"aspis-deposit-limits";\n'
        'fn limits_pda(master: &Pubkey) -> Pubkey {\n'
        '    Pubkey::find_program_address(&[LIMITS_SEED, master.as_ref()], &POOL).0\n'
        '}',
        "upgrade limits_pda",
    )
    # In do_deposit_both: on phase == 2, verify old PIN-9 account list fails on `upg`,
    # then append the uninitialised limits PDA to `upg`'s instruction only.
    old_dep_send = (
        "        let (c_cu, _) = send_signed_tx(ctrl, &[ix.clone()], &signers_vec, STRICT_LIMIT)?;\n"
        "        let (u_cu, _) = send_signed_tx(upg, &[ix], &signers_vec, STRICT_LIMIT)?;"
    )
    new_dep_send = (
        "        let (c_cu, _) = send_signed_tx(ctrl, &[ix.clone()], &signers_vec, STRICT_LIMIT)?;\n"
        "        let mut u_ix = ix;\n"
        "        if phase == 2 {\n"
        "            // Old PIN-9 deposit account list (without limits PDA) must fail on upgraded Pool\n"
        "            ensure!(send_signed_tx(upg, &[u_ix.clone()], &signers_vec, STRICT_LIMIT).is_err(),\n"
        "                \"{label}: upgraded Pool unexpectedly accepted PIN-9 deposit list without limits PDA\");\n"
        "            // Confirm limits PDA does not exist (no limits account created)\n"
        "            ensure!(upg.get_account(&addr(limits_pda(&master_key))).is_none(),\n"
        "                \"{label}: limits PDA unexpectedly exists\");\n"
        "            u_ix.accounts.push(meta(limits_pda(&master_key), false, false));\n"
        "        }\n"
        "        let (u_cu, _) = send_signed_tx(upg, &[u_ix], &signers_vec, STRICT_LIMIT)?;"
    )
    t = once(t, old_dep_send, new_dep_send, "upgrade do_deposit_both")
    # Also ensure ExtendProgram computes the exact growth dynamically (313,712 -> 326,968 = +13,256 B)
    # Check if perform_inplace_upgrade already computes delta dynamically; let's verify!
    out.write_text(t)
    print("wrote", out)


def main() -> None:
    if len(sys.argv) != 5:
        raise SystemExit("usage: patch_pin10pool_harnesses.py <v2_pin6_probes.rs> <v2_swap_stack_probe.rs> <v2_swap_upgrade.rs> <out_bin_dir>")
    p_probes, p_stack, p_upg, out_dir = map(Path, sys.argv[1:])
    patch_probes(p_probes, out_dir / "v2_pin10pool_probes.rs")
    patch_stack_probe(p_stack, out_dir / "v2_pin10pool_stack_probe.rs")
    patch_upgrade(p_upg, out_dir / "v2_pin10pool_upgrade.rs")


if __name__ == "__main__":
    main()
