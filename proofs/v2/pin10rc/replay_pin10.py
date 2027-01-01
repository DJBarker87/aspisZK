#!/usr/bin/env python3
"""Clean-room V2-PIN-10 full Lean replay driver.

Builds every module in the complete V2-PIN-10 dependency closure from empty object
directories inside capped systemd scopes (MemoryHigh=7G, MemoryMax=8G,
MemorySwapMax=0), Lean -j1, per-module `timeout 900` (exit 124 = hang, retried
at most once), with zero reuse of per-lane or historical object caches.
"""

from __future__ import annotations

import argparse
import csv
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

if not __debug__:
    sys.exit("Assertions required")

HERE = Path(__file__).resolve().parent
V2_DIR = HERE.parent
REPO_ROOT = V2_DIR.parent.parent
POOLSWAP_DIR = V2_DIR / "poolswap"
PIN10POOL_DIR = V2_DIR / "pin10pool"
VERCRATE_DIR = V2_DIR / "vercrate"
SOLMATH_LEAN = REPO_ROOT / "crates/solmath-fields/proofs/lean"

sys.path.insert(0, str(PIN10POOL_DIR))
import port_poolcap_cone  # noqa: E402

EXTERNAL_ROOTS = {
    "Init", "Std", "Lean", "Lake", "Mathlib", "Aeneas",
    "Batteries", "Aesop", "Qq", "Plausible", "LeanSearchClient",
    "ImportGraph", "ProofWidgets", "Cli",
}

EXPECTED_POOL_EMIT = {
    "Types.lean": "6c308b5a32868a26ef338a6d21c9a136c71c6c129afdaac24ee54ce74b8080f7",
    "Funs.lean": "194af0ea529a96648e8725827a401eba254005a23503309d60276e7b5113ca40",
    "TypesExternal_Template.lean": "9afe62cd7b5bc622ca929ca1cedf9d6a78362b57760fcf9093e51560559b015c",
    "FunsExternal_Template.lean": "04600884395d7a2f1b3390c229e8ea5de8d99c128334a9aee6c855267880bbdf",
}

EXPECTED_VER_EMIT = {
    "Types.lean": "711667cb627d6870594c5be2433a93486848dcd3ecd749afd087fb7fb5eccf6c",
    "Funs.lean": "5d3503d1319e32e23016243a7f483f15e25357e64f252a8c93b5b8412b9e1713",
    "TypesExternal_Template.lean": "0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910",
    "FunsExternal_Template.lean": "f0d175df3edfd65666b5636e5edb9c6b21f263ce8513a7b2a6f1a066a7fdcba5",
}

SOLMATH_CRATE_MODS = [
    ("solmath_crate", "SolmathFields.Types", SOLMATH_LEAN / "SolmathFields/Types.lean"),
    ("solmath_crate", "SolmathFields.FunsExternal", SOLMATH_LEAN / "SolmathFields/FunsExternal.lean"),
    ("solmath_crate", "SolmathFields.Funs", SOLMATH_LEAN / "SolmathFields/Funs.lean"),
    ("solmath_crate", "Common", SOLMATH_LEAN / "Common.lean"),
    ("solmath_crate", "Field", SOLMATH_LEAN / "Field.lean"),
    ("solmath_crate", "Bytes", SOLMATH_LEAN / "Bytes.lean"),
    ("solmath_crate", "Qm31", SOLMATH_LEAN / "Qm31.lean"),
    ("solmath_crate", "Inv", SOLMATH_LEAN / "Inv.lean"),
    ("solmath_crate", "Quintic", SOLMATH_LEAN / "Quintic.lean"),
    ("solmath_crate", "Decic", SOLMATH_LEAN / "Decic.lean"),
    ("solmath_crate", "Poseidon", SOLMATH_LEAN / "Poseidon.lean"),
    ("poolswap", "poolswap.CratePool", POOLSWAP_DIR / "CratePool.lean"),
    ("poolswap", "poolswap.PoolPermute", POOLSWAP_DIR / "PoolPermute.lean"),
    ("poolswap", "poolswap.PoseidonEquiv", POOLSWAP_DIR / "PoseidonEquiv.lean"),
    ("poolswap", "poolswap.PoseidonEquivPool", POOLSWAP_DIR / "PoseidonEquivPool.lean"),
    ("pin10pool", "pin10pool.As2lFrame", PIN10POOL_DIR / "lean/As2lFrame.lean"),
]

CLIENT_PROOF_PORTS: dict[str, Path] = {
    "RoundProof": PIN10POOL_DIR / "lean/RoundProof.lean",
    "ClientPermutation": PIN10POOL_DIR / "lean/ClientPermutation.lean",
    "QuadRound": PIN10POOL_DIR / "lean/QuadRound.lean",
    "RoundStores": PIN10POOL_DIR / "lean/RoundStores.lean",
    "WriteBlock": PIN10POOL_DIR / "lean/WriteBlock.lean",
}


def _rep_once(text: str, old: str, new: str, label: str) -> str:
    cnt = text.count(old)
    assert cnt == 1, f"{label}: expected 1 match, got {cnt}"
    return text.replace(old, new, 1)


def _port_withdrawal_entry(text: str, label: str, len_var: str, enough_var: str, gate_var: str, disp_var: str) -> str:
    old = (
        "  unfold processor.process_instruction\n"
        f"  rw [lift,bind_ok,clear,bind_ok,height.1,bind_ok,{gate_var},bind_ok]\n"
        f"  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,ite_eq_right {enough_var},\n"
        f"    {disp_var}]"
    )
    old_single = (
        "  unfold processor.process_instruction\n"
        f"  rw [lift, bind_ok, clear, bind_ok, height.1, bind_ok, {gate_var}, bind_ok]\n"
        f"  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_eq_right {enough_var}, {disp_var}]"
    )
    new = (
        "  have hLimGate : ∃ b : Bool, processor.is_set_deposit_limits_gate_v1 ix = .ok b := by\n"
        "    unfold processor.is_set_deposit_limits_gate_v1 deposit_limits.is_set_deposit_limits_instruction_v1\n"
        f"    have hGe : Slice.len ix ≥ 4#usize := by rw [ge_iff_le, UScalar.le_equiv, Slice.len_val]; exact {len_var}\n"
        "    simp only [hGe, ↓reduceIte]\n"
        "    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice\n"
        "      core.slice.index.SliceIndexRangeUsizeSlice.index\n"
        "    dsimp only\n"
        f"    have hCond : 0#usize ≤ 4#usize ∧ (4#usize).val ≤ ix.length := ⟨by decide, {len_var}⟩\n"
        "    simp only [hCond, and_self, ↓reduceIte]\n"
        "    have hFull : core.array.Array.index (core.ops.index.IndexSlice\n"
        "        (core.slice.index.SliceIndexRangeFullSlice U8))\n"
        "        deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_MAGIC () =\n"
        "        .ok deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_MAGIC.to_slice := rfl\n"
        "    rw [bind_ok, hFull, bind_ok, V2.Compose.Linked.Withdrawal.slice_eq_u8_iff_val_eq]\n"
        "    exact ⟨_, rfl⟩\n"
        "  obtain ⟨bLim, hbLim⟩ := hLimGate\n"
        "  unfold processor.process_instruction\n"
        "  rw [lift, bind_ok, clear, bind_ok, hbLim, bind_ok]\n"
        "  cases bLim with\n"
        "  | true =>\n"
        f"    simp only [↓reduceIte, ite_eq_right {enough_var}, {disp_var}, bind_ok]\n"
        "  | false =>\n"
        "    simp only [Bool.false_eq_true, ↓reduceIte]\n"
        f"    rw [height.1, bind_ok, {gate_var}, bind_ok]\n"
        f"    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_eq_right {enough_var}, {disp_var}]"
    )
    if old in text:
        return _rep_once(text, old, new, label)
    return _rep_once(text, old_single, new, label)


def _port_compose4_dispatch(text: str) -> str:
    return _port_withdrawal_entry(text, "compose4.Dispatch", "len", "enough", "gate", "dispatch")


def _port_compose_audit_probe(text: str) -> str:
    old = (
        "theorem stack_required {p sys v cb cl s t es} (run : HistoryW24 p sys v cb cl s t es)\n"
        "    (ne : es ≠ []) :\n"
        "    ∃ sh, processor.runtime_stack_height_v1 = .ok sh ∧\n"
        "      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok sh := by\n"
        "  induction run with\n"
        "  | nil => exact False.elim (ne rfl)\n"
        "  | root step _ _ =>\n"
        "    obtain ⟨a,ix,call,_⟩ := step\n"
        "    exact (process_instruction_complete_dispatch _ _ _ call).1\n"
        "  | fees _ _ _ ih | rollback _ _ _ ih => exact ih ne"
    )
    new = (
        "theorem stack_required {p sys v cb cl s t es} (run : HistoryW24 p sys v cb cl s t es)\n"
        "    (hasNonLimits : ∃ e ∈ es, e ≠ .setLimits) :\n"
        "    ∃ sh, processor.runtime_stack_height_v1 = .ok sh ∧\n"
        "      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok sh := by\n"
        "  induction run with\n"
        "  | nil => obtain ⟨_, hm, _⟩ := hasNonLimits; cases hm\n"
        "  | root step _ ih =>\n"
        "    obtain ⟨e0, hm, hne⟩ := hasNonLimits\n"
        "    simp only [List.mem_cons] at hm\n"
        "    rcases hm with rfl | hm'\n"
        "    · obtain ⟨a, ix, call, _, link⟩ := step\n"
        "      have hNotAs2l : classifyPoolMagic ix ≠ .as2l := by\n"
        "        intro hAs2l\n"
        "        obtain ⟨_, len, disp⟩ := process_instruction_complete_dispatch _ _ _ call\n"
        "        have route := dispatch_pool_instruction_v1_exact _ _ _ len disp\n"
        "        rw [hAs2l] at route link\n"
        "        obtain ⟨⟨⟩, hlim⟩ := route\n"
        "        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := setLimits_calls_exact hlim\n"
        "        obtain ⟨heq, _⟩ := link _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "        exact hne heq\n"
        "      exact (process_instruction_complete_dispatch _ _ _ call).1 hNotAs2l\n"
        "    · exact ih ⟨e0, hm', hne⟩\n"
        "  | fees _ _ _ ih | rollback _ _ _ ih => exact ih hasNonLimits"
    )
    return _rep_once(text, old, new, "compose.AuditProbe:stack_required")


def _port_compose_nonvacuity(text: str) -> str:
    text = _port_withdrawal_entry(text, "compose.NonVacuity:withdrawal_entry", "len", "enough", "gate", "dispatch")
    old = "  obtain ⟨_,eq,_⟩ := stack_required (rt.history r.sample) (by rw [r.events]; simp)"
    new = "  obtain ⟨_,eq,_⟩ := stack_required (rt.history r.sample) ⟨.spend (withdrawal r.keys), by rw [r.events]; simp, by simp⟩"
    return _rep_once(text, old, new, "compose.NonVacuity:no_receipt")


def _port_funds11_nonvacuity(text: str) -> str:
    old_cls = (
        "                        · by_cases h7 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 81#u8 ∧ b3 = 56#u8\n"
        "                          · obtain ⟨rfl, rfl, rfl, rfl⟩ := h7\n"
        "                            have : tag = .asq8 := by simpa [PoolMagic24.bytes] using h.symm\n"
        "                            subst this; rfl\n"
        "                          · simp [PoolMagic24.bytes, h0, h1, h2, h3, h4, h5, h6, h7] at h\n"
        "                            exact False.elim (hNe h.symm)"
    )
    new_cls = (
        "                        · by_cases h7 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 81#u8 ∧ b3 = 56#u8\n"
        "                          · obtain ⟨rfl, rfl, rfl, rfl⟩ := h7\n"
        "                            have : tag = .asq8 := by simpa [PoolMagic24.bytes] using h.symm\n"
        "                            subst this; rfl\n"
        "                          · by_cases h8 : b0 = 65#u8 ∧ b1 = 83#u8 ∧ b2 = 50#u8 ∧ b3 = 76#u8\n"
        "                            · obtain ⟨rfl, rfl, rfl, rfl⟩ := h8\n"
        "                              have : tag = .as2l := by simpa [PoolMagic24.bytes] using h.symm\n"
        "                              subst this; rfl\n"
        "                            · simp [PoolMagic24.bytes, h0, h1, h2, h3, h4, h5, h6, h7, h8] at h\n"
        "                              exact False.elim (hNe h.symm)"
    )
    text = _rep_once(text, old_cls, new_cls, "funds11.NonVacuity:magic_bytes_of_classify")
    text = _port_withdrawal_entry(text, "funds11.NonVacuity:process_instruction_of_dispatch", "hlen", "hEnough", "hGate", "hDisp")
    old_div = (
        "theorem no_poolRoot_of_stack_diverges {p sys cb cl s t es} {spec : VaultCustodySpec p}\n"
        "    (hDiv : processor.runtime_stack_height_v1 = .div)\n"
        "    (run : PhysicalHistoryW24 p sys spec cb cl s t es) : es = [] := by\n"
        "  induction run with\n"
        "  | nil _ => rfl\n"
        "  | @poolRoot _ _ _ _ _ hStep _ _ =>\n"
        "    have hW24 := processAtPhysicalW24_to_processAtW24 hStep\n"
        "    obtain ⟨a, ix, hCall, _⟩ := hW24\n"
        "    obtain ⟨sh, hEq, _⟩ := (process_instruction_complete_dispatch _ _ _ hCall).1\n"
        "    rw [hDiv] at hEq\n"
        "    exact False.elim (ok_not_div hEq.symm)\n"
        "  | nonPool _ _ _ _ ih => exact ih\n"
        "  | fees _ _ _ ih => exact ih\n"
        "  | rollback _ _ _ ih => exact ih"
    )
    new_div = (
        "theorem no_poolRoot_of_stack_diverges {p sys cb cl s t es} {spec : VaultCustodySpec p}\n"
        "    (hDiv : processor.runtime_stack_height_v1 = .div)\n"
        "    (run : PhysicalHistoryW24 p sys spec cb cl s t es) : ∀ e ∈ es, e = .setLimits := by\n"
        "  induction run with\n"
        "  | nil _ => intro _ hm; cases hm\n"
        "  | poolRoot hStep _ ih =>\n"
        "    intro e0 hm\n"
        "    simp only [List.mem_cons] at hm\n"
        "    rcases hm with rfl | hm'\n"
        "    · have hW24 := processAtPhysicalW24_to_processAtW24 hStep\n"
        "      obtain ⟨a, ix, hCall, _, hLink⟩ := hW24\n"
        "      by_cases hAs2l : classifyPoolMagic ix = .as2l\n"
        "      · obtain ⟨_, len, disp⟩ := process_instruction_complete_dispatch _ _ _ hCall\n"
        "        have route := dispatch_pool_instruction_v1_exact _ _ _ len disp\n"
        "        rw [hAs2l] at route hLink\n"
        "        obtain ⟨⟨⟩, hlim⟩ := route\n"
        "        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := setLimits_calls_exact hlim\n"
        "        exact (hLink _ _ _ _ _ _ _ _ _ _ _ _ _ calls).1\n"
        "      · obtain ⟨sh, hEq, _⟩ := (process_instruction_complete_dispatch _ _ _ hCall).1 hAs2l\n"
        "        rw [hDiv] at hEq\n"
        "        exact False.elim (ok_not_div hEq.symm)\n"
        "    · exact ih e0 hm'\n"
        "  | nonPool _ _ _ _ ih => exact ih\n"
        "  | fees _ _ _ ih => exact ih\n"
        "  | rollback _ _ _ ih => exact ih"
    )
    return _rep_once(text, old_div, new_div, "funds11.NonVacuity:no_poolRoot_of_stack_diverges")


def _port_arith_pool_outer(text: str) -> str:
    old_dep = (
        "  | as2d =>\n"
        "    rw [htag] at link route\n"
        "    obtain ⟨r, ⟨⟩, hr, hdep⟩ := route\n"
        "    obtain ⟨inp, l', c', nat', mode', i', exp', plan', pg', len', upd', adj', calls'⟩ :=\n"
        "      deposit_calls_exact hdep\n"
        "    obtain ⟨heq, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls'\n"
        "    cases heq"
    )
    new_dep = (
        "  | as2d =>\n"
        "    rw [htag] at link route\n"
        "    obtain ⟨r, ⟨⟩, hr, hdep⟩ := route\n"
        "    obtain ⟨ca', lim', m0', inp, l', c', nat', mode', i', exp', plan', pg', len', upd', adj', calls'⟩ :=\n"
        "      deposit_calls_exact hdep\n"
        "    obtain ⟨heq, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls'\n"
        "    cases heq\n"
        "  | as2l =>\n"
        "    rw [htag] at link route\n"
        "    obtain ⟨⟨⟩, hlim⟩ := route\n"
        "    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, calls'⟩ := setLimits_calls_exact hlim\n"
        "    obtain ⟨heq, _⟩ := link _ _ _ _ _ _ _ _ _ _ _ _ _ calls'\n"
        "    cases heq"
    )
    return _rep_once(text, old_dep, new_dep, "ArithPoolOuter:actualSpend")


def _port_write_sentinel(text: str) -> str:
    old = (
        "    have mul : aspis_core.field.M31.mul = AspisV2Pool.aspis_core.field.M31.mul := by\n"
        "      with_unfolding_all rfl\n"
        "    obtain ⟨b,hb,cb,eb⟩ := Perm.m31_mul_spec cx cx\n"
        "    obtain ⟨u,hu,cu,eu⟩ : ∃ u, (if (e &&& 1#u32) = 1#u32 then\n"
        "          AspisV2Pool.aspis_core.field.M31.mul a x else Result.ok a) = .ok u ∧ u.val < P24 ∧\n"
        "          (u.val : M24) = a.val * (x.val : M24)^(e.val % 2) := by\n"
        "      split\n"
        "      · next odd =>\n"
        "          have m := congrArg UScalar.val odd\n"
        "          simp at m\n"
        "          rw [m,pow_one]\n"
        "          exact Perm.m31_mul_spec ca cx\n"
        "      next even =>\n"
        "        have m : e.val % 2 ≠ 1 := fun eq => even (UScalar.eq_of_val_eq (by simp [eq]))\n"
        "        rw [show e.val % 2 = 0 by omega,pow_zero,mul_one]\n"
        "        exact ⟨a,rfl,ca,rfl⟩\n"
        "    obtain ⟨y,hy,cy,ey⟩ := power (U32.wrapping_shr e 1#u32) b u cb cu\n"
        "    unfold m31_inv_24_loop at hy\n"
        "    refine ⟨y,?_,cy,?_⟩\n"
        "    · simp only [m31_inv_24_loop.body,h,ite_true,lift,mul,bind_ok,hu,hb]\n"
        "      simpa only [m31_inv_24_loop.body,lift,mul,bind_ok] using hy"
    )
    new = (
        "    obtain ⟨b,hb,cb,eb⟩ := Perm.m31_mul_client_spec cx cx\n"
        "    obtain ⟨u,hu,cu,eu⟩ : ∃ u, (if (e &&& 1#u32) = 1#u32 then\n"
        "          aspis_core.field.M31.mul a x else Result.ok a) = .ok u ∧ u.val < P24 ∧\n"
        "          (u.val : M24) = a.val * (x.val : M24)^(e.val % 2) := by\n"
        "      split\n"
        "      · next odd =>\n"
        "          have m := congrArg UScalar.val odd\n"
        "          simp at m\n"
        "          rw [m,pow_one]\n"
        "          exact Perm.m31_mul_client_spec ca cx\n"
        "      next even =>\n"
        "        have m : e.val % 2 ≠ 1 := fun eq => even (UScalar.eq_of_val_eq (by simp [eq]))\n"
        "        rw [show e.val % 2 = 0 by omega,pow_zero,mul_one]\n"
        "        exact ⟨a,rfl,ca,rfl⟩\n"
        "    obtain ⟨y,hy,cy,ey⟩ := power (U32.wrapping_shr e 1#u32) b u cb cu\n"
        "    unfold m31_inv_24_loop at hy\n"
        "    refine ⟨y,?_,cy,?_⟩\n"
        "    · simp only [m31_inv_24_loop.body,h,ite_true,lift,bind_ok,hu,hb]\n"
        "      simpa only [m31_inv_24_loop.body,lift,bind_ok] using hy"
    )
    return _rep_once(text, old, new, "WriteSentinel:power")


PIN10_EXTRA_PORTS = {
    "compose4.Dispatch": _port_compose4_dispatch,
    "compose.AuditProbe": _port_compose_audit_probe,
    "compose.NonVacuity": _port_compose_nonvacuity,
    "funds11.NonVacuity": _port_funds11_nonvacuity,
    "ArithPoolOuter": _port_arith_pool_outer,
    "WriteSentinel": _port_write_sentinel,
}


def rows(path: Path) -> list[dict[str, str]]:
    with path.open() as fh:
        return list(csv.DictReader(fh, delimiter="\t"))


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha_file(path: Path) -> str:
    return sha_bytes(path.read_bytes())


def rel(mod: str) -> str:
    return mod.replace(".", "/")


def checked(src: Path, digest: str) -> Path:
    got = sha_file(src)
    assert got == digest, f"SHA-256 mismatch for {src}: got {got}, expected {digest}"
    return src


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def parse_imports(text: str) -> list[str]:
    clean = strip_lean_comments(text)
    return re.findall(r"^(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z0-9_.']+)", clean, re.M)


def extract_struct_block(text: str, marker: str) -> str:
    idx = text.index(marker)
    doc_start = text.rfind("/--", 0, idx)
    if doc_start != -1 and text[doc_start:idx].count("\n\n") == 0:
        start = doc_start
    else:
        start = idx
    end = text.find("\n\n", idx)
    if end == -1:
        end = len(text)
    return text[start:end].rstrip() + "\n"


def stage_funs_ns(raw_text: str, old_ns: str, new_ns: str, types_import: str, ext_import: str) -> str:
    old_imp_types = f"public import {old_ns}.Types"
    old_imp_ext = f"public import {old_ns}.FunsExternal"
    old_open_ns = f"namespace {old_ns}"
    old_end_ns = f"end {old_ns}"
    assert raw_text.count(old_imp_types) == 1, old_imp_types
    assert raw_text.count(old_imp_ext) == 1, old_imp_ext
    assert raw_text.count(old_open_ns) == 1, old_open_ns
    assert raw_text.count(old_end_ns) == 1, old_end_ns
    out = raw_text.replace(old_imp_types, f"public import {types_import}", 1)
    out = out.replace(old_imp_ext, f"public import {ext_import}", 1)
    out = out.replace(old_open_ns, f"namespace {new_ns}\nopen {old_ns}", 1)
    out = out.replace(old_end_ns, f"end {new_ns}", 1)
    return out


def stage_pin10_emissions(
    ver_emit: Path,
    pin9_emit: Path,
    dst_dir: Path,
) -> list[tuple[str, str, Path, str, str]]:
    """Verify V2-PIN-10 verifier and PIN-9 prover/client emissions and stage AspisV2{,Prover,Client}Pin8."""
    for fn, digest in EXPECTED_VER_EMIT.items():
        checked(ver_emit / fn, digest)

    expected9 = {}
    for line in (V2_DIR / "pin9/pin9-raw-lean.sha256").read_text().splitlines():
        line = line.strip()
        if line:
            d, r = line.split()
            expected9[r] = d

    def verify_read9(path: Path, key: str) -> str:
        return checked(path, expected9[key]).read_text()

    prv_types_raw = verify_read9(pin9_emit / "prover/emission/raw/AspisV2Prover/Types.lean", "prover/raw/AspisV2Prover/Types.lean")
    prv_funs_raw = verify_read9(pin9_emit / "prover/emission/raw/AspisV2Prover/Funs.lean", "prover/raw/AspisV2Prover/Funs.lean")
    verify_read9(pin9_emit / "prover/emission/raw/AspisV2Prover/TypesExternal_Template.lean", "prover/raw/AspisV2Prover/TypesExternal_Template.lean")
    verify_read9(pin9_emit / "prover/emission/raw/AspisV2Prover/FunsExternal_Template.lean", "prover/raw/AspisV2Prover/FunsExternal_Template.lean")

    cli_types_raw = verify_read9(pin9_emit / "client/raw/AspisV2Client/Types.lean", "client/raw/AspisV2Client/Types.lean")
    cli_funs_raw = verify_read9(pin9_emit / "client/raw/AspisV2Client/Funs.lean", "client/raw/AspisV2Client/Funs.lean")
    verify_read9(pin9_emit / "client/raw/AspisV2Client/TypesExternal_Template.lean", "client/raw/AspisV2Client/TypesExternal_Template.lean")
    verify_read9(pin9_emit / "client/raw/AspisV2Client/FunsExternal_Template.lean", "client/raw/AspisV2Client/FunsExternal_Template.lean")
    _ = prv_types_raw

    staged: list[tuple[str, str, Path, str, str]] = []

    # 1. AspisV2Pin8 (V2-PIN-10 VERCRATE-FULL verifier, staged via stage_vercrate_lean.py)
    subprocess.run(
        [sys.executable, "-B", str(VERCRATE_DIR / "stage_vercrate_lean.py"), str(ver_emit), str(dst_dir)],
        check=True,
    )
    d_ver = dst_dir / "AspisV2Pin8"
    staged.append(("pin10_emit", "AspisV2Pin8.Types", d_ver / "Types.lean", "emit-pin10", "emit-pin10:AspisV2Pin8/Types.lean"))
    staged.append(("pin10_emit", "AspisV2Pin8.Funs", d_ver / "Funs.lean", "emit-pin10", "emit-pin10:AspisV2Pin8/Funs.lean"))

    # 2. AspisV2ProverPin8 (unchanged from PIN-9 1e91640d)
    d_prv = dst_dir / "AspisV2ProverPin8"
    d_prv.mkdir(parents=True, exist_ok=True)
    (d_prv / "Types.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2Prover.Types\n"
        "@[expose] public section\n"
        "namespace AspisV2ProverPin8\n"
        "end AspisV2ProverPin8\n"
    )
    (d_prv / "Funs.lean").write_text(
        stage_funs_ns(prv_funs_raw, "AspisV2Prover", "AspisV2ProverPin8", "AspisV2ProverPin8.Types", "AspisV2Prover.FunsExternal")
    )
    staged.append(("pin10_emit", "AspisV2ProverPin8.Types", d_prv / "Types.lean", "emit-pin9", "emit-pin9:AspisV2ProverPin8/Types.lean"))
    staged.append(("pin10_emit", "AspisV2ProverPin8.Funs", d_prv / "Funs.lean", "emit-pin9", "emit-pin9:AspisV2ProverPin8/Funs.lean"))

    # 3. AspisV2ClientPin8 (unchanged from PIN-9 86239948)
    d_cli = dst_dir / "AspisV2ClientPin8"
    d_cli.mkdir(parents=True, exist_ok=True)
    witness_block = extract_struct_block(
        cli_types_raw,
        "structure aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24",
    )
    (d_cli / "Types.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2Client.Types\n"
        "@[expose] public section\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n"
        "set_option linter.dupNamespace false\n"
        "set_option linter.hashCommand false\n"
        "set_option linter.unusedVariables false\n"
        "set_option linter.style.whitespace false\n"
        "set_option linter.style.setOption false\n"
        "set_option linter.style.longLine false\n"
        "set_option linter.internalConstructors false\n"
        "set_option maxHeartbeats 1000000\n"
        "set_option maxRecDepth 4096\n"
        "namespace AspisV2ClientPin8\n"
        "open AspisV2Client\n\n"
        + witness_block
        + "\nend AspisV2ClientPin8\n"
    )
    (d_cli / "FunsExternal.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2ClientPin8.Types\n"
        "public import AspisV2Client.FunsExternal\n"
        "@[expose] public section\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n"
        "set_option linter.dupNamespace false\n"
        "namespace AspisV2ClientPin8\n"
        "abbrev core.array.iter.IntoIter := @AspisV2Client.core.array.iter.IntoIter\n"
        "abbrev Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter := @AspisV2Client.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter\n"
        "abbrev core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next := @AspisV2Client.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next\n"
        "abbrev core.option.Option.and_then := @AspisV2Client.core.option.Option.and_then\n"
        "protected abbrev Array.Insts.ZeroizeZeroize.zeroize := @AspisV2Client.Array.Insts.ZeroizeZeroize.zeroize\n"
        "protected abbrev zeroize.Zeroize.Blanket.zeroize := @AspisV2Client.zeroize.Zeroize.Blanket.zeroize\n"
        "protected abbrev zeroize.Zeroizing.new := @AspisV2Client.zeroize.Zeroizing.new\n"
        "protected abbrev zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize := @AspisV2Client.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize\n"
        "protected abbrev zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref := @AspisV2Client.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref\n"
        "protected abbrev zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref := @AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref\n"
        "protected noncomputable abbrev core.sync.atomic.compiler_fence := @AspisV2Client.core.sync.atomic.compiler_fence\n"
        "protected noncomputable abbrev alloc.collections.btree.set.BTreeSet.insert := @AspisV2Client.alloc.collections.btree.set.BTreeSet.insert\n"
        "end AspisV2ClientPin8\n"
    )
    (d_cli / "Funs.lean").write_text(
        stage_funs_ns(cli_funs_raw, "AspisV2Client", "AspisV2ClientPin8", "AspisV2ClientPin8.Types", "AspisV2ClientPin8.FunsExternal")
    )
    staged.append(("pin10_emit", "AspisV2ClientPin8.Types", d_cli / "Types.lean", "emit-pin9", "emit-pin9:AspisV2ClientPin8/Types.lean"))
    staged.append(("pin10_emit", "AspisV2ClientPin8.FunsExternal", d_cli / "FunsExternal.lean", "emit-pin9", "emit-pin9:AspisV2ClientPin8/FunsExternal.lean"))
    staged.append(("pin10_emit", "AspisV2ClientPin8.Funs", d_cli / "Funs.lean", "emit-pin9", "emit-pin9:AspisV2ClientPin8/Funs.lean"))

    return staged


def collect_needed_b3(b3model_src: Path, b3rank_src: Path, nk_paths: list[Path]) -> list[tuple[str, str, Path, str, str]]:
    """Verify b3model/b3rank hashes against committed checks.tsv and take exact closure needed by nk*."""
    b3m_hashes = {r["module"]: r["sha256"] for r in rows(V2_DIR / "b3model/checks.tsv")}
    b3r_hashes = {r["module"]: r["sha256"] for r in rows(V2_DIR / "b3rank/checks.tsv")}

    avail: dict[str, tuple[str, Path, str, str]] = {}
    for mod, h in b3m_hashes.items():
        p = b3model_src / (rel(mod) + ".lean")
        avail[mod] = ("b3model", p, h, f"gen:docs/v2-128/b3model/stage.py:{rel(mod)}.lean")
    for mod, h in b3r_hashes.items():
        p = b3rank_src / (rel(mod) + ".lean")
        avail[mod] = ("b3rank", p, h, f"gen:docs/v2-128/b3rank/stage.py:{rel(mod)}.lean")

    seeds: list[str] = []
    for p in nk_paths:
        for imp in parse_imports(p.read_text()):
            if imp in avail and imp not in seeds:
                seeds.append(imp)

    visited: set[str] = set()
    stack = list(seeds)
    out: list[tuple[str, str, Path, str, str]] = []
    while stack:
        mod = stack.pop()
        if mod in visited:
            continue
        visited.add(mod)
        pkg, p, h, label = avail[mod]
        checked(p, h)
        out.append((pkg, mod, p, pkg, label))
        for imp in parse_imports(p.read_text()):
            if imp in avail and imp not in visited:
                stack.append(imp)

    out.sort(key=lambda x: (x[0], x[1]))
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Clean-room V2-PIN-10 full Lean replay.")
    ap.add_argument("main", type=Path, help="Staged PIN-6 main sources root")
    ap.add_argument("browser", type=Path, help="closeout/stage.py output src")
    ap.add_argument("joint", type=Path, help="pin21/joint.py output src")
    ap.add_argument("b3model", type=Path, help="b3model staged src root")
    ap.add_argument("b3rank", type=Path, help="b3rank staged src root")
    ap.add_argument("pin9_emit", type=Path, help="PIN-9 emission dir (for unchanged prover/client)")
    ap.add_argument("pool_emit", type=Path, help="V2-PIN-10 Pool raw AspisV2Pool/ emission dir")
    ap.add_argument("ver_emit", type=Path, help="V2-PIN-10 Verifier raw AspisV2/ emission dir")
    ap.add_argument("out", type=Path, help="Fresh output scratch directory")
    ap.add_argument("--resume", action="store_true", help="Resume after isolating and fixing a failed module")
    ap.add_argument("--check", action="store_true", help="Stage and validate DAG/hashes without compiling")
    ap.add_argument("--manifest-out", type=Path, default=None, help="Write SELECTION-PIN10.tsv to this path")
    ap.add_argument("--mem-high", default="7G")
    ap.add_argument("--mem-max", default="8G")
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--jobs", type=int, default=1,
                    help="Modules compiled at once (each in its own capped scope, Lean -j1); "
                         "a module starts only when all its imports are done")
    args = ap.parse_args()

    out = args.out.resolve()
    start = time.monotonic()

    # Verify V2-PIN-10 Pool emission hashes upfront
    for fn, digest in EXPECTED_POOL_EMIT.items():
        checked(args.pool_emit / fn, digest)

    entries: list[tuple[str, str, Path, str, str]] = []

    orig = rows(V2_DIR / "release1/results-pin6/runs-release1.tsv")
    assert len(orig) == 2788
    overlay = out / "overlay"
    ported_dir = out / "ported"
    if not args.resume:
        out.mkdir(parents=True, exist_ok=False)
        with (out / "overlay.sha256").open("w") as fh:
            subprocess.run(
                [sys.executable, "-B", str(V2_DIR / "pin21/cone.py"),
                 str(args.main / "run/main_cone10/src"), str(args.joint), str(overlay)],
                stdout=fh,
                check=True,
            )
    ported_dir.mkdir(parents=True, exist_ok=True)
    assert (out / "overlay.sha256").read_bytes() == (V2_DIR / "pin21/cone-output.sha256").read_bytes()
    for line in (V2_DIR / "pin21/cone-output.sha256").read_text().splitlines():
        digest, path_str = line.split()
        checked(overlay / path_str, digest)

    for row in orig:
        p, m = row["package"], row["module"].replace("/", ".")
        path_str = rel(m) + ".lean"
        f = checked(args.main / p / "src" / path_str, row["source_sha256"])
        rule = "pin7-base" if p == "pin5_base" else "pin7-joint"
        label = f"pin7:{p}/{path_str}"
        if p == "pin5_base" and m in {"AspisV2.Types", "AspisV2.Funs"}:
            f = overlay / path_str
            rule = "pin7-overlay"
            label = f"pin21-overlay:{path_str}"
        if p in {"run/ext10", "run/main_cone10"} and (overlay / path_str).is_file():
            f = overlay / path_str
            rule = "pin7-overlay"
            label = f"pin21-overlay:{path_str}"
        if p == "run/main_cone10" and m == "compose6.RegistryAuth":
            text = f.read_text()
            old = "    try_branch_ok, br7, dr7, pRegistryProved, br8, dr8, pEntryProved, Aeneas.Std.uncurry,"
            assert text.count(old) == 1
            f = ported_dir / "RegistryAuth.lean"
            f.write_text(text.replace(old, "    core.result.Result.map_err, " + old.lstrip()))
            rule = "pin7-overlay"
            label = "pin7close-patch:compose6/RegistryAuth.lean"
        # V2-PIN-10 Pool emission overrides
        if p == "run/main_cone10" and m == "AspisV2Pool.Types":
            f = args.pool_emit / "Types.lean"
            rule = "pin10-pool-emit"
            label = "emit-pin10:AspisV2Pool/Types.lean"
        elif p == "run/main_cone10" and m == "AspisV2Pool.Funs":
            f = args.pool_emit / "Funs.lean"
            rule = "pin10-pool-emit"
            label = "emit-pin10:AspisV2Pool/Funs.lean"
        elif m == "funds11.Poseidon24Ref":
            f = POOLSWAP_DIR / "funds11/Poseidon24Ref.lean"
            rule = "pin10-poolswap"
            label = str(f.relative_to(REPO_ROOT))
        elif m in CLIENT_PROOF_PORTS:
            f = CLIENT_PROOF_PORTS[m]
            rule = "pin10-client-port"
            label = str(f.relative_to(REPO_ROOT))
        elif m in port_poolcap_cone.PORTS:
            dst = ported_dir / (rel(m) + ".lean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(port_poolcap_cone.PORTS[m](f.read_text()))
            f = dst
            rule = "pin10-poolcap-port"
            label = f"port_poolcap_cone:{path_str}"
        elif m in PIN10_EXTRA_PORTS:
            dst = ported_dir / (rel(m) + ".lean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(PIN10_EXTRA_PORTS[m](f.read_text()))
            f = dst
            rule = "pin10-poolcap-port"
            label = f"replay_pin10_port:{path_str}"
        entries.append((p, m, f, rule, label))

    for r in rows(V2_DIR / "closeout/SELECTION.tsv"):
        m = r["module"]
        path_str = rel(m) + ".lean"
        f = checked(args.browser / path_str, r["source_sha256"])
        entries.append(("closeout", m, f, "pin7-closeout", f"closeout:{path_str}"))

    for group in ("jointwit", "closeout7"):
        for f in sorted((overlay / group).glob("*.lean")):
            stem = f.stem
            mod = "WalletSeeds7" if stem == "Seeds7" else stem
            src = f
            label = f"docs/v2-128/{group}/{f.name}"
            if group == "closeout7" and stem == "Compare7":
                text = f.read_text()
                assert text.count("import Seeds7\n") == 1
                src = ported_dir / "Compare7.lean"
                src.write_text(text.replace("import Seeds7\n", "import WalletSeeds7\n"))
                label = "pin7close-patch:closeout7/Compare7.lean"
            elif group == "closeout7" and stem == "Seeds7":
                label = "docs/v2-128/closeout7/Seeds7.lean"
            entries.append((group, mod, src, f"pin7-{group}", label))

    entries.append(("pin21", "Vault7", overlay / "Vault7.lean", "pin7-overlay", "pin21-overlay:Vault7.lean"))
    assert len(entries) == 2829, f"Expected 2829 PIN-7 entries, got {len(entries)}"

    for name in ("Security", "Proved"):
        p = V2_DIR / "lean436/Cost3" / f"{name}.lean"
        entries.append(("pin5_base", f"Cost3.{name}", p, "repo-cost3", str(p.relative_to(REPO_ROOT))))

    # SolmathFields crate + poolswap + As2lFrame (16 new modules)
    for pkg, mod, p in SOLMATH_CRATE_MODS:
        src = p
        rule = f"pin10-{pkg}"
        label = str(p.relative_to(REPO_ROOT))
        if mod == "SolmathFields.FunsExternal":
            txt = p.read_text()
            assert txt.count("open SolmathFields") == 1
            src = ported_dir / "SolmathFields/FunsExternal.lean"
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_text(txt.replace("open SolmathFields", "namespace SolmathFields", 1) + "\n\nend SolmathFields\n")
            label = f"staged-ns:{label}"
        entries.append((pkg, mod, src, rule, label))

    nk_repo_entries: list[tuple[str, str, Path, str, str]] = []
    for name in ("Types", "FunsExternal", "Funs"):
        p = V2_DIR / "nkrefine/AspisTree16" / f"{name}.lean"
        nk_repo_entries.append(("AspisTree16", f"AspisTree16.{name}", p, "repo-tree16", str(p.relative_to(REPO_ROOT))))

    for p in sorted((V2_DIR / "nkmodel").rglob("*.lean")):
        mod = ".".join(p.relative_to(V2_DIR).with_suffix("").parts)
        src = p
        rule = "repo-nkmodel"
        label = str(p.relative_to(REPO_ROOT))
        if mod in port_poolcap_cone.PORTS:
            dst = ported_dir / (rel(mod) + ".lean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(port_poolcap_cone.PORTS[mod](p.read_text()))
            src = dst
            rule = "pin10-poolcap-port"
            label = f"port_poolcap_cone:{rel(mod)}.lean"
        nk_repo_entries.append(("nkmodel", mod, src, rule, label))

    for lane in ("mask", "arith", "join"):
        for p in sorted((V2_DIR / "nkwallet" / lane).glob("*.lean")):
            mod = ".".join(p.relative_to(V2_DIR).with_suffix("").parts)
            nk_repo_entries.append((f"nkwallet/{lane}", mod, p, f"repo-nkwallet-{lane}", str(p.relative_to(REPO_ROOT))))

    # nkrefine: merge PIN-9 nkrefine with VERCRATE-FULL 18-file port + PoolCodeNK port
    vercrate_nk = {p.stem: p for p in sorted((VERCRATE_DIR / "lean/nkrefine").glob("*.lean"))}
    pin9_nk = {p.stem: p for p in sorted((V2_DIR / "nkrefine").glob("*.lean"))}
    all_nk_stems = sorted(set(pin9_nk) | set(vercrate_nk))
    for stem in all_nk_stems:
        mod = f"nkrefine.{stem}"
        if stem in vercrate_nk:
            src = vercrate_nk[stem]
            rule = "pin10-vercrate-nkrefine"
            label = str(src.relative_to(REPO_ROOT))
        elif stem == "PoolCodeNK":
            src = HERE / "lean/nkrefine/PoolCodeNK.lean"
            rule = "pin10-poolcode-port"
            label = str(src.relative_to(REPO_ROOT))
        else:
            src = pin9_nk[stem]
            rule = "repo-nkrefine"
            label = str(src.relative_to(REPO_ROOT))
        nk_repo_entries.append(("nkrefine", mod, src, rule, label))

    # complete9: merge PIN-9 complete9 with pin10rc 6-file port
    pin10_c9 = {p.stem: p for p in sorted((HERE / "lean/complete9").glob("*.lean"))}
    for p in sorted((V2_DIR / "complete9").glob("*.lean")):
        mod = ".".join(p.relative_to(V2_DIR).with_suffix("").parts)
        if p.stem in pin10_c9:
            src = pin10_c9[p.stem]
            rule = "pin10-complete9-port"
            label = str(src.relative_to(REPO_ROOT))
        else:
            src = p
            rule = "repo-complete9"
            label = str(src.relative_to(REPO_ROOT))
        nk_repo_entries.append(("complete9", mod, src, rule, label))

    b3_entries = collect_needed_b3(args.b3model, args.b3rank, [e[2] for e in nk_repo_entries])
    entries.extend(b3_entries)

    pin10_emit_entries = stage_pin10_emissions(args.ver_emit, args.pin9_emit, out / "pin10_emit")
    entries.extend(pin10_emit_entries)
    entries.extend(nk_repo_entries)

    sources: dict[tuple[bool, str], Path] = {}
    packages: dict[tuple[bool, str], str] = {}
    rules: dict[tuple[bool, str], str] = {}
    labels: dict[tuple[bool, str], str] = {}
    for p, m, src, rule, label in entries:
        node = (p == "pin5_base", m)
        assert node not in sources, f"Duplicate module node: {node} ({packages[node]} vs {p})"
        sources[node] = src
        packages[node] = p
        rules[node] = rule
        labels[node] = label

    deps: dict[tuple[bool, str], set[tuple[bool, str]]] = {}
    for (base, m), src in sources.items():
        imps = parse_imports(src.read_text())
        node_deps: set[tuple[bool, str]] = set()
        for imp in imps:
            if imp.split(".", 1)[0] in EXTERNAL_ROOTS:
                continue
            if imp.startswith(("BCHLink.", "ArkLib.", "BCH.")):
                continue
            if (base, imp) in sources:
                node_deps.add((base, imp))
            elif (True, imp) in sources:
                node_deps.add((True, imp))
            else:
                raise SystemExit(f"Unresolved import {imp} in {packages[(base, m)]}:{m} ({src})")
        deps[(base, m)] = node_deps

    order = list(TopologicalSorter(deps).static_order())
    assert len(order) == len(sources)
    print(f"DAG validated: {len(order)} modules (2829 PIN-7 + {len(order) - 2829} V2-PIN-10/b3/Cost3/SolMath)", flush=True)

    def package_root(n: tuple[bool, str]) -> Path:
        base, m = n
        if base:
            return out / "pin5_base"
        if "." in m:
            return out / "namespaces" / m.split(".", 1)[0]
        return out / packages[n]

    roots = sorted({package_root(n) for n in order})
    for root in roots:
        for d in (root, root / "lib", root / "logs", root / "src"):
            assert not d.is_symlink()
            d.mkdir(parents=True, exist_ok=True)
        (root / "lakefile.toml").write_text('name = "closure"\n')
        if not args.resume and root.name in ("fwd8", "iff", "main_cone10", "b3replay", "pin5_base"):
            dst_fx = root / "b3replay/chain-fixtures"
            if not dst_fx.exists():
                shutil.copytree(V2_DIR / "b3replay/chain-fixtures", dst_fx)

    digests: dict[tuple[bool, str], str] = {}
    done: set[tuple[bool, str]] = set()
    manifest_rows: list[list[str]] = []

    with (out / "selection.tsv").open("w") as table:
        for idx, n in enumerate(order, start=1):
            p, m = packages[n], n[1]
            root = package_root(n)
            path_str = rel(m)
            src = root / "src" / (path_str + ".lean")
            src.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(sources[n], src)
            for binfile in sources[n].parent.glob("*.bin"):
                shutil.copyfile(binfile, src.parent / binfile.name)
            digest = sha_file(src)
            digests[n] = digest
            print(p, m, digest, root.relative_to(out), sep="\t", file=table)
            manifest_rows.append([
                str(idx), p, m, rules[n], labels[n], digest, str(len(deps[n])),
            ])
            receipt = root / "logs" / (path_str + ".time")
            obj = root / "lib" / (path_str + ".olean")
            for f in (receipt, obj):
                assert not f.is_symlink() and not f.parent.is_symlink()
                f.parent.mkdir(exist_ok=True, parents=True)
            if args.resume and receipt.exists() and obj.exists() and deps[n] <= done:
                cols = receipt.read_text().strip().split("\t")
                if len(cols) == 6 and cols[:2] == [m, "0"] and cols[-1] == digest:
                    done.add(n)

    if args.manifest_out is not None:
        args.manifest_out.parent.mkdir(parents=True, exist_ok=True)
        with args.manifest_out.open("w") as mf:
            print("order\tpackage\tmodule\trule\tsource_path\tsha256\tdeps_count", file=mf)
            for r in manifest_rows:
                print("\t".join(r), file=mf)
        print(f"Wrote manifest: {args.manifest_out} ({len(manifest_rows)} modules)", flush=True)

    if args.check:
        print(f"CHECK PASS: {len(order)} modules staged and DAG-verified ({len(done)} already done)", flush=True)
        return 0

    aeneas = Path(os.environ["AENEAS_LEAN"])
    bchlink = Path(os.environ["BCHLINK_LIB"])
    tail = [
        bchlink,
        aeneas / ".lake/build/lib/lean",
        *sorted(aeneas.glob(".lake/packages/*/.lake/build/lib/lean")),
    ]
    base_lib = out / "pin5_base/lib"
    imports = [r / "lib" for r in roots if r / "lib" != base_lib]
    scope = [
        "systemd-run", "--user", "--scope", "-q",
        "-p", f"MemoryHigh={args.mem_high}",
        "-p", f"MemoryMax={args.mem_max}",
        "-p", "MemorySwapMax=0",
    ]

    def compile_one(n: tuple[bool, str]) -> bool:
        base, m = n
        root = package_root(n)
        path_str = rel(m)
        lp = ([] if base else imports) + [base_lib] + tail
        log = root / "logs" / (path_str + ".log")
        for attempt in (1, 2):
            with log.open("wb") as fh:
                result = subprocess.run(
                    scope + [
                        "/usr/bin/time", "-o", "logs/" + path_str + ".time",
                        "-f", m + "\t%x\t%e\t%M\t%W\t" + digests[n],
                        "env", "LEAN_PATH=" + ":".join(map(str, lp)),
                        "timeout", str(args.timeout),
                        "lake", "env", "lean", "-j1", "-M7000",
                        "-DElab.async=false", "-R", "src",
                        "-o", "lib/" + path_str + ".olean",
                        "src/" + path_str + ".lean",
                    ],
                    cwd=root,
                    stdout=fh,
                    stderr=subprocess.STDOUT,
                )
            if result.returncode == 124 and attempt == 1:
                print(f"HANG (exit 124) on {packages[n]}:{m}, retrying once...", flush=True)
                continue
            break
        text = log.read_text(errors="replace")
        if result.returncode or re.search(
            r"sorryAx|uses 'sorry'|: error:|Lean\.ofReduceBool|Lean\.trustCompiler", text
        ):
            print("FAIL", packages[n], m, result.returncode, text[:2000], flush=True)
            return False
        return True

    total = len(order)
    if args.jobs > 1:
        # Owner, 1 January 2027: run up to --jobs modules at once. Each module is still one
        # Lean -j1 process in its own capped scope with its own receipt; a module is started
        # only when every import is done, earliest in manifest order first. On the first
        # failure no new module is started and the running ones are left to finish.
        from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
        pending = [n for n in order if n not in done]
        running = {}
        failed = None
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            while pending or running:
                if failed is None:
                    i = 0
                    while i < len(pending) and len(running) < args.jobs:
                        n = pending[i]
                        if deps[n] <= done:
                            running[ex.submit(compile_one, n)] = n
                            pending.pop(i)
                        else:
                            i += 1
                if not running:
                    break
                finished, _ = wait(list(running), return_when=FIRST_COMPLETED)
                for fut in finished:
                    n = running.pop(fut)
                    if fut.result():
                        done.add(n)
                        tline = (package_root(n) / "logs" / (rel(n[1]) + ".time")).read_text().strip()
                        if len(done) % 25 == 0 or len(done) == total:
                            print(f"[{len(done)}/{total}] {round(time.monotonic() - start, 1)}s {packages[n]} {tline}", flush=True)
                    elif failed is None:
                        failed = n
        if failed is not None:
            print(f"STOPPED on failure: {packages[failed]}:{failed[1]} ({len(done)}/{total} done)", flush=True)
            return 1
        assert not pending, f"Unmet deps for {len(pending)} modules, first {pending[0]}"
        print(f"REPLAY10_COMPLETE: {len(done)}/{total} passed in {round(time.monotonic() - start, 2)}s", flush=True)
        return 0

    # Sequential (--jobs 1), stopping immediately on first failure.
    for n in order:
        if n in done:
            continue
        assert deps[n] <= done, f"Unmet dep for {n}"
        ok = compile_one(n)
        if not ok:
            print(f"STOPPED on failure: {packages[n]}:{n[1]} ({len(done)}/{total} done)", flush=True)
            return 1
        done.add(n)
        tline = (package_root(n) / "logs" / (rel(n[1]) + ".time")).read_text().strip()
        if len(done) <= 20 or len(done) % 50 == 0 or len(done) == total:
            print(f"[{len(done)}/{total}] {round(time.monotonic() - start, 1)}s {packages[n]} {tline}", flush=True)

    print(f"REPLAY10_COMPLETE: {len(done)}/{total} passed in {round(time.monotonic() - start, 2)}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
