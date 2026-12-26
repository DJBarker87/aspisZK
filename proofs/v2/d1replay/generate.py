#!/usr/bin/env python3
"""Deterministic Lean proof generator for Aspis V2 PIN-4 / D1 linked replays.

Generates modular, low-memory Lean 4.36 proof files proving:
  1. V2.Campaign.Pin3.accepts 2535 tr (offers 0)   (transfer 1a8abaac...)
  2. V2.Campaign.Pin3.accepts 2535 tr (offers 1)   (withdrawal 049373489...)
  3. V2Model.D1Route.Linked.AcceptedPair 2535 tr offers
  4. Instantiation of V2Model.D1Route.secureD1Adaptive at n = 2.

Usage:
  python3 docs/v2-128/d1replay/generate.py --write
  python3 docs/v2-128/d1replay/generate.py --check
"""

from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import replay_data as rd  # noqa: E402
import gen_layer_a as la  # noqa: E402
import gen_layer_b1 as lb1  # noqa: E402
import gen_layer_b2 as lb2  # noqa: E402

FORBIDDEN_TOKENS = [
    "sorry",
    "admit",
    "axiom ",
    "native_decide",
    *[t for t in __import__("os").environ.get("ASPIS_PRIVATE_TOKENS", "").split(",") if t],
    "/home/",
    "/Users/",
]


def lit_hex(b: bytes) -> str:
    return hex(int.from_bytes(b, "little"))


def dig_lit(d: bytes) -> str:
    v = int.from_bytes(d, "little")
    return f"(⟨{hex(v)}, by norm_num [V2.Sound.RO.radix]⟩ : RO.Digest)"


def packed_expr(b: bytes) -> str:
    return f"(D1Inst.T.packed {len(b)} {lit_hex(b)}).data"


def f5_lit(a: tuple[int, ...]) -> str:
    return f"(⟨{a[0]}, {a[1]}, {a[2]}, {a[3]}, {a[4]}⟩ : F5)"


def g10_lit(g: tuple[tuple[int, ...], tuple[int, ...]]) -> str:
    return f"(⟨{f5_lit(g[0])}, {f5_lit(g[1])}⟩ : G10)"


def line1_lit(u: int) -> str:
    return f"((⟨{u // 4}, by decide⟩ : Line₂), (⟨{u % 4}, by decide⟩ : Lane))"


# ---- Binary Blob tree matching d1route/fixtures.py ----

def build_blob_tree(data: bytes, off: int = 0) -> tuple:
    chunks = [data[j : j + 128] for j in range(0, len(data), 128)]

    def rec(xs: list[bytes], start: int) -> tuple:
        if len(xs) == 1:
            return ("leaf", start, len(xs[0]), xs[0])
        m = len(xs) // 2
        left_len = sum(len(x) for x in xs[:m])
        return ("cat", start, sum(len(x) for x in xs), rec(xs[:m], start), rec(xs[m:], start + left_len))

    return rec(chunks, off)


def get_depth_subtrees(tree: tuple, depth: int) -> list[tuple]:
    if depth == 0 or tree[0] == "leaf":
        return [tree]
    return get_depth_subtrees(tree[3], depth - 1) + get_depth_subtrees(tree[4], depth - 1)


def blob_term(tree: tuple) -> str:
    if tree[0] == "leaf":
        return f"(D1Inst.T.packed {tree[2]} {lit_hex(tree[3])})"
    return f"(D1Inst.T.cat {blob_term(tree[3])} {blob_term(tree[4])})"


def slice_tree_steps(tree: tuple, expr: str, off: int, length: int) -> tuple[list[tuple[int, bytes]], list[str]]:
    """Return raw leaf slices [(len, bytes), ...] and proof lines reducing `slice <expr> off length`."""
    kind, t_start, t_len = tree[0], tree[1], tree[2]
    assert 0 <= off and off + length <= t_len, (t_start, t_len, off, length)
    if kind == "leaf":
        b = tree[3][off : off + length]
        if off == 0 and length == t_len:
            return [(length, b)], []
        return [(length, b)], [
            f"rw [slice_packed {t_len} {lit_hex(tree[3])} {off} {length} {lit_hex(b)} (by decide) (by rfl)]"
        ]
    L, R = tree[3], tree[4]
    a_len = L[2]
    if off + length <= a_len:
        pieces, sub = slice_tree_steps(L, expr, off, length)
        return pieces, [f"rw [slice_cat_left _ _ {off} {length} (by simp [D1Inst.T.Blob.size])]"] + sub
    if a_len <= off:
        pieces, sub = slice_tree_steps(R, expr, off - a_len, length)
        return pieces, [f"rw [slice_cat_right _ _ {off} {length} (by simp [D1Inst.T.Blob.size])]"] + sub
    # Split across left and right
    l_len = a_len - off
    r_len = off + length - a_len
    lp, lsub = slice_tree_steps(L, expr, off, l_len)
    rp, rsub = slice_tree_steps(R, expr, 0, r_len)
    return lp + rp, (
        [f"rw [slice_cat_split _ _ {off} {length} (by simp [D1Inst.T.Blob.size]) (by simp [D1Inst.T.Blob.size])]"]
        + lsub
        + rsub
    )


def build_slice_term(tree: tuple, off: int, length: int) -> tuple[list[bytes], str]:
    """Build a direct term proof (no fragile rw ordering!) for `slice <tree>.data off length = <packed_cat>`."""
    kind, t_start, t_len = tree[0], tree[1], tree[2]
    assert 0 <= off and off + length <= t_len
    if kind == "leaf":
        b = tree[3][off : off + length]
        proof = f"(slice_packed {t_len} {lit_hex(tree[3])} {off} {length} {lit_hex(b)} (by decide) rfl)"
        return [b], proof
    L, R = tree[3], tree[4]
    a_len = L[2]
    if off + length <= a_len:
        bs, sub = build_slice_term(L, off, length)
        proof = f"((slice_cat_left _ _ {off} {length} (by rw [D1Inst.T.Blob.size]; decide)).trans {sub})"
        return bs, proof
    if a_len <= off:
        bs, sub = build_slice_term(R, off - a_len, length)
        proof = (
            f"((slice_cat_right _ _ {off} {length} (by rw [D1Inst.T.Blob.size]; decide)).trans "
            f"(by rw [D1Inst.T.Blob.size, show {off} - {a_len} = {off - a_len} by decide]; exact {sub}))"
        )
        return bs, proof
    l_len = a_len - off
    r_len = off + length - a_len
    lbs, lsub = build_slice_term(L, off, l_len)
    rbs, rsub = build_slice_term(R, 0, r_len)
    proof = (
        f"((slice_cat_split _ _ {off} {length} (by rw [D1Inst.T.Blob.size]; decide) "
        f"(by rw [D1Inst.T.Blob.size]; decide)).trans "
        f"(by rw [D1Inst.T.Blob.size, show {a_len} - {off} = {l_len} by decide, "
        f"show {off} + {length} - {a_len} = {r_len} by decide]; "
        f"exact congrArg₂ (· ++ ·) {lsub} {rsub}))"
    )
    return lbs + rbs, proof


def packed_cat_expr(chunks: list[bytes]) -> str:
    """Right-nested or tree-nested matching `build_slice_term`? Wait: build_slice_term mirrors tree shape!"""
    assert chunks
    if len(chunks) == 1:
        return packed_expr(chunks[0])
    return f"({packed_expr(chunks[0])} ++ {packed_cat_expr(chunks[1:])})"


def build_slice_term_and_rhs(tree: tuple, off: int, length: int) -> tuple[str, list[bytes], str]:
    """Return (rhs_expr, leaf_bytes_list, proof_term) with exact tree parenthesization."""
    kind, t_start, t_len = tree[0], tree[1], tree[2]
    assert 0 <= off and off + length <= t_len
    if kind == "leaf":
        b = tree[3][off : off + length]
        rhs = packed_expr(b)
        proof = f"(slice_packed {t_len} {lit_hex(tree[3])} {off} {length} {lit_hex(b)} (by decide) rfl)"
        return rhs, [b], proof
    L, R = tree[3], tree[4]
    a_len = L[2]
    if off + length <= a_len:
        rhs, bs, sub = build_slice_term_and_rhs(L, off, length)
        proof = f"((slice_cat_left _ _ {off} {length} (by rw [D1Inst.T.Blob.size]; decide)).trans {sub})"
        return rhs, bs, proof
    if a_len <= off:
        rhs, bs, sub = build_slice_term_and_rhs(R, off - a_len, length)
        proof = (
            f"((slice_cat_right _ _ {off} {length} (by rw [D1Inst.T.Blob.size]; decide)).trans "
            f"(by rw [D1Inst.T.Blob.size, show {off} - {a_len} = {off - a_len} by decide]; exact {sub}))"
        )
        return rhs, bs, proof
    l_len = a_len - off
    r_len = off + length - a_len
    lrhs, lbs, lsub = build_slice_term_and_rhs(L, off, l_len)
    rrhs, rbs, rsub = build_slice_term_and_rhs(R, 0, r_len)
    rhs = f"({lrhs} ++ {rrhs})"
    proof = (
        f"((slice_cat_split _ _ {off} {length} (by rw [D1Inst.T.Blob.size]; decide) "
        f"(by rw [D1Inst.T.Blob.size]; decide)).trans "
        f"(by rw [D1Inst.T.Blob.size, show {a_len} - {off} = {l_len} by decide, "
        f"show {off} + {length} - {a_len} = {r_len} by decide]; "
        f"exact congrArg₂ (· ++ ·) {lsub} {rsub}))"
    )
    return rhs, lbs + rbs, proof


def flatten_to_chunks_proof(src_chunks: list[bytes], target_chunks: list[bytes]) -> str:
    """Emit a Lean proof that right-nested `src_chunks` packed concat == right-nested `target_chunks` packed concat.

    All intermediate `packed` sizes stay <= 128 bytes! Works by consuming the front of `src` and `tgt`
    with `packed_split` and `packed_append`.
    """
    assert b"".join(src_chunks) == b"".join(target_chunks)
    lines: list[str] = ["simp only [List.append_assoc]"]
    s = list(src_chunks)
    t = list(target_chunks)
    # Transform LHS `s` step-by-step to match `t`
    idx = 0
    while s or t:
        assert s and t
        a, b = s[0], t[0]
        if a == b:
            s.pop(0)
            t.pop(0)
            idx += 1
        elif len(a) > len(b):
            m = len(b)
            n = len(a) - m
            lo, hi = a[:m], a[m:]
            lines.append(
                f"rw [packed_split {m} {n} {lit_hex(a)} {lit_hex(lo)} {lit_hex(hi)} rfl rfl]; "
                f"simp only [List.append_assoc]"
            )
            s = [lo, hi] + s[1:]
        else:
            # len(a) < len(b): merge s[0] with prefix of s[1] (up to len(b) - len(a))
            need = len(b) - len(a)
            nxt = s[1]
            if len(nxt) > need:
                lo, hi = nxt[:need], nxt[need:]
                lines.append(
                    f"rw [packed_split {need} {len(hi)} {lit_hex(nxt)} {lit_hex(lo)} {lit_hex(hi)} rfl rfl]; "
                    f"simp only [List.append_assoc]"
                )
                s = [a, lo, hi] + s[2:]
            merged = a + s[1]
            assert len(merged) <= 128
            lines.append(
                f"rw [← List.append_assoc, packed_append {len(a)} {len(s[1])} "
                f"{lit_hex(a)} {lit_hex(s[1])} {lit_hex(merged)} rfl]; "
                f"simp only [List.append_assoc]"
            )
            s = [merged] + s[2:]
    return "\n  ".join(lines)


def canon_chunks(data: bytes, max_chunk: int = 128) -> list[bytes]:
    if not data:
        return []
    return [data[i : i + max_chunk] for i in range(0, len(data), max_chunk)]


def emit_rechunk_proof_simple(src_chunks: list[bytes], dst_chunks: list[bytes]) -> str:
    """Emit a deterministic, O(1)-per-step proof transforming right-nested `src_chunks` to `dst_chunks`."""
    assert b"".join(src_chunks) == b"".join(dst_chunks)
    if not src_chunks and not dst_chunks:
        return "rfl"
    s = list(src_chunks)
    t = list(dst_chunks)
    lines: list[str] = ["simp only [List.append_assoc]"]
    while s or t:
        assert s and t
        a, b = s[0], t[0]
        if a == b:
            s.pop(0)
            t.pop(0)
            if not s and not t:
                lines.append("rfl")
            else:
                lines.append("apply congrArg (_ ++ ·)")
        elif len(a) > len(b):
            m = len(b)
            n = len(a) - m
            lo, hi = a[:m], a[m:]
            if len(s) == 1:
                lines.append(
                    f"refine (packed_split_k (m := {m}) (n := {n}) (k := {len(a)}) "
                    f"(x := {lit_hex(a)}) (lo := {lit_hex(lo)}) (hi := {lit_hex(hi)}) rfl rfl rfl).trans ?_"
                )
            else:
                lines.append(
                    f"refine (packed_split_head (m := {m}) (n := {n}) (k := {len(a)}) "
                    f"(x := {lit_hex(a)}) (lo := {lit_hex(lo)}) (hi := {lit_hex(hi)}) rfl rfl rfl).trans ?_"
                )
            s = [lo, hi] + s[1:]
        else:
            need = len(b) - len(a)
            nxt = s[1]
            if len(nxt) > need:
                lo, hi = nxt[:need], nxt[need:]
                if len(s) == 2:
                    lines.append(
                        f"refine (packed_split_snd_end (m := {need}) (n := {len(hi)}) (k := {len(nxt)}) "
                        f"(x := {lit_hex(nxt)}) (lo := {lit_hex(lo)}) (hi := {lit_hex(hi)}) rfl rfl rfl).trans ?_"
                    )
                else:
                    lines.append(
                        f"refine (packed_split_snd (m := {need}) (n := {len(hi)}) (k := {len(nxt)}) "
                        f"(x := {lit_hex(nxt)}) (lo := {lit_hex(lo)}) (hi := {lit_hex(hi)}) rfl rfl rfl).trans ?_"
                    )
                s = [a, lo, hi] + s[2:]
            else:
                merged = a + nxt
                assert len(merged) <= 128
                if len(s) == 2:
                    lines.append(
                        f"refine (packed_append_k (m := {len(a)}) (n := {len(nxt)}) (k := {len(merged)}) "
                        f"(x := {lit_hex(a)}) (y := {lit_hex(nxt)}) (z := {lit_hex(merged)}) rfl rfl).trans ?_"
                    )
                else:
                    lines.append(
                        f"refine (packed_append_head (m := {len(a)}) (n := {len(nxt)}) (k := {len(merged)}) "
                        f"(x := {lit_hex(a)}) (y := {lit_hex(nxt)}) (z := {lit_hex(merged)}) rfl rfl).trans ?_"
                    )
                s = [merged] + s[2:]
    return "\n  ".join(lines)


# ---- Layer A1: Public.lean ----

def gen_public(t: dict, w: dict) -> str:
    def addr_def(name: str, bs: list[int]) -> str:
        arr = ", ".join(str(x) for x in bs)
        return (
            f"private def {name}Arr : Array Nat := #[{arr}]\n"
            f"def {name} : Payment.Address := fun i => ⟨{name}Arr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩\n"
        )

    def dig_def(name: str, ws: list[int]) -> str:
        arr = ", ".join(str(x) for x in ws)
        return (
            f"private def {name}Arr : Array Nat := #[{arr}]\n"
            f"def {name} : Payment.Digest := fun i => ({name}Arr[i.val]?.getD 0 : M)\n"
        )

    def emit_pub_defs(pfx: str, d: dict) -> list[str]:
        s = d["pub"]
        out = []
        out.append(addr_def(f"{pfx}Pool", s["pool"]))
        out.append(addr_def(f"{pfx}Domain", s["domain"]))
        out.append(addr_def(f"{pfx}Payout", s["payout"]))
        out.append(addr_def(f"{pfx}Dest", s["destination"]))
        out.append(addr_def(f"{pfx}Delivery", s["delivery"]))
        out.append(dig_def(f"{pfx}Anchor", s["anchor"]))
        out.append(dig_def(f"{pfx}Nullifier", s["nullifier"]))
        out.append(dig_def(f"{pfx}Recipient", s["recipient"]))
        out.append(dig_def(f"{pfx}Change", s["change"]))
        out.append(dig_def(f"{pfx}Current", s["current"]))
        out.append(dig_def(f"{pfx}NextRoot", s["next_root"]))
        # Only frontier[0] and after[1] are non-empty (both have appendIndex = 1, next = 2)
        assert s["append_idx"] == 1 and s["next"] == 2
        out.append(dig_def(f"{pfx}Front0", s["frontier"][0]))
        out.append(dig_def(f"{pfx}After1", s["after"][1]))
        out.append(f"""def {pfx}Frontier (j : ℕ) : Payment.Digest :=
  if j = 0 then {pfx}Front0 else Payment.emptyAt j

def {pfx}After (j : ℕ) : Payment.Digest :=
  if j = 1 then {pfx}After1 else Payment.emptyAt j

def {pfx}Pay : Payment.Public where
  transfer := {"true" if s["transfer"] else "false"}
  asset := {s["asset"]}
  fee := {s["fee"]}
  amount := {s["amount"]}
  anchor := {pfx}Anchor
  nullifier := {pfx}Nullifier
  recipient := {pfx}Recipient
  change := {pfx}Change
  nextRoot := {pfx}NextRoot
  appendIndex := {s["append_idx"]}
  frontier := {pfx}Frontier
  after := {pfx}After
  pool := {pfx}Pool
  domain := {pfx}Domain
  payout := {pfx}Payout
  destination := {pfx}Dest
  livePool := {pfx}Pool
  liveDomain := {pfx}Domain
  sequenceNumber := {s["seq_num"]}
  next := {s["next"]}
  current := {pfx}Current

def {pfx}Env : Run.Envelope where
  anchorSequence := ⟨{s["anchor_seq"]}, by norm_num⟩
  delivery := {pfx}Delivery

def {pfx}Claims : Bytes := {packed_expr(d["claims_bytes"])}

private def {pfx}OrdArr : Array Nat := #[{", ".join(str(u) for u in d["ord"])}]
def {pfx}Ord : Fin 21 → Line₁ := fun j =>
  let u := {pfx}OrdArr[j.val]?.getD 0
  (⟨(u / 4) % 2 ^ 19, Nat.mod_lt _ (by decide)⟩, ⟨u % 4, Nat.mod_lt _ (by decide)⟩)
""")
        return out

    # Build statement equality proof via 40-byte / small pieces -> 16 leaves of Blob 2037
    def emit_stmt_proof(pfx: str, d: dict, blob_name: str) -> str:
        pub = d["pub_bytes"]
        s = d["pub"]
        # Decompose `publicBytes` into exact atomic pieces:
        # 8 (ASF24V01) + 8 (tag) + 32 (pool) + 32 (dom) + 8 (aseq) + 4 (asset) +
        # 40 (anchor) + 40 (nf) + (40 recip OR 4 amt + 32 dst + 4 zero) + 40 (chg) +
        # 4 (fee) + 32 (payout) + 32 (deliv) + 4 (zero) + 1 (lane) + 8 (aseq) + 8 (seq) +
        # 8 (app) + 40 (cur) + 20*40 (front) + 8 (nxt) + 40 (nxtRoot) + 20*40 (after)
        pieces: list[tuple[str, bytes]] = [
            ('"ASF24V01".toUTF8.data.toList', pub[0:8]),
            (f'({"ASP24PT1" if s["transfer"] else "ASP24WD1"!r}).toUTF8.data.toList'.replace("'", '"'), pub[8:16]),
            (f"Run.addr {pfx}Pool", pub[16:48]),
            (f"Run.addr {pfx}Domain", pub[48:80]),
            (f"Run.u64 {s['anchor_seq']}", pub[80:88]),
            (f"le32 ({pfx}Pay.asset).val", pub[88:92]),
            (f"Run.encodeWords {pfx}Anchor", pub[92:132]),
            (f"Run.encodeWords {pfx}Nullifier", pub[132:172]),
        ]
        if s["transfer"]:
            pieces.append((f"Run.encodeWords {pfx}Recipient", pub[172:212]))
        else:
            pieces.extend([
                (f"le32 ({pfx}Pay.amount).val", pub[172:176]),
                (f"Run.addr {pfx}Dest", pub[176:208]),
                ("le32 0", pub[208:212]),
            ])
        pieces.extend([
            (f"Run.encodeWords {pfx}Change", pub[212:252]),
            (f"le32 ({pfx}Pay.fee).val", pub[252:256]),
            (f"Run.addr {pfx}Payout", pub[256:288]),
            (f"Run.addr {pfx}Delivery", pub[288:320]),
            ("le32 0", pub[320:324]),
            (f"[({pfx}Nullifier 0).val.toUInt8 &&& 7]", pub[324:325]),
            (f"Run.u64 {s['anchor_seq']}", pub[325:333]),
            (f"Run.u64 {s['seq_num']}", pub[333:341]),
            (f"Run.u64 {s['append_idx']}", pub[341:349]),
            (f"Run.encodeWords {pfx}Current", pub[349:389]),
        ])
        for j in range(20):
            pieces.append((f"Run.encodeWords ({pfx}Frontier {j})", pub[389 + 40 * j : 429 + 40 * j]))
        pieces.extend([
            (f"Run.u64 {s['next']}", pub[1189:1197]),
            (f"Run.encodeWords {pfx}NextRoot", pub[1197:1237]),
        ])
        for j in range(20):
            pieces.append((f"Run.encodeWords ({pfx}After {j})", pub[1237 + 40 * j : 1277 + 40 * j]))

        assert b"".join(b for _, b in pieces) == pub
        stmt_leaves = [pub[j : j + 128] for j in range(0, len(pub), 128)]
        assert len(stmt_leaves) == 16

        # Deduplicate identical expressions so `rw` never fails on a repeated `u64 0` / `le32 0`
        seen_exprs: set[str] = set()
        piece_checks = []
        rw_names = []
        for idx, (expr, b) in enumerate(pieces):
            if expr in seen_exprs:
                continue
            seen_exprs.add(expr)
            rw_names.append(f"hp{idx}")
            if f"({pfx}Frontier " in expr and not expr.endswith(" 0)"):
                j = int(expr.split()[-1][:-1])
                piece_checks.append(f"have hp{idx} : {expr} = {packed_expr(b)} := emptyAt_packed_{j}")
            elif f"({pfx}After " in expr and not expr.endswith(" 1)"):
                j = int(expr.split()[-1][:-1])
                piece_checks.append(f"have hp{idx} : {expr} = {packed_expr(b)} := emptyAt_packed_{j}")
            else:
                piece_checks.append(
                    f"have hp{idx} : {expr} = {packed_expr(b)} := eq_packed_of_check _ {len(b)} {lit_hex(b)} rfl rfl"
                )

        # Build rechunk proof from pieces -> stmt_leaves
        rechunk = emit_rechunk_proof_simple([b for _, b in pieces], stmt_leaves)
        rw_hps = ", ".join(rw_names)
        return f"""theorem {pfx}_publicBytes_eq :
    Run.publicBytes {pfx}Pay {pfx}Env = V2Model.D1Route.Linked.{blob_name}.data := by
  have h1 : Run.publicBytes {pfx}Pay {pfx}Env =
      {" ++ ".join(expr for expr, _ in pieces)} := by
    unfold Run.publicBytes Run.payment Run.state
    simp only [{pfx}Pay, {pfx}Env, ↓reduceIte, {"" if s["transfer"] else "Bool.false_eq_true, "}encodeWords200_eq,
      List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
      Fin.val_zero, Fin.val_succ, List.append_assoc]
  {"\n  ".join(piece_checks)}
  rw [h1, {rw_hps}]
  have hrhs : V2Model.D1Route.Linked.{blob_name}.data =
      {packed_cat_expr(stmt_leaves)} := by
    unfold V2Model.D1Route.Linked.{blob_name}
    simp only [blob_data_cat, List.append_assoc]
  rw [hrhs]
  {rechunk}
"""

    # Emit shared `emptyAt_packed_j` lemmas for j = 0..19 (verified against t["pub_bytes"] frontier/after)
    empty_bytes = [w["pub_bytes"][1237 : 1277]] + [t["pub_bytes"][389 + 40 * j : 429 + 40 * j] for j in range(1, 20)]
    empty_lemmas = []
    for j in range(20):
        b = empty_bytes[j]
        empty_lemmas.append(
            f"private theorem emptyAt_packed_{j} : Run.encodeWords (Payment.emptyAt {j}) = {packed_expr(b)} :=\n"
            f"  eq_packed_of_check _ 40 {lit_hex(b)} rfl rfl"
        )

    src = """import d1replay.ReplayCore

/-!
# Linked PIN-4 public statements, offers, and `Payment.validate` proofs
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Campaign
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

private theorem encodeWords_getElem? {m : ℕ} (a : Fin m → M) (k : ℕ) (hk : k < m * 4) :
    (Run.encodeWords a)[k]? =
      (le32 (a ⟨k / 4, by omega⟩).val)[k % 4]? := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [Run.encodeWords, List.ofFn_succ, List.flatten_cons]
    by_cases hk4 : k < 4
    · rw [List.getElem?_append_left (by simp [le32]; exact hk4)]
      have hq : k / 4 = 0 := by omega
      have hr : k % 4 = k := by omega
      simp only [hq, hr]
      rfl
    · rw [List.getElem?_append_right (by simp [le32]; omega)]
      have hle : (le32 (a 0).val).length = 4 := rfl
      rw [hle]
      have hrec := ih (fun j => a j.succ) (k - 4) (by omega)
      rw [Run.encodeWords] at hrec
      rw [hrec]
      have h1 : (⟨(k - 4) / 4, by omega⟩ : Fin m).succ = ⟨k / 4, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (k - 4) % 4 = k % 4 := by omega
      rw [h1, h2]

private theorem encodeWords200_eq (f : ℕ → Payment.Digest) :
    Run.encodeWords (fun i : Fin (20 * 10) =>
      let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
      f j.1.val j.2) =
    (List.ofFn fun b : Fin 20 => Run.encodeWords (f b.val)).flatten := by
  have h1 : ∀ (n : ℕ) (g : ℕ → Payment.Digest),
      Run.encodeWords (fun i : Fin (n * 10) =>
        let j := (finProdFinEquiv (m := n) (n := 10)).symm i
        g j.1.val j.2) =
      (List.ofFn fun b : Fin n => Run.encodeWords (g b.val)).flatten := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [Fin.val_zero, Fin.val_succ]
      have hlen : (Run.encodeWords (g 0)).length = 40 := Run.encodedLength (g 0)
      have htail : (List.ofFn fun i : Fin n => Run.encodeWords (g (i.val + 1))).flatten =
          Run.encodeWords (fun i : Fin (n * 10) =>
            let j := (finProdFinEquiv (m := n) (n := 10)).symm i
            g (j.1.val + 1) j.2) := (ih (fun k => g (k + 1))).symm
      rw [htail]
      apply List.ext_getElem?
      intro i
      by_cases hi : i < (n + 1) * 10 * 4
      · rw [encodeWords_getElem? _ i hi]
        by_cases hi40 : i < 40
        · rw [List.getElem?_append_left (by rw [hlen]; exact hi40), encodeWords_getElem? _ i hi40]
          have hfst : ((finProdFinEquiv (m := n + 1) (n := 10)).symm ⟨i / 4, by omega⟩).1.val = 0 := by
            change (i / 4) / 10 = 0; omega
          have hsnd : ((finProdFinEquiv (m := n + 1) (n := 10)).symm ⟨i / 4, by omega⟩).2 =
              ⟨i / 4, by omega⟩ := Fin.ext (by change (i / 4) % 10 = i / 4; omega)
          rw [hfst, hsnd]
        · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
            encodeWords_getElem? _ (i - 40) (by omega)]
          have hfst1 : ((finProdFinEquiv (m := n + 1) (n := 10)).symm ⟨i / 4, by omega⟩).1.val =
              ((finProdFinEquiv (m := n) (n := 10)).symm ⟨(i - 40) / 4, by omega⟩).1.val + 1 := by
            change (i / 4) / 10 = ((i - 40) / 4) / 10 + 1; omega
          have hsnd1 : ((finProdFinEquiv (m := n + 1) (n := 10)).symm ⟨i / 4, by omega⟩).2 =
              ((finProdFinEquiv (m := n) (n := 10)).symm ⟨(i - 40) / 4, by omega⟩).2 := by
            apply Fin.ext; change (i / 4) % 10 = ((i - 40) / 4) % 10; omega
          have hmod : i % 4 = (i - 40) % 4 := by omega
          rw [hfst1, hsnd1, hmod]
      · rw [List.getElem?_eq_none (by rw [Run.encodedLength]; omega),
          List.getElem?_eq_none (by rw [List.length_append, hlen, Run.encodedLength]; omega)]
  exact h1 20 f

"""
    src += "\n".join(empty_lemmas) + "\n\n"
    src += "\n".join(emit_pub_defs("transfer", t)) + "\n"
    src += "\n".join(emit_pub_defs("withdrawal", w)) + "\n"
    src += emit_stmt_proof("transfer", t, "transferStatement") + "\n"
    src += emit_stmt_proof("withdrawal", w, "withdrawalStatement") + "\n"

    src += """def transferOffer : Offer where
  pay := transferPay
  env := transferEnv
  proof := V2Model.D1Route.Linked.transferProof.data
  claims := transferClaims
  order := transferOrd
  counters := ⟨fun _ => 0, 2⟩

def withdrawalOffer : Offer where
  pay := withdrawalPay
  env := withdrawalEnv
  proof := V2Model.D1Route.Linked.withdrawalProof.data
  claims := withdrawalClaims
  order := withdrawalOrd
  counters := ⟨fun _ => 0, 2⟩

def offers : Fin 2 → Offer
  | ⟨0, _⟩ => transferOffer
  | ⟨1, _⟩ => withdrawalOffer

theorem transfer_validate : Payment.validate transferPay = some transferPay.toStatement := by
  rw [Payment.validated]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · refine ⟨?_, ?_, by decide, ?_, fun h => by cases h⟩
    · intro h; have := congrFun h 0; revert this; decide
    · intro h; have := congrFun h 0; revert this; decide
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; have := congrFun h 0; revert this; decide
  · refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hcarry : Payment.carry transferPay.toStatement = 1 := by
      unfold Payment.carry; decide
    rw [hcarry] at hne ⊢
    unfold transferPay transferAfter transferFrontier
    dsimp only
    rw [ite_eq_right hne]
    have hbit : (1 : ℕ).testBit j = false ↔ j ≠ 0 := by
      constructor
      · intro hb h0; subst h0; exact absurd hb (by decide)
      · intro h0
        have hlt : 1 < 2 ^ j := by
          have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j)
          omega
        exact Nat.testBit_lt_two_pow hlt
    by_cases hj0 : j = 0
    · subst hj0; rw [ite_eq_left (Or.inl (by decide))]
    · rw [ite_eq_left (Or.inr (hbit.mpr hj0))]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj0 : j ≠ 0 := fun h0 => by subst h0; exact absurd hbit (by decide)
    unfold transferPay transferFrontier; dsimp only; rw [ite_eq_right hj0]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj1 : j ≠ 1 := fun h1 => by subst h1; exact absurd hbit (by decide)
    unfold transferPay transferAfter; dsimp only; rw [ite_eq_right hj1]

theorem withdrawal_validate : Payment.validate withdrawalPay = some withdrawalPay.toStatement := by
  rw [Payment.validated]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · refine ⟨?_, ?_, by decide, ?_, fun _ => ⟨by decide, by decide, ?_⟩⟩
    · intro h; have := congrFun h 0; revert this; decide
    · intro h; have := congrFun h 0; revert this; decide
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; have := congrFun h 0; revert this; decide
    · intro h; have := congrFun h 0; revert this; decide
  · refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hcarry : Payment.carry withdrawalPay.toStatement = 1 := by
      unfold Payment.carry; decide
    rw [hcarry] at hne ⊢
    unfold withdrawalPay withdrawalAfter withdrawalFrontier
    dsimp only
    rw [ite_eq_right hne]
    have hbit : (1 : ℕ).testBit j = false ↔ j ≠ 0 := by
      constructor
      · intro hb h0; subst h0; exact absurd hb (by decide)
      · intro h0
        have hlt : 1 < 2 ^ j := by
          have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j)
          omega
        exact Nat.testBit_lt_two_pow hlt
    by_cases hj0 : j = 0
    · subst hj0; rw [ite_eq_left (Or.inl (by decide))]
    · rw [ite_eq_left (Or.inr (hbit.mpr hj0))]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj0 : j ≠ 0 := fun h0 => by subst h0; exact absurd hbit (by decide)
    unfold withdrawalPay withdrawalFrontier; dsimp only; rw [ite_eq_right hj0]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj1 : j ≠ 1 := fun h1 => by subst h1; exact absurd hbit (by decide)
    unfold withdrawalPay withdrawalAfter; dsimp only; rw [ite_eq_right hj1]

theorem transfer_change_sentinel : V2Model.NonEmptySentinel transferPay.change := by
  change (1698500941 : M) ≠ 0; decide

theorem transfer_recipient_sentinel : V2Model.NonEmptySentinel transferPay.recipient := by
  change (878246822 : M) ≠ 0; decide

theorem withdrawal_change_sentinel : V2Model.NonEmptySentinel withdrawalPay.change := by
  change (477582924 : M) ≠ 0; decide

theorem offers_serials : (offers 0).pay.nullifier ≠ (offers 1).pay.nullifier := by
  intro h
  have h0 : (821423474 : M) = (2109873211 : M) := congrFun h 0
  revert h0; decide

theorem frameBytes_of_parts (x cl body : Bytes) (r n : ℕ) (tag : Bytes)
    (hs : shape r = some (tag, n))
    (hp : Sequential.pieces x cl r n = body)
    (hh : r ≤ 27 → slice x (recordOffset r) 5 = tag ++ le32 n)
    (hl : body.length = n)
    (hw : r ≠ 4 → if r = 33 then wordsOK (body.drop 32) 240 else wordsOK body n) :
    frameBytes x cl r = some ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body) := by
  unfold frameBytes
  rw [hs]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hp, ite_eq_left ⟨hh, hl, hw⟩]

#print axioms transfer_publicBytes_eq
#print axioms withdrawal_publicBytes_eq
#print axioms transfer_validate
#print axioms withdrawal_validate
#print axioms offers_serials
end V2Model.D1Replay
"""
    return src


def emit_all() -> dict[str, str]:
    t, w = rd.load_both()
    rows_a = [r for r in rd.ROW_LIST if r <= 26]
    rows_b = [r for r in rd.ROW_LIST if r >= 27]
    files: dict[str, str] = {}
    files["Public.lean"] = gen_public(t, w)
    files["TProof.lean"] = la.gen_proof_module("t", "transferProof", t)
    files["TFramesA.lean"] = la.gen_frames_module("t", "TProof", "transferClaims", rows_a, t)
    files["TFramesB.lean"] = la.gen_frames_module("t", "TProof", "transferClaims", rows_b, t)
    files["WProof.lean"] = la.gen_proof_module("w", "withdrawalProof", w)
    files["WFramesA.lean"] = la.gen_frames_module("w", "WProof", "withdrawalClaims", rows_a, w)
    files["WFramesB.lean"] = la.gen_frames_module("w", "WProof", "withdrawalClaims", rows_b, w)
    files["TOpenData0.lean"] = la.gen_opendata_module("t", "TProof", list(range(0, 11)), t)
    files["TOpenData1.lean"] = la.gen_opendata_module("t", "TProof", list(range(11, 21)), t)
    files["WOpenData0.lean"] = la.gen_opendata_module("w", "WProof", list(range(0, 11)), w)
    files["WOpenData1.lean"] = la.gen_opendata_module("w", "WProof", list(range(11, 21)), w)
    files["TransData.lean"] = la.gen_transdata_module(t, w)
    all_m = la.build_merkle_list(t, w)
    for c in range(4):
        files[f"Merkle{c}.lean"] = la.gen_merkle_chunk(c, all_m)
    files["Trace.lean"] = la.gen_trace_module()
    files["TRecord.lean"] = lb1.gen_record_module("t", 0, "transferPay", "transferEnv", "transferClaims", t)
    files["WRecord.lean"] = lb1.gen_record_module("w", 190, "withdrawalPay", "withdrawalEnv", "withdrawalClaims", w)
    files["RouteAll.lean"] = lb1.gen_route_all_module(t, w)
    files["TCoins.lean"] = lb1.gen_coins_module("t", 0, "transferOrd", "TRecord", t)
    files["WCoins.lean"] = lb1.gen_coins_module("w", 190, "withdrawalOrd", "WRecord", w)
    files["TGeom.lean"] = lb1.gen_geom_module("t", "transferOrd", "TCoins", "TOpenData0", "TOpenData1", t)
    files["WGeom.lean"] = lb1.gen_geom_module("w", "withdrawalOrd", "WCoins", "WOpenData0", "WOpenData1", w)
    m_lookup = lb2.build_merkle_lookup(t, w)
    for P, pfx, base, offer_idx, pay_n, claims_n, ord_n, d in [
        ("T", "t", 0, 0, "transferPay", "transferClaims", "transferOrd", t),
        ("W", "w", 190, 1, "withdrawalPay", "withdrawalClaims", "withdrawalOrd", w),
    ]:
        files[f"{P}Merkle.lean"] = lb2.gen_merkle_module(pfx, ord_n, f"{P}Geom", d, m_lookup)
        files[f"{P}Area.lean"] = lb2.gen_area_module(pfx, ord_n, f"{P}Merkle", d)
        files[f"{P}Open0.lean"] = lb2.gen_open_chunk(pfx, ord_n, f"{P}Geom", list(range(0, 7)), d)
        files[f"{P}Open1.lean"] = lb2.gen_open_chunk(pfx, ord_n, f"{P}Geom", list(range(7, 14)), d)
        files[f"{P}Open2.lean"] = lb2.gen_open_chunk(pfx, ord_n, f"{P}Geom", list(range(14, 21)), d)
        files[f"{P}Semantic.lean"] = lb2.gen_semantic_module(pfx, base, pay_n, f"{P}Coins", d)
        files[f"{P}Final.lean"] = lb2.gen_final_module(
            pfx, base, pay_n, claims_n, ord_n, f"{P}Semantic", [f"{P}Open0", f"{P}Open1", f"{P}Open2"], d
        )
        files[f"{P}Accept.lean"] = lb2.gen_accept_module(pfx, offer_idx, f"{P}Area", f"{P}Final")
    return files


def check_forbidden(name: str, text: str) -> None:
    for tok in FORBIDDEN_TOKENS:
        if tok in text:
            raise ValueError(f"Forbidden token {tok!r} found in {name}")


def main() -> None:
    ap = argparse.ArgumentParser()
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--check", action="store_true")
    args = ap.parse_args()

    files = emit_all()
    for name, content in files.items():
        check_forbidden(name, content)
        path = HERE / name
        if args.write:
            path.write_text(content)
            h = hashlib.sha256(content.encode()).hexdigest()[:12]
            print(f"wrote {name} ({len(content)} B, sha256={h})")
        else:
            if not path.exists():
                raise SystemExit(f"missing {name}")
            if path.read_text() != content:
                raise SystemExit(f"mismatch {name}")
            print(f"ok {name}")


if __name__ == "__main__":
    main()
