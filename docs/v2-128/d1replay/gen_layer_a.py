"""Layer A generators: Proof/Format/Frames, OpenData, TransData, Merkle0..3, Trace."""

from __future__ import annotations

import replay_data as rd


def lit_hex(b: bytes) -> str:
    return hex(int.from_bytes(b, "little"))


def packed_expr(b: bytes) -> str:
    return f"(D1Inst.T.packed {len(b)} {lit_hex(b)}).data"


def dig_lit(d: bytes) -> str:
    v = int.from_bytes(d, "little")
    return f"(⟨{hex(v)}, by norm_num [V2.Sound.RO.radix]⟩ : RO.Digest)"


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


def build_sub_tree_skeleton(subtrees: list[tuple], name_pfx: str) -> tuple:
    """Build a binary tree matching `get_depth_subtrees(tree, 4)` whose leaves are named subtrees."""
    assert len(subtrees) == 16

    def rec(lo: int, hi: int) -> tuple:
        if hi - lo == 1:
            st = subtrees[lo]
            return ("sub", st[1], st[2], f"{name_pfx}Sub{lo}", st)
        mid = (lo + hi) // 2
        L = rec(lo, mid)
        R = rec(mid, hi)
        return ("cat", L[1], L[2] + R[2], L, R)

    return rec(0, 16)


def sub_skeleton_term(skel: tuple) -> str:
    if skel[0] == "sub":
        return skel[3]
    return f"(D1Inst.T.cat {sub_skeleton_term(skel[3])} {sub_skeleton_term(skel[4])})"


def build_fast_slice(tree: tuple, off: int, length: int) -> tuple[str, tuple, list[bytes], str]:
    """Return (rhs_expr, chunk_tree, leaf_bytes, term_proof) for `slice <tree>.data off length`.

    Works on both full `Blob` trees and `sub`-skeleton trees (descending into `sub` leaves only
    when touched). Zero `Blob.size` rewrites needed because `Blob m` carries `m` in its type!
    """
    kind = tree[0]
    t_len = tree[2]
    assert 0 <= off and off + length <= t_len, (kind, tree[1], t_len, off, length)
    if kind == "sub":
        # Descend directly into the internal subtree!
        return build_fast_slice(tree[4], off, length)
    if kind == "leaf":
        b = tree[3][off : off + length]
        rhs = packed_expr(b)
        proof = f"(slice_packed {t_len} {lit_hex(tree[3])} {off} {length} {lit_hex(b)} (by decide) rfl)"
        return rhs, ("leaf", b), [b], proof
    L, R = tree[3], tree[4]
    a_len = L[2]
    if off + length <= a_len:
        rhs, ct, bs, sub = build_fast_slice(L, off, length)
        proof = f"((slice_cat_left _ _ {off} {length} (by decide)).trans {sub})"
        return rhs, ct, bs, proof
    if a_len <= off:
        rhs, ct, bs, sub = build_fast_slice(R, off - a_len, length)
        proof = f"((slice_cat_right_eq _ _ {off} {length} {off - a_len} (by decide) (by decide)).trans {sub})"
        return rhs, ct, bs, proof
    l_len = a_len - off
    r_len = off + length - a_len
    lrhs, lct, lbs, lsub = build_fast_slice(L, off, l_len)
    rrhs, rct, rbs, rsub = build_fast_slice(R, 0, r_len)
    rhs = f"({lrhs} ++ {rrhs})"
    proof = (
        f"((slice_cat_split_eq _ _ {off} {length} {l_len} {r_len} "
        f"(by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) {lsub} {rsub}))"
    )
    return rhs, ("cat", lct, rct), lbs + rbs, proof


def chunk_tree_len(ct: tuple) -> int:
    if ct[0] == "leaf":
        return len(ct[1])
    return chunk_tree_len(ct[1]) + chunk_tree_len(ct[2])


def build_wordsOK_tree(ct: tuple) -> str:
    """Term proof of `wordsOK <expr> <len>` matching a chunk tree (every leaf length % 4 == 0)."""
    if ct[0] == "leaf":
        b = ct[1]
        assert len(b) % 4 == 0
        return f"(wordsOK_packed {len(b) // 4} {lit_hex(b)} (by decide))"
    ml = chunk_tree_len(ct[1])
    mr = chunk_tree_len(ct[2])
    assert ml % 4 == 0 and mr % 4 == 0
    return f"(wordsOK_append _ _ {ml} {mr} (by decide) {build_wordsOK_tree(ct[1])} {build_wordsOK_tree(ct[2])})"


def build_wordsOK_list(chunks: list[bytes]) -> str:
    """Term proof of `wordsOK <right-nested packed concat> <len>`."""
    if not chunks:
        return "wordsOK_nil"
    if len(chunks) == 1:
        b = chunks[0]
        assert len(b) % 4 == 0
        return f"(wordsOK_packed {len(b) // 4} {lit_hex(b)} (by decide))"
    head = chunks[0]
    tail_len = sum(len(c) for c in chunks[1:])
    assert len(head) % 4 == 0 and tail_len % 4 == 0
    return (
        f"(wordsOK_append _ _ {len(head)} {tail_len} (by decide) "
        f"(wordsOK_packed {len(head) // 4} {lit_hex(head)} (by decide)) "
        f"{build_wordsOK_list(chunks[1:])})"
    )


def packed_cat_expr(chunks: list[bytes]) -> str:
    if not chunks:
        return "[]"
    if len(chunks) == 1:
        return packed_expr(chunks[0])
    return f"({packed_expr(chunks[0])} ++ {packed_cat_expr(chunks[1:])})"


def emit_rechunk(src_chunks: list[bytes], dst_chunks: list[bytes], indent: str = "  ") -> str:
    """Deterministic O(1)-per-step proof transforming right-nested `src_chunks` to `dst_chunks`."""
    assert b"".join(src_chunks) == b"".join(dst_chunks)
    if not src_chunks and not dst_chunks:
        return "rfl"
    if src_chunks == dst_chunks:
        if len(src_chunks) <= 2:
            return "rfl"
        return f"try simp only [List.append_assoc]\n{indent}try rfl"
    s = list(src_chunks)
    t = list(dst_chunks)
    lines: list[str] = ["try simp only [List.append_assoc]"] if (len(s) > 2 or len(t) > 2) else []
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
    return f"\n{indent}".join(lines)


def canon_body_chunks(r: int, body: bytes) -> list[bytes]:
    if not body:
        return []
    if r == 33:
        assert len(body) == 272
        return [body[:32], body[32:160], body[160:272]]
    return [body[i : i + 128] for i in range(0, len(body), 128)]


def frame_body_offset(r: int) -> int | None:
    if r <= 27:
        return rd.record_offset(r) + 5
    if r == 30:
        return 8040
    if r == 31:
        return 9840
    if r == 32:
        return 9880
    if r == 33:
        return 10120
    if r == 34:
        return 10392
    if 50 <= r <= 55:
        return 64472 + 80 * (r - 50)
    return None


def gen_proof_module(pfx: str, blob_name: str, d: dict) -> str:
    """Emit `TProof.lean` or `WProof.lean`: 16 subtrees, roots, and `format`."""
    x = d["proof_bytes"]
    tree = build_blob_tree(x)
    subs = get_depth_subtrees(tree, 4)
    skel = build_sub_tree_skeleton(subs, pfx)

    lines: list[str] = [
        f"""import d1replay.Public

/-!
# {pfx.upper()} proof subtrees, roots, and `Sequential.format` proof
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
"""
    ]

    # 16 depth-4 subtrees
    for i, st in enumerate(subs):
        lines.append(f"def {pfx}Sub{i} : D1Inst.T.Blob {st[2]} := {blob_term(st)}\n")

    lines.append(f"def {pfx}SubTree : D1Inst.T.Blob 65372 := {sub_skeleton_term(skel)}\n")
    lines.append(f"abbrev {pfx}Proof : Bytes := V2Model.D1Route.Linked.{blob_name}.data\n")
    lines.append(
        f"theorem {pfx}Proof_eq : {pfx}Proof = {pfx}SubTree.data := rfl\n"
    )

    # 3 Merkle roots
    for rname, roff in [("Root1", 16), ("Root2", 73), ("RootV", 10120)]:
        rb = x[roff : roff + 32]
        _, _, bs, sp = build_fast_slice(skel, roff, 32)
        lines.append(f"def {pfx}{rname} : RO.Digest := {dig_lit(rb)}")
        lines.append(f"theorem {pfx}{rname}_slice : slice {pfx}Proof {roff} 32 = octets {pfx}{rname} := by")
        lines.append(f"  rw [octets_eq_packed, {pfx}Proof_eq]; unfold {pfx}{rname}; dsimp only")
        lines.append(f"  refine ({sp}).trans ?_")
        lines.append(f"  {emit_rechunk(bs, [rb])}\n")

    # Format proof: magic prefix + 21 opening wordsOK pairs
    magic_b = x[:16]
    _, _, mbs, msp = build_fast_slice(skel, 0, 16)
    assert mbs == [magic_b]
    lines.append(
        f"""private theorem {pfx}Fmt_magic :
    {pfx}Proof.take 16 = "ASPIS5F4".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
  have h1 : slice {pfx}Proof 0 16 = {packed_expr(magic_b)} := by
    rw [{pfx}Proof_eq]; exact {msp}
  have h2 : "ASPIS5F4".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 = {packed_expr(magic_b)} :=
    eq_packed_of_check _ 16 {lit_hex(magic_b)} rfl rfl
  simpa [slice] using h1.trans h2.symm
"""
    )

    for j in range(21):
        o = 12952 + 928 * j
        rhs1, ct1, _, sp1 = build_fast_slice(skel, o, 672)
        rhs2, ct2, _, sp2 = build_fast_slice(skel, o + 736, 160)
        lines.append(
            f"""private theorem {pfx}Fmt_open_{j} :
    wordsOK (slice {pfx}Proof {o} 672) 672 ∧ wordsOK (slice {pfx}Proof {o + 736} 160) 160 := by
  refine ⟨?_, ?_⟩
  · have h : slice {pfx}Proof {o} 672 = {rhs1} := by rw [{pfx}Proof_eq]; exact {sp1}
    rw [h]; exact {build_wordsOK_tree(ct1)}
  · have h : slice {pfx}Proof {o + 736} 160 = {rhs2} := by rw [{pfx}Proof_eq]; exact {sp2}
    rw [h]; exact {build_wordsOK_tree(ct2)}
"""
        )

    lines.append(
        f"""theorem {pfx}Format : Sequential.format {pfx}Proof := by
  refine ⟨V2Model.D1Route.Linked.{blob_name}.size, {pfx}Fmt_magic, ?_⟩
  intro i hi
  interval_cases i
"""
    )
    for j in range(21):
        lines.append(f"  · exact {pfx}Fmt_open_{j}")
    lines.append("")
    lines.append(f"#print axioms {pfx}Format")
    lines.append(f"#print axioms {pfx}RootV_slice")
    lines.append("end V2Model.D1Replay\n")
    return "\n".join(lines)


def gen_frames_module(pfx: str, proof_mod: str, claims_name: str, row_subset: list[int], d: dict) -> str:
    """Emit `{P}FramesA.lean` or `{P}FramesB.lean`: `frameBytes`, lengths, and keySig accessors."""
    x = d["proof_bytes"]
    tree = build_blob_tree(x)
    subs = get_depth_subtrees(tree, 4)
    skel = build_sub_tree_skeleton(subs, pfx)

    lines: list[str] = [
        f"""import d1replay.{proof_mod}

/-!
# {pfx.upper()} frame bodies, `frameBytes`, lengths, and `keySig` accessors (rows {row_subset[0]}..{row_subset[-1]})
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
"""
    ]

    for r in row_subset:
        tag, n = rd.row_shape(r)
        frame = d["frames"][r]
        hdr_bytes = frame[2 : 2 + len(tag) + 4]
        body = frame[2 + len(tag) + 4 :]
        assert len(body) == n

        tag_lean = "[" + ", ".join(str(b) for b in tag) + "]"
        pre_lean = f"[0, {(160 + r) & 0xFF}] ++ ({tag_lean} ++ le32 {n})"

        if r == 49:
            lines.append(f"def {pfx}Body_{r} : Bytes := {claims_name}")
        elif n == 0:
            lines.append(f"def {pfx}Body_{r} : Bytes := []")
        else:
            chunks = canon_body_chunks(r, body)
            lines.append(f"def {pfx}Body_{r} : Bytes := {packed_cat_expr(chunks)}")

        lines.append(f"def {pfx}Frame_{r} : Bytes := {pre_lean} ++ {pfx}Body_{r}")

        # Prove Sequential.pieces x claims r n = Body_r
        lines.append(f"theorem {pfx}Pieces_{r} : Sequential.pieces {pfx}Proof {claims_name} {r} {n} = {pfx}Body_{r} := by")
        if r == 49:
            lines.append("  rfl")
        elif n == 0:
            if r <= 27:
                lines.append(
                    f"  have h0 : ∀ x cl, Sequential.pieces x cl {r} 0 = slice x {rd.record_offset(r) + 5} 0 :=\n"
                    f"    fun _ _ => by unfold Sequential.pieces recordOffset; simp\n"
                    f"  rw [h0, slice_zero]; rfl"
                )
            else:
                lines.append(
                    f"  have h0 : ∀ x cl, Sequential.pieces x cl {r} 0 = [] :=\n"
                    f"    fun _ _ => by unfold Sequential.pieces; simp\n"
                    f"  exact h0 _ _"
                )
        else:
            boff = frame_body_offset(r)
            assert boff is not None
            _, _, bs, sp = build_fast_slice(skel, boff, n)
            dst_chunks = canon_body_chunks(r, body)
            if r <= 27:
                lines.append(
                    f"  have h0 : ∀ x cl, Sequential.pieces x cl {r} {n} = slice x {boff} {n} :=\n"
                    f"    fun _ _ => by unfold Sequential.pieces recordOffset; simp"
                )
            else:
                lines.append(
                    f"  have h0 : ∀ x cl, Sequential.pieces x cl {r} {n} = slice x {boff} {n} :=\n"
                    f"    fun _ _ => by unfold Sequential.pieces; simp"
                )
            lines.append(f"  rw [h0, {pfx}Proof_eq]; unfold {pfx}Body_{r}")
            lines.append(f"  refine ({sp}).trans ?_")
            lines.append(f"  {emit_rechunk(bs, dst_chunks)}")

        # Prove frameBytes via abstract `frameBytes_of_parts` (zero kernel unfolding of `tProof`)
        lines.append(f"theorem {pfx}FrameBytes_{r} : frameBytes {pfx}Proof {claims_name} {r} = some {pfx}Frame_{r} := by")
        lines.append(
            f"  refine frameBytes_of_parts {pfx}Proof {claims_name} {pfx}Body_{r} {r} {n} {tag_lean} "
            f"(by decide) {pfx}Pieces_{r} ?_ ?_ ?_"
        )
        # 1) header check for r <= 27
        if r <= 27:
            roff = rd.record_offset(r)
            _, _, hbs, hsp = build_fast_slice(skel, roff, 5)
            lines.append(f"  · intro _")
            lines.append(f"    rw [show recordOffset {r} = {roff} by decide]")
            lines.append(f"    have h1 : slice {pfx}Proof {roff} 5 = {packed_expr(hdr_bytes)} := by")
            lines.append(f"      rw [{pfx}Proof_eq]; refine ({hsp}).trans ?_")
            lines.append(f"      {emit_rechunk(hbs, [hdr_bytes], '      ')}")
            lines.append(f"    have h2 : ({tag_lean} ++ le32 {n}) = {packed_expr(hdr_bytes)} :=")
            lines.append(f"      eq_packed_of_check _ 5 {lit_hex(hdr_bytes)} rfl rfl")
            lines.append(f"    exact h1.trans h2.symm")
        else:
            lines.append(f"  · intro h; exact absurd h (by decide)")
        # 2) data.length = n
        if r == 49:
            lines.append(f"  · exact (D1Inst.T.packed 80 _).size")
        elif n == 0:
            lines.append(f"  · rfl")
        else:
            chunks_len = len(canon_body_chunks(r, body))
            if chunks_len == 1:
                lines.append(f"  · unfold {pfx}Body_{r}; exact D1Inst.T.Sized.size _")
            else:
                lines.append(f"  · unfold {pfx}Body_{r}; simp only [List.length_append, D1Inst.T.Sized.size]")
        # 3) wordsOK check
        if r == 4:
            lines.append(f"  · intro h; exact absurd rfl h")
        elif r == 33:
            c33 = canon_body_chunks(33, body)
            lines.append(f"  · intro _; rw [ite_eq_left rfl]")
            lines.append(f"    have hd : ({pfx}Body_33).drop 32 = {packed_cat_expr(c33[1:])} := by")
            lines.append(f"      unfold {pfx}Body_33")
            lines.append(f"      rw [List.drop_append_of_le_length (by rw [D1Inst.T.Sized.size])]")
            lines.append(f"      simp [D1Inst.T.Sized.size]")
            lines.append(f"    rw [hd]; exact {build_wordsOK_list(c33[1:])}")
        elif r == 49:
            lines.append(f"  · intro _; rw [ite_eq_right (by decide)]")
            lines.append(f"    unfold {pfx}Body_49 {claims_name}")
            lines.append(f"    exact wordsOK_packed 20 {lit_hex(body)} (by decide)")
        elif n == 0:
            lines.append(f"  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil")
        else:
            chunks = canon_body_chunks(r, body)
            lines.append(f"  · intro _; rw [ite_eq_right (by decide)]")
            lines.append(f"    unfold {pfx}Body_{r}; exact {build_wordsOK_list(chunks)}")

        # Frame length & keySig byte accessors (b0, b1, b2, b3, b56)
        flen = len(frame)
        b0, b1, b2, b3 = frame[0], frame[1], frame[2], frame[3]
        b56 = frame[56] if flen > 56 else 0
        pre_len = 2 + len(tag) + 4
        lines.append(
            f"theorem {pfx}Frame_len_{r} : ({pfx}Frame_{r}).length = {flen} := by\n"
            f"  unfold {pfx}Frame_{r} {pfx}Body_{r}"
            + (f" {claims_name}" if r == 49 else "")
            + ("\n  simp [le32]" if n == 0 else "\n  simp [le32, D1Inst.T.Sized.size]")
        )
        lines.append(
            f"theorem {pfx}Frame_sig_{r} :\n"
            f"    ({pfx}Frame_{r})[0]?.getD 0 = {b0} ∧ ({pfx}Frame_{r})[1]?.getD 0 = {b1} ∧\n"
            f"    ({pfx}Frame_{r})[2]?.getD 0 = {b2} ∧ ({pfx}Frame_{r})[3]?.getD 0 = {b3} ∧\n"
            f"    ({pfx}Frame_{r})[56]?.getD 0 = {b56} := by"
        )
        lines.append(f"  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩")
        if flen <= 56:
            lines.append(
                f"  rw [List.getElem?_eq_none (by rw [{pfx}Frame_len_{r}]; decide)]; rfl"
            )
        else:
            idx_in_body = 56 - pre_len
            chunks = [body] if r == 49 else canon_body_chunks(r, body)
            # First chunk is either 32 (r=33), 80 (r=49/50..55), or 128!
            if idx_in_body < len(chunks[0]):
                c0 = chunks[0]
                lines.append(f"  unfold {pfx}Frame_{r} {pfx}Body_{r}" + (f" {claims_name}" if r == 49 else ""))
                lines.append(
                    f"  have hpre : ([0, {(160 + r) & 0xFF}] ++ ({tag_lean} ++ le32 {n}) : Bytes).length = {pre_len} := by decide"
                )
                lines.append(f"  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]")
                if len(chunks) > 1:
                    lines.append(f"  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]")
                lines.append(f"  rw [packed_getElem? {len(c0)} {lit_hex(c0)} {idx_in_body}]; decide")
            else:
                # Only r == 33 has chunk0 = 32, pre_len = 6, idx_in_body = 50 -> offset 18 in chunk1 (128 B)!
                assert r == 33 and len(chunks[0]) == 32
                idx2 = idx_in_body - 32
                c1 = chunks[1]
                lines.append(f"  unfold {pfx}Frame_{r} {pfx}Body_{r}")
                lines.append(
                    f"  have hpre : ([0, {(160 + r) & 0xFF}] ++ ({tag_lean} ++ le32 {n}) : Bytes).length = {pre_len} := by decide"
                )
                lines.append(f"  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]")
                lines.append(
                    f"  rw [List.getElem?_append_right (by rw [D1Inst.T.Sized.size]; decide), D1Inst.T.Sized.size]"
                )
                lines.append(f"  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]")
                lines.append(f"  rw [packed_getElem? {len(c1)} {lit_hex(c1)} {idx2}]; decide")
        lines.append("")

    lines.append(f"#print axioms {pfx}FrameBytes_{row_subset[-1]}")
    lines.append("end V2Model.D1Replay\n")
    return "\n".join(lines)


def gen_opendata_module(pfx: str, proof_mod: str, q_range: list[int], d: dict) -> str:
    """Emit `{P}OpenData0.lean` or `{P}OpenData1.lean`: leaves, `openingsAt`, `leaf`, and `hint`s."""
    x = d["proof_bytes"]
    tree = build_blob_tree(x)
    subs = get_depth_subtrees(tree, 4)
    skel = build_sub_tree_skeleton(subs, pfx)

    lines: list[str] = [
        f"""import d1replay.{proof_mod}

/-!
# {pfx.upper()} opening leaves, `openingsAt`, `Exchange.leaf`, and geometry `hint` proofs (queries {q_range[0]}..{q_range[-1]})
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
"""
    ]

    for j in q_range:
        o = 12952 + 928 * j
        oA = x[o : o + 512]
        oB = x[o + 512 : o + 672]
        oS1 = x[o + 672 : o + 704]
        oS2 = x[o + 704 : o + 736]
        oF = x[o + 736 : o + 896]
        oSF = x[o + 896 : o + 928]

        cA = [oA[k : k + 128] for k in range(0, 512, 128)]
        cB = [oB[:128], oB[128:160]]
        cF = [oF[:128], oF[128:160]]

        lines.append(f"def {pfx}OpenA_{j} : Bytes := {packed_cat_expr(cA)}")
        lines.append(f"def {pfx}OpenB_{j} : Bytes := {packed_cat_expr(cB)}")
        lines.append(f"def {pfx}OpenS1_{j} : Bytes := {packed_expr(oS1)}")
        lines.append(f"def {pfx}OpenS2_{j} : Bytes := {packed_expr(oS2)}")
        lines.append(f"def {pfx}OpenF_{j} : Bytes := {packed_cat_expr(cF)}")
        lines.append(f"def {pfx}OpenSF_{j} : Bytes := {packed_expr(oSF)}")
        lines.append(f"def {pfx}Leaf1_{j} : Bytes := [0x10, 0x71] ++ {pfx}OpenA_{j} ++ {pfx}OpenS1_{j}")
        lines.append(f"def {pfx}Leaf2_{j} : Bytes := [0x10, 0xf1] ++ {pfx}OpenB_{j} ++ {pfx}OpenS2_{j}")
        lines.append(f"def {pfx}LeafF_{j} : Bytes := [0x10, 0x72] ++ {pfx}OpenF_{j} ++ {pfx}OpenSF_{j}")

        # Slice proofs for all 6 pieces -> openingsAt
        pieces_info = [
            ("hA", o, 512, cA, f"{pfx}OpenA_{j}"),
            ("hS1", o + 672, 32, [oS1], f"{pfx}OpenS1_{j}"),
            ("hB", o + 512, 160, cB, f"{pfx}OpenB_{j}"),
            ("hS2", o + 704, 32, [oS2], f"{pfx}OpenS2_{j}"),
            ("hF", o + 736, 160, cF, f"{pfx}OpenF_{j}"),
            ("hSF", o + 896, 32, [oSF], f"{pfx}OpenSF_{j}"),
        ]
        lines.append(
            f"theorem {pfx}OpeningsAt_{j} :\n"
            f"    openingsAt {pfx}Proof ⟨{j}, by decide⟩ = ({pfx}Leaf1_{j}, {pfx}Leaf2_{j}, {pfx}LeafF_{j}) := by"
        )
        for hname, soff, slen, dst, defname in pieces_info:
            _, _, bs, sp = build_fast_slice(skel, soff, slen)
            lines.append(f"  have {hname} : slice {pfx}Proof {soff} {slen} = {defname} := by")
            lines.append(f"    rw [{pfx}Proof_eq]; unfold {defname}; refine ({sp}).trans ?_")
            lines.append(f"    {emit_rechunk(bs, dst, '    ')}")
        lines.append(f"  unfold openingsAt {pfx}Leaf1_{j} {pfx}Leaf2_{j} {pfx}LeafF_{j}")
        lines.append(
            f"  dsimp only; rw [show 12952 + 928 * {j} = {o} by decide, "
            f"show {o} + 672 = {o + 672} by decide, show {o} + 512 = {o + 512} by decide, "
            f"show {o} + 704 = {o + 704} by decide, show {o} + 736 = {o + 736} by decide, "
            f"show {o} + 896 = {o + 896} by decide, hA, hS1, hB, hS2, hF, hSF]"
        )

        # Exchange.leaf proofs + length/head proofs for MerkleEntry
        lines.append(
            f"theorem {pfx}Leaf1_len_{j} : ({pfx}Leaf1_{j}).length = 546 := by\n"
            f"  unfold {pfx}Leaf1_{j} {pfx}OpenA_{j} {pfx}OpenS1_{j}; simp [D1Inst.T.Sized.size]"
        )
        lines.append(
            f"theorem {pfx}Leaf2_len_{j} : ({pfx}Leaf2_{j}).length = 194 := by\n"
            f"  unfold {pfx}Leaf2_{j} {pfx}OpenB_{j} {pfx}OpenS2_{j}; simp [D1Inst.T.Sized.size]"
        )
        lines.append(
            f"theorem {pfx}LeafF_len_{j} : ({pfx}LeafF_{j}).length = 194 := by\n"
            f"  unfold {pfx}LeafF_{j} {pfx}OpenF_{j} {pfx}OpenSF_{j}; simp [D1Inst.T.Sized.size]"
        )
        lines.append(
            f"theorem {pfx}Leaf1_ok_{j} : Exchange.leaf {pfx}Leaf1_{j} :=\n"
            f"  leaf_of_546 _ _ (by unfold {pfx}OpenA_{j}; simp [D1Inst.T.Sized.size]) (D1Inst.T.packed 32 _).size"
        )
        lines.append(
            f"theorem {pfx}Leaf2_ok_{j} : Exchange.leaf {pfx}Leaf2_{j} :=\n"
            f"  leaf_of_194_f1 _ _ (by unfold {pfx}OpenB_{j}; simp [D1Inst.T.Sized.size]) (D1Inst.T.packed 32 _).size"
        )
        lines.append(
            f"theorem {pfx}LeafF_ok_{j} : Exchange.leaf {pfx}LeafF_{j} :=\n"
            f"  leaf_of_194_72 _ _ (by unfold {pfx}OpenF_{j}; simp [D1Inst.T.Sized.size]) (D1Inst.T.packed 32 _).size"
        )

        # 5 geometry hints for query j
        hints = d["geom_data"][j]["hints"]
        lines.append(
            f"theorem {pfx}Hints_{j} :\n"
            + " ∧\n".join(
                f"    Run.hint {pfx}Proof ⟨{j}, by decide⟩ ⟨{k}, by decide⟩ = {hints[k]}"
                for k in range(5)
            )
            + " := by"
        )
        lines.append("  refine ⟨?_, ?_, ?_, ?_, ?_⟩")
        for k in range(5):
            hoff = 64952 + 20 * j + 4 * k
            hb = x[hoff : hoff + 4]
            w = hints[k]
            assert int.from_bytes(hb, "little") == w
            _, _, bs, sp = build_fast_slice(skel, hoff, 4)
            lines.append(f"  · unfold Run.hint; dsimp only; rw [show 64952 + 20 * {j} + 4 * {k} = {hoff} by decide]")
            lines.append(f"    have hs : slice {pfx}Proof {hoff} 4 = {packed_expr(hb)} := by")
            lines.append(f"      rw [{pfx}Proof_eq]; refine ({sp}).trans ?_")
            lines.append(f"      {emit_rechunk(bs, [hb], '      ')}")
            lines.append(f"    exact (word_eq_of_slice {pfx}Proof {hoff} {lit_hex(hb)} hs).trans (by decide)")
        lines.append("")

    lines.append(f"#print axioms {pfx}OpeningsAt_{q_range[0]}")
    lines.append(f"#print axioms {pfx}Hints_{q_range[-1]}")
    lines.append("end V2Model.D1Replay\n")
    return "\n".join(lines)


def key_sig_nat(k: bytes) -> int:
    s = rd.key_sig(k)
    return (
        s[0] * (1 << 72)
        + s[1] * (1 << 64)
        + s[2] * (1 << 56)
        + s[3] * (1 << 48)
        + s[4] * (1 << 40)
        + s[5] * (1 << 32)
        + s[6] * (1 << 24)
        + s[7] * (1 << 16)
        + s[8] * (1 << 8)
        + s[9]
    )


def emit_btree(idx_expr: str, items: list[str], lo: int = 0, indent: str = "  ") -> str:
    """Emit a balanced `cond (Nat.blt idx mid)` binary tree: O(log N) depth, pure `rfl`, Classical-safe."""
    def rec(sub: list[str], start: int, ind: str) -> str:
        n = len(sub)
        if n == 1:
            return sub[0]
        mid = n // 2
        left = rec(sub[:mid], start, ind + "  ")
        right = rec(sub[mid:], start + mid, ind + "  ")
        return f"cond (Nat.blt {idx_expr} {start + mid})\n{ind}({left})\n{ind}({right})"

    return f"{indent}{rec(items, lo, indent + '  ')}"


def emit_2level_match(idx_expr: str, items: list[str], bucket: int = 32, indent: str = "  ") -> str:
    return emit_btree(idx_expr, items, 0, indent)


def emit_chunked_btree_defs(name: str, ret_ty: str, items: list[str], chunk: int = 32) -> str:
    """Emit `{name}_b0..` (<=chunk leaves each) + top-level `def {name} (i : Fin N)`."""
    n = len(items)
    nb = (n + chunk - 1) // chunk
    out: list[str] = []
    bucket_calls: list[tuple[int, str]] = []
    for b in range(nb):
        lo = b * chunk
        hi = min(n, (b + 1) * chunk)
        out.append(f"private def {name}_b{b} (v : ℕ) : {ret_ty} :=")
        out.append(emit_btree("v", items[lo:hi], lo, "  "))
        bucket_calls.append((lo, f"{name}_b{b} i.val"))

    def rec_top(sub: list[tuple[int, str]], ind: str) -> str:
        if len(sub) == 1:
            return sub[0][1]
        mid = len(sub) // 2
        split_v = sub[mid][0]
        left = rec_top(sub[:mid], ind + "  ")
        right = rec_top(sub[mid:], ind + "  ")
        return f"cond (Nat.blt i.val {split_v})\n{ind}({left})\n{ind}({right})"

    out.append(f"def {name} (i : Fin {n}) : {ret_ty} :=")
    out.append(f"  {rec_top(bucket_calls, '    ')}")
    return "\n".join(out)


def gen_transdata_module(t: dict, w: dict) -> str:
    """Emit `TransData.lean`: 380 transcript queries, O(N) key & digest injectivity, non-Merkle."""
    all_q: list[tuple[str, int, dict]] = []
    for q in t["trans_qs"]:
        all_q.append(("t", 0, q))
    for q in w["trans_qs"]:
        all_q.append(("w", 190, q))
    assert len(all_q) == 380

    dig_vals = [rd.digest_to_int(q["digest"]) for _, _, q in all_q]
    sig_vals = [key_sig_nat(q["key"]) for _, _, q in all_q]
    dig32_vals = [v & 0xFFFFFFFF for v in dig_vals]
    assert len(set(sig_vals)) == 380
    assert len(set(dig32_vals)) == 380

    # Build sorted permutations + inverses for O(N) injectivity
    sig_order = sorted(range(380), key=lambda i: sig_vals[i])
    sig_rank = [0] * 380
    for pos, idx in enumerate(sig_order):
        sig_rank[idx] = pos

    dig_order = sorted(range(380), key=lambda i: dig32_vals[i])
    dig_rank = [0] * 380
    for pos, idx in enumerate(dig_order):
        dig_rank[idx] = pos

    # Helper to express each transcript key cleanly referencing `transDig`, `tFrame_r`, `wFrame_r`
    def key_expr_and_proof(global_idx: int, pfx: str, base: int, q: dict) -> tuple[str, str]:
        kind = q["kind"]
        meta = q["meta"]
        if kind == "init":
            stmt = "V2Model.D1Route.Linked.transferStatement" if pfx == "t" else "V2Model.D1Route.Linked.withdrawalStatement"
            root = f"{pfx}Root1"
            b14 = q["key"][88]
            stmt_b = t["pub_bytes"] if pfx == "t" else w["pub_bytes"]
            assert stmt_b[14] == b14
            expr = f"header ++ {stmt}.data ++ octets {root}"
            proof = f"(keySigNat_init {stmt}.data {root} {stmt}.size {b14} {pfx}Stmt_b14).trans ?_"
            return expr, proof
        elif kind == "absorb":
            r = meta["row"]
            # Find previous state digest index
            prev_bytes = q["key"][:32]
            prev_idx = next(i for i in range(base, global_idx) if all_q[i][2]["digest"] == prev_bytes)
            fr = (t if pfx == "t" else w)["frames"][r]
            flen = len(fr)
            b0, b1, b2, b3 = fr[0], fr[1], fr[2], fr[3]
            b56 = fr[56] if flen > 56 else 0
            expr = f"octets (transDig ⟨{prev_idx}, by decide⟩) ++ {pfx}Frame_{r}"
            proof = (
                f"(keySigNat_octets_frame (transDig ⟨{prev_idx}, by decide⟩) {pfx}Frame_{r} "
                f"{flen} {b0} {b1} {b2} {b3} {b56} {pfx}Frame_len_{r} "
                f"{pfx}Frame_sig_{r}.1 {pfx}Frame_sig_{r}.2.1 {pfx}Frame_sig_{r}.2.2.1 "
                f"{pfx}Frame_sig_{r}.2.2.2.1 {pfx}Frame_sig_{r}.2.2.2.2).trans ?_"
            )
            return expr, proof
        elif kind == "reseed":
            adv_bytes = q["key"][34:]
            adv_idx = next(i for i in range(base, global_idx) if all_q[i][2]["digest"] == adv_bytes)
            expr = f"reseed ++ octets (transDig ⟨{adv_idx}, by decide⟩)"
            proof = f"(keySigNat_reseed (transDig ⟨{adv_idx}, by decide⟩)).trans ?_"
            return expr, proof
        else:
            # squeeze or advance: octets d ++ short_suffix
            prev_bytes = q["key"][:32]
            suf = list(q["key"][32:])
            assert 1 <= len(suf) <= 4
            prev_idx = next(i for i in range(base, global_idx) if all_q[i][2]["digest"] == prev_bytes)
            suf_lean = "[" + ", ".join(str(b) for b in suf) + "]"
            sb = [suf[k] if k < len(suf) else 0 for k in range(4)]
            expr = f"octets (transDig ⟨{prev_idx}, by decide⟩) ++ {suf_lean}"
            proof = (
                f"(keySigNat_octets_short_eq (transDig ⟨{prev_idx}, by decide⟩) {suf_lean} "
                f"{len(suf)} {sb[0]} {sb[1]} {sb[2]} {sb[3]} rfl (by decide) rfl rfl rfl rfl).trans ?_"
            )
            return expr, proof

    # Statement[14]? proof: transferStatement & withdrawalStatement first leaf is 128 bytes
    t_s0 = t["pub_bytes"][:128]
    w_s0 = w["pub_bytes"][:128]
    t_b14 = t["pub_bytes"][14]
    w_b14 = w["pub_bytes"][14]

    key_exprs = []
    key_proofs = []
    for gi, (pfx, base, q) in enumerate(all_q):
        ke, kp = key_expr_and_proof(gi, pfx, base, q)
        key_exprs.append(ke)
        key_proofs.append(kp)

    lines: list[str] = [
        f"""import d1replay.TFramesA
import d1replay.TFramesB
import d1replay.WFramesA
import d1replay.WFramesB

/-!
# Combined 380 transcript queries, O(N) injectivity, and non-Merkle separation
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

attribute [local irreducible] keySigNat

private theorem keySigNat_octets_short_eq (d : RO.Digest) (s : Bytes) (n : ℕ) (b0 b1 b2 b3 : UInt8)
    (hlen : s.length = n) (hn : n ≤ 4)
    (h0 : s[0]?.getD 0 = b0) (h1 : s[1]?.getD 0 = b1)
    (h2 : s[2]?.getD 0 = b2) (h3 : s[3]?.getD 0 = b3) :
    keySigNat (octets d ++ s) =
      (32 + n) * 2 ^ 72 +
      (d.val % 256) * 2 ^ 64 + ((d.val / 256) % 256) * 2 ^ 56 +
      ((d.val / 65536) % 256) * 2 ^ 48 + ((d.val / 16777216) % 256) * 2 ^ 40 +
      b0.toNat * 2 ^ 32 + b1.toNat * 2 ^ 24 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 8 + 0 := by
  rw [keySigNat_octets_short d s (hlen ▸ hn), hlen, h0, h1, h2, h3]

private theorem tStmt_b14 : V2Model.D1Route.Linked.transferStatement.data[14]?.getD 0 = {t_b14} := by
  have h : slice V2Model.D1Route.Linked.transferStatement.data 0 128 = {packed_expr(t_s0)} := by
    unfold V2Model.D1Route.Linked.transferStatement
    exact (slice_cat_left _ _ 0 128 (by decide)).trans
      ((slice_cat_left _ _ 0 128 (by decide)).trans
        ((slice_cat_left _ _ 0 128 (by decide)).trans
          ((slice_cat_left _ _ 0 128 (by decide)).trans (slice_full _))))
  have hg := congrArg (fun l : Bytes => l[14]?.getD 0) h
  simp only [slice, List.drop_zero, List.getElem?_take_of_lt (by decide : 14 < 128)] at hg
  rw [hg, packed_getElem? 128 {lit_hex(t_s0)} 14]; decide

private theorem wStmt_b14 : V2Model.D1Route.Linked.withdrawalStatement.data[14]?.getD 0 = {w_b14} := by
  have h : slice V2Model.D1Route.Linked.withdrawalStatement.data 0 128 = {packed_expr(w_s0)} := by
    unfold V2Model.D1Route.Linked.withdrawalStatement
    exact (slice_cat_left _ _ 0 128 (by decide)).trans
      ((slice_cat_left _ _ 0 128 (by decide)).trans
        ((slice_cat_left _ _ 0 128 (by decide)).trans
          ((slice_cat_left _ _ 0 128 (by decide)).trans (slice_full _))))
  have hg := congrArg (fun l : Bytes => l[14]?.getD 0) h
  simp only [slice, List.drop_zero, List.getElem?_take_of_lt (by decide : 14 < 128)] at hg
  rw [hg, packed_getElem? 128 {lit_hex(w_s0)} 14]; decide

def transDigVal (i : Fin 380) : ℕ :=
"""
        + emit_2level_match("i.val", [hex(v) for v in dig_vals], 32)
        + """

theorem transDigVal_lt (i : Fin 380) : transDigVal i < RO.radix := by
  have h : ∀ j : Fin 380, transDigVal j < 2 ^ 256 := by decide
  simpa [RO.radix] using h i

def transDig (i : Fin 380) : RO.Digest := ⟨transDigVal i, transDigVal_lt i⟩

"""
        + emit_chunked_btree_defs("transKey", "Bytes", key_exprs, 32)
        + """

def transFn (i : Fin 380) : Bytes × RO.Digest := (transKey i, transDig i)

def transSigFn (i : Fin 380) : ℕ :=
"""
        + emit_2level_match("i.val", [str(v) for v in sig_vals], 32)
        + "\n"
    ]

    # Split keySigNat proofs into 12 chunks of 32 (matching the 2-level buckets!)
    nb = (380 + 31) // 32
    for b in range(nb):
        lo = b * 32
        hi = min(380, (b + 1) * 32)
        lines.append(
            f"private theorem transKeySig_b{b} (i : Fin 380) (hlo : {lo} ≤ i.val) (hhi : i.val < {hi}) :\n"
            f"    keySigNat (transKey i) = transSigFn i := by\n"
            f"  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v"
        )
        for gi in range(lo, hi):
            lines.append(f"  · refine {key_proofs[gi]}; change _ = transSigFn ⟨{gi}, by decide⟩; decide")
        lines.append("")

    lines.append(
        """theorem transKeySig_eq (i : Fin 380) :
    keySigNat (transFn i).1 = transSigFn i := by
  have hb : i.val / 32 < 12 := by have := i.isLt; omega
  generalize hq : i.val / 32 = q at hb
  interval_cases q"""
    )
    for b in range(nb):
        lo = b * 32
        hi = min(380, (b + 1) * 32)
        lines.append(f"  · exact transKeySig_b{b} i (by omega) (by have := i.isLt; omega)")

    lines.append(
        """
theorem transNotMerkle (i : Fin 380) {m : Bytes} (hm : isMerkleShape m) :
    m ≠ (transFn i).1 := by
  have hchk : ∀ j : Fin 380,
      let v := transSigFn j
      (v / 2 ^ 72 ≠ 66 ∨ (v / 2 ^ 64) % 256 ≠ 0x52) ∧
      ((v / 2 ^ 72 ≠ 194 ∧ v / 2 ^ 72 ≠ 546) ∨ (v / 2 ^ 64) % 256 ≠ 0x10) := by decide
  obtain ⟨h1, h2⟩ := hchk i
  rw [← transKeySig_eq i] at h1 h2
  exact not_merkle_of_keySigNat hm h1 h2
"""
    )

    lines.append(
        "private def sigOrdFn (i : Fin 380) : Fin 380 :=\n"
        + emit_2level_match("i.val", [f"⟨{x}, by decide⟩" for x in sig_order], 32)
    )
    lines.append(
        "private def sigRankFn (i : Fin 380) : Fin 380 :=\n"
        + emit_2level_match("i.val", [f"⟨{x}, by decide⟩" for x in sig_rank], 32)
    )
    lines.append(
        """theorem transKeyInj : Function.Injective (fun i : Fin 380 => (transFn i).1) := by
  have hsig : Function.Injective transSigFn :=
    injective_of_sorted_nat transSigFn sigOrdFn sigRankFn (by decide) (by decide)
  intro i j hij
  dsimp only at hij
  exact hsig (by rw [← transKeySig_eq i, ← transKeySig_eq j, hij])
"""
    )

    lines.append(
        "private def digOrdFn (i : Fin 380) : Fin 380 :=\n"
        + emit_2level_match("i.val", [f"⟨{x}, by decide⟩" for x in dig_order], 32)
    )
    lines.append(
        "private def digRankFn (i : Fin 380) : Fin 380 :=\n"
        + emit_2level_match("i.val", [f"⟨{x}, by decide⟩" for x in dig_rank], 32)
    )
    lines.append(
        """theorem transDigInj : Function.Injective (fun i : Fin 380 => (transFn i).2) := by
  have h32 : Function.Injective (fun i : Fin 380 => transDigVal i % 2 ^ 32) :=
    injective_of_sorted_nat (fun i => transDigVal i % 2 ^ 32) digOrdFn digRankFn
      (by decide) (by decide)
  intro i j hij
  exact h32 (congrArg (fun d : RO.Digest => d.val % 2 ^ 32) hij)

#print axioms transKeySig_eq
#print axioms transNotMerkle
#print axioms transKeyInj
#print axioms transDigInj
end V2Model.D1Replay
"""
    )
    return "\n".join(lines)


def build_merkle_list(t: dict, w: dict) -> list[tuple[str, bytes, bytes, str, tuple]]:
    """Return combined 2,155 Merkle queries with owner prefix ('t' or 'w')."""
    out = []
    for key, dig, kind, info in t["merkle_qs"]:
        out.append(("t", key, dig, kind, info))
    for key, dig, kind, info in w["merkle_qs"]:
        out.append(("w", key, dig, kind, info))
    assert len(out) == 2155
    return out


def merkle_chunk_bounds() -> list[tuple[int, int]]:
    return [(0, 540), (540, 1080), (1080, 1620), (1620, 2155)]


def gen_merkle_chunk(chunk_idx: int, all_m: list[tuple[str, bytes, bytes, str, tuple]]) -> str:
    lo, hi = merkle_chunk_bounds()[chunk_idx]
    sub = all_m[lo:hi]
    n = len(sub)

    lines: list[str] = [
        f"""import d1replay.TOpenData0
import d1replay.TOpenData1
import d1replay.WOpenData0
import d1replay.WOpenData1

/-!
# Merkle trace chunk {chunk_idx} ({n} entries: global indices {lo}..{hi - 1})
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
"""
    ]

    leaf_map = {"c1": "Leaf1", "c2": "Leaf2", "v": "LeafF"}
    entry_exprs: list[str] = []
    for idx, (pfx, key, dig, kind, info) in enumerate(sub):
        if kind == "leaf":
            tname, j = info
            lname = f"{pfx}{leaf_map[tname]}_{j}"
            if tname == "c1":
                entry = f"MerkleEntry.leaf546 {lname} {pfx}Leaf1_len_{j} rfl {dig_lit(dig)}"
            elif tname == "c2":
                entry = f"MerkleEntry.leaf194 {lname} {pfx}Leaf2_len_{j} rfl {dig_lit(dig)}"
            else:
                entry = f"MerkleEntry.leaf194 {lname} {pfx}LeafF_len_{j} rfl {dig_lit(dig)}"
        else:
            _, _, _, dL, dR = info
            entry = f"MerkleEntry.branch {dig_lit(dL)} {dig_lit(dR)} {dig_lit(dig)}"
        entry_exprs.append(entry)
    lines.append(emit_chunked_btree_defs(f"merkleEntries{chunk_idx}", "MerkleEntry", entry_exprs, 32))

    lines.append(
        f"""
def merkleChunk{chunk_idx} : Exchange.Trace :=
  List.ofFn (fun i : Fin {n} => (merkleEntries{chunk_idx} i).toPair)

theorem merkleChunk{chunk_idx}_len : merkleChunk{chunk_idx}.length = {n} :=
  List.length_ofFn

theorem merkleChunk{chunk_idx}_shape : ∀ p ∈ merkleChunk{chunk_idx}, isMerkleShape p.1 := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact (merkleEntries{chunk_idx} i).isMerkleShape_toPair

theorem merkleChunk{chunk_idx}_mem (i : Fin {n}) :
    (merkleEntries{chunk_idx} i).toPair ∈ merkleChunk{chunk_idx} :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

#print axioms merkleChunk{chunk_idx}_len
#print axioms merkleChunk{chunk_idx}_shape
#print axioms merkleChunk{chunk_idx}_mem
end V2Model.D1Replay
"""
    )
    return "\n".join(lines)


def gen_trace_module() -> str:
    return """import d1replay.TransData
import d1replay.Merkle0
import d1replay.Merkle1
import d1replay.Merkle2
import d1replay.Merkle3

/-!
# Common 2,535-query `Exchange.Trace` for both linked PIN-4 replays
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

def merkleRev : Exchange.Trace :=
  merkleChunk0 ++ merkleChunk1 ++ merkleChunk2 ++ merkleChunk3

theorem merkleRev_len : merkleRev.length = 2155 := by
  simp [merkleRev, merkleChunk0_len, merkleChunk1_len, merkleChunk2_len, merkleChunk3_len]

theorem merkleRev_shape : ∀ p ∈ merkleRev, isMerkleShape p.1 := by
  intro p hp
  simp only [merkleRev, List.mem_append] at hp
  rcases hp with ((h | h) | h) | h
  · exact merkleChunk0_shape p h
  · exact merkleChunk1_shape p h
  · exact merkleChunk2_shape p h
  · exact merkleChunk3_shape p h

def tr : Exchange.Trace := merkleRev ++ mkRevTrace transFn

theorem tr_len : tr.length = 2535 := by
  simp [tr, merkleRev_len, mkRevTrace_length]

theorem tr_entry_trans (i : Fin 380) :
    entry tr (⟨i.val, by omega⟩ : Fin 2535) = some (transFn i) :=
  entry_of_prefix (Q := 2535) merkleRev transFn (by rw [merkleRev_len]) ⟨i.val, by omega⟩ i.isLt

theorem tr_input_trans (i : Fin 380) :
    input tr (⟨i.val, by omega⟩ : Fin 2535) = (transFn i).1 := by
  unfold input
  rw [tr_entry_trans i]; rfl

theorem tr_output_trans (i : Fin 380) :
    output tr (⟨i.val, by omega⟩ : Fin 2535) = (transFn i).2 := by
  unfold output
  rw [tr_entry_trans i]; rfl

theorem tr_beforeRead_trans (i : Fin 380) :
    beforeRead tr (⟨i.val, by omega⟩ : Fin 2535) =
      mkRevTrace (fun j : Fin i.val => transFn ⟨j.val, by omega⟩) :=
  beforeRead_of_prefix (Q := 2535) merkleRev transFn (by rw [merkleRev_len]) ⟨i.val, by omega⟩ (le_of_lt i.isLt)

theorem tr_lookup_trans (i : Fin 380) :
    tr.lookup (transFn i).1 = some (transFn i).2 := by
  unfold tr
  rw [lookup_append_of_forall_ne merkleRev (mkRevTrace transFn) (transFn i).1
    (fun p hp => transNotMerkle i (merkleRev_shape p hp))]
  exact lookup_mkRevTrace transFn (fun a b hab h => hab (transKeyInj h)) i

theorem tr_mem_c0 (i : Fin 540) : (merkleEntries0 i).toPair ∈ tr := by
  simp only [tr, merkleRev, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (merkleChunk0_mem i))))

theorem tr_mem_c1 (i : Fin 540) : (merkleEntries1 i).toPair ∈ tr := by
  simp only [tr, merkleRev, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (merkleChunk1_mem i))))

theorem tr_mem_c2 (i : Fin 540) : (merkleEntries2 i).toPair ∈ tr := by
  simp only [tr, merkleRev, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (merkleChunk2_mem i)))

theorem tr_mem_c3 (i : Fin 535) : (merkleEntries3 i).toPair ∈ tr := by
  simp only [tr, merkleRev, List.mem_append]
  exact Or.inl (Or.inr (merkleChunk3_mem i))

#print axioms tr_len
#print axioms tr_input_trans
#print axioms tr_output_trans
#print axioms tr_lookup_trans
#print axioms tr_mem_c0
end V2Model.D1Replay
"""
