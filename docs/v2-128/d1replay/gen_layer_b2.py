"""Layer B2 generators: Merkle, Area, Open0..2, Semantic, Final, Accept."""

from __future__ import annotations

import replay_data as rd
import gen_layer_a as la
import gen_layer_b1 as lb1
import terminal_witness as tw


def chunks_list_lit(chunks: list[bytes]) -> str:
    return "[" + ", ".join(f"({len(c)}, {la.lit_hex(c)})" for c in chunks) + "]"


def build_merkle_lookup(t: dict, w: dict) -> dict[bytes, tuple[int, int]]:
    """Map every Merkle key bytes -> (chunk_idx, local_idx) in Merkle0..3."""
    all_m = la.build_merkle_list(t, w)
    bounds = la.merkle_chunk_bounds()
    out: dict[bytes, tuple[int, int]] = {}
    for c_idx, (lo, hi) in enumerate(bounds):
        for local_i, (_, key, _, _, _) in enumerate(all_m[lo:hi]):
            out[key] = (c_idx, local_i)
    assert len(out) == 2155
    return out


def gen_merkle_module(pfx: str, ord_name: str, geom_mod: str, d: dict, m_lookup: dict[bytes, tuple[int, int]]) -> str:
    """Emit `TMerkle.lean` or `WMerkle.lean`: `Layers` and `Run.Merge` for all 3 trees (`c1`, `c2`, `v`)."""
    lines: list[str] = [
        f"""import d1replay.{geom_mod}

/-!
# {pfx.upper()} Merkle layers and `Run.Merge` proofs for `c1`, `c2`, and `v`
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
"""
    ]

    tree_meta = [
        ("c1", f"{pfx}Root1", f"(fun k => (Exchange.line ({ord_name} k)).val)", f"(fun k => (openingsAt {pfx}Proof k).1)", "Leaf1", 0),
        ("c2", f"{pfx}Root2", f"(fun k => (Exchange.line ({ord_name} k)).val)", f"(fun k => (openingsAt {pfx}Proof k).2.1)", "Leaf2", 1),
        ("v", f"{pfx}RootV", f"(fun k => ({ord_name} k).1.val)", f"(fun k => (openingsAt {pfx}Proof k).2.2)", "LeafF", 2),
    ]

    for tname, root_name, loc_expr, data_expr, leaf_pfx, t_idx in tree_meta:
        mt = d["merkle_trees"][t_idx]
        layers = mt["layers"]
        locs = mt["locs"]
        leaves_bytes = mt["leaves"]
        # Define per-level layer helper functions (each has <= 42 cases!)
        for lvl in range(21):
            entries = sorted(layers[lvl].items())
            lines.append(f"private def {pfx}Layer_{tname}_{lvl} (i : ℕ) : RO.Digest :=")
            lines.append("  match i with")
            for idx_i, dig_b in entries:
                lines.append(f"  | {idx_i} => {la.dig_lit(dig_b)}")
            lines.append("  | _ => 0")

        lines.append(f"def {pfx}Layers_{tname} : Run.Layers := fun n i =>")
        lines.append("  match n with")
        for lvl in range(21):
            lines.append(f"  | {lvl} => {pfx}Layer_{tname}_{lvl} i")
        lines.append(f"  | 21 => if i = 0 then {root_name} else 0")
        lines.append("  | _ => 0\n")

        # Prove `Run.Merge`
        lines.append(
            f"theorem {pfx}Merge_{tname} :\n"
            f"    Run.Merge tr {loc_expr} {data_expr} {root_name} {pfx}Layers_{tname} where"
        )
        lines.append("  range := by decide")
        # leaves
        lines.append("  leaves := by")
        lines.append("    intro ⟨jv, hjv⟩; interval_cases jv")
        for j in range(21):
            lb = leaves_bytes[j]
            loc_j = locs[j]
            c_idx, local_i = m_lookup[lb]
            loc_at_j = (
                f"(Exchange.line ({ord_name} ⟨{j}, by decide⟩)).val"
                if t_idx < 2
                else f"({ord_name} ⟨{j}, by decide⟩).1.val"
            )
            lines.append(
                f"    · rw [{pfx}OpeningsAt_{j}]; dsimp only\n"
                f"      refine ⟨{pfx}{leaf_pfx}_ok_{j}, ?_⟩\n"
                f"      rw [show {loc_at_j} = {loc_j} by decide]\n"
                f"      exact tr_mem_c{c_idx} ⟨{local_i}, by decide⟩"
            )
        # parents
        lines.append("  parents := by")
        lines.append("    intro n hn i hi; interval_cases n")
        for lvl in range(21):
            plist = sorted(set(loc >> (lvl + 1) for loc in locs))
            plist_str = "[" + ", ".join(str(x) for x in plist) + "]"
            lines.append(
                f"    · have hmem := active_mem_of_list {loc_expr} {lvl + 1} {plist_str} "
                f"(by decide) i hi"
            )
            lines.append("      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem")
            if len(plist) == 1:
                lines.append("      subst hmem")
                pi = plist[0]
                dL = layers[lvl][2 * pi]
                dR = layers[lvl][2 * pi + 1]
                bk = b"\x52\x02" + dL + dR
                c_idx, local_i = m_lookup[bk]
                lines.append(f"      exact tr_mem_c{c_idx} ⟨{local_i}, by decide⟩")
            else:
                pat = " | ".join(["rfl"] * len(plist))
                lines.append(f"      rcases hmem with {pat}")
                for pi in plist:
                    dL = layers[lvl][2 * pi]
                    dR = layers[lvl][2 * pi + 1]
                    bk = b"\x52\x02" + dL + dR
                    c_idx, local_i = m_lookup[bk]
                    lines.append(f"      · exact tr_mem_c{c_idx} ⟨{local_i}, by decide⟩")
        lines.append("  top := rfl\n")

    lines.append(f"#print axioms {pfx}Merge_c1")
    lines.append(f"#print axioms {pfx}Merge_c2")
    lines.append(f"#print axioms {pfx}Merge_v")
    lines.append("end V2Model.D1Replay\n")
    return "\n".join(lines)


def gen_area_module(pfx: str, ord_name: str, merkle_mod: str, d: dict) -> str:
    """Emit `TArea.lean` or `WArea.lean`: `Run.area` for all 3 sibling areas (512-byte blocks) + `Run.Nodes`."""
    x = d["proof_bytes"]
    tree = la.build_blob_tree(x)
    subs = la.get_depth_subtrees(tree, 4)
    skel = la.build_sub_tree_skeleton(subs, pfx)

    lines: list[str] = [
        f"""import d1replay.{merkle_mod}
import d1replay.DecodeCore

/-!
# {pfx.upper()} sibling-area proofs (`Run.area`) and assembled `Run.Nodes`
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
"""
    ]

    tree_meta = [
        ("c1", 32440, 347, f"(fun k => (Exchange.line ({ord_name} k)).val)", 0),
        ("c2", 43544, 347, f"(fun k => (Exchange.line ({ord_name} k)).val)", 1),
        ("v", 54648, 307, f"(fun k => ({ord_name} k).1.val)", 2),
    ]

    for tname, start, cap, loc_expr, t_idx in tree_meta:
        mt = d["merkle_trees"][t_idx]
        locs = mt["locs"]
        sibs = mt["siblings"]
        n_sib = len(sibs)
        pad_slots = cap - n_sib
        assert pad_slots >= 0
        # Build flat list of `cap` 32-byte blocks (n_sib siblings + pad_slots zeros)
        slot_bytes: list[bytes] = list(sibs) + [bytes(32)] * pad_slots
        assert b"".join(slot_bytes) == x[start : start + 32 * cap]

        # 1) Prove `sort_need_eq` for levels 0..20
        level_needs: list[list[int]] = []
        for lvl in range(21):
            active = sorted(set(loc >> lvl for loc in locs))
            active_set = set(active)
            need = sorted(set((i ^ 1) for i in active) - active_set)
            level_needs.append(need)
            need_str = "[" + ", ".join(str(v) for v in need) + "]"
            lines.append(
                f"private theorem {pfx}Need_{tname}_{lvl} :\n"
                f"    (((Run.active {loc_expr} {lvl}).image Run.sibling) \\ Run.active {loc_expr} {lvl}).sort (· ≤ ·) = {need_str} :=\n"
                f"  sort_need_eq {loc_expr} {lvl} {need_str} (by decide) (by decide) (by decide)"
            )

        # 2) Group `cap` 32-byte slots into 16-slot (512-byte) blocks
        # Each block proves `slice proof (start + 512*b) blen = <right-nested 32-byte packed chunks>`
        block_size_slots = 16
        n_blocks = (cap + block_size_slots - 1) // block_size_slots
        block_defs: list[tuple[int, int, int, list[bytes]]] = []  # (b_idx, off, blen, slots_list)
        for b in range(n_blocks):
            s_lo = b * block_size_slots
            s_hi = min(cap, (b + 1) * block_size_slots)
            bslots = slot_bytes[s_lo:s_hi]
            boff = start + 32 * s_lo
            blen = 32 * len(bslots)
            block_defs.append((b, boff, blen, bslots))
            _, _, src_bs, sp = la.build_fast_slice(skel, boff, blen)
            rhs_expr = la.packed_cat_expr(bslots)
            lines.append(
                f"private theorem {pfx}AreaBlk_{tname}_{b} :\n"
                f"    slice {pfx}Proof {boff} {blen} = {rhs_expr} := by\n"
                f"  rw [{pfx}Proof_eq]; refine ({sp}).trans ?_\n"
                f"  {la.emit_rechunk(src_bs, bslots)}"
            )

        # 3) Prove `Run.siblings ... = <grouped 512-byte blocks>`?
        # Even simpler: `Run.siblings u layers ++ List.replicate (32*pad_slots) 0` = right-nested concat of all `cap` 32-byte packed chunks!
        # Wait: gluing `n_blocks` (<= 22) blocks of `slice_add` gives `slice x start (32*cap) = blk_0 ++ (blk_1 ++ ...)`!
        # Let's define `used_expr` as the flat list of `n_sib` 32-byte packed chunks, and group the `n_sib` + `pad_slots`
        # into the EXACT SAME `n_blocks` blocks by `List.append_assoc`!
        # Wait: `List.append_assoc` on 347 items takes ~0.5s; even better, define each block as `def {pfx}Blk_{tname}_{b} : Bytes := ...`
        # and prove `hUsed : Run.siblings ... ++ List.replicate ... 0 = Blk_0 ++ (Blk_1 ++ ...)` using `List.flatMap` on the 21 levels!
        lines.append(
            f"private theorem {pfx}Sibs_{tname} :\n"
            f"    Run.siblings {loc_expr} {pfx}Layers_{tname} = {la.packed_cat_expr(sibs)} := by\n"
            f"  unfold Run.siblings\n"
            f"  rw [show List.range 21 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] by decide]\n"
            f"  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,\n"
            + "    "
            + ", ".join(f"{pfx}Need_{tname}_{lvl}" for lvl in range(21))
            + ",\n    octets_eq_packed, List.append_assoc]\n  rfl"
        )

        # Prove `Run.area`
        pad_bytes = 32 * pad_slots
        lines.append(
            f"theorem {pfx}Area_{tname} :\n"
            f"    Run.area {pfx}Proof {start} {cap} (Run.siblings {loc_expr} {pfx}Layers_{tname}) := by\n"
            f"  rw [{pfx}Sibs_{tname}]\n"
            f"  have hlen : ({la.packed_cat_expr(sibs)}).length = {32 * n_sib} := by\n"
            f"    simp only [List.length_append, D1Inst.T.Sized.size]\n"
            f"  refine ⟨by rw [hlen]; decide, ?_⟩\n"
            f"  rw [hlen, show 32 * {cap} - {32 * n_sib} = {pad_bytes} by decide]"
        )
        # Convert `List.replicate pad_bytes 0` into `pad_slots` copies of `(packed 32 0).data`
        if pad_slots == 0:
            lines.append("  simp only [List.replicate_zero, List.append_nil]")
        elif pad_slots == 1:
            lines.append("  rw [← packed_replicate_zero 32]")
        else:
            lines.append(
                f"  have hpad : List.replicate {pad_bytes} 0 = {la.packed_cat_expr([bytes(32)] * pad_slots)} := by\n"
                + "    "
                + "; ".join(
                    f"rw [show {32 * (pad_slots - k)} = 32 + {32 * (pad_slots - k - 1)} by decide, replicate_add, ← packed_replicate_zero 32]"
                    for k in range(pad_slots - 1)
                )
            )
            lines.append("  rw [hpad]")
        # Now split `slice proof start (32*cap)` into `n_blocks` blocks via `slice_add`
        lines.append(f"  rw [show 32 * {cap} = {32 * cap} by decide]")
        cur_rem = 32 * cap
        cur_off = start
        for b, boff, blen, _ in block_defs[:-1]:
            nxt_rem = cur_rem - blen
            lines.append(
                f"  rw [show {cur_rem} = {blen} + {nxt_rem} by decide, slice_add {pfx}Proof {cur_off} {blen} {nxt_rem}, "
                f"show {cur_off} + {blen} = {cur_off + blen} by decide, {pfx}AreaBlk_{tname}_{b}]"
            )
            cur_rem = nxt_rem
            cur_off += blen
        last_b = block_defs[-1][0]
        lines.append(f"  rw [{pfx}AreaBlk_{tname}_{last_b}]")
        lines.append("  try simp only [List.append_assoc]\n")

    # Assemble `Run.Nodes` via `nodes_of_ord`
    lines.append(
        f"""theorem {pfx}Nodes :
    ∃ perm c₁ c₂ v, Run.Nodes v2Geometry tr {pfx}Attempt {pfx}Proof perm c₁ c₂ v := by
  refine nodes_of_ord {pfx}W_queries_set (by decide) (by decide) rfl
    (by rw [{pfx}Attempt, Online.attempt]; dsimp only; rw [{pfx}Script_copy_0]; exact {pfx}Merge_c1)
    (by rw [{pfx}Attempt, Online.attempt]; dsimp only; rw [{pfx}Script_theta_0]; exact {pfx}Merge_c2)
    (by rw [{pfx}Attempt, Online.attempt]; dsimp only; rw [{pfx}Script_fold₁_0]; exact {pfx}Merge_v)
    ⟨by rw [{pfx}Attempt, Online.attempt]; dsimp only; rw [{pfx}Script_copy_0]; exact {pfx}Root1_slice.symm,
     by rw [{pfx}Attempt, Online.attempt]; dsimp only; rw [{pfx}Script_theta_0]; exact {pfx}Root2_slice.symm,
     by rw [{pfx}Attempt, Online.attempt]; dsimp only; rw [{pfx}Script_fold₁_0]; exact {pfx}RootV_slice.symm⟩
    ⟨{pfx}Area_c1, {pfx}Area_c2, {pfx}Area_v⟩
    {pfx}Hints

#print axioms {pfx}Nodes
end V2Model.D1Replay
"""
    )
    return "\n".join(lines)


def gen_open_chunk(pfx: str, ord_name: str, geom_mod: str, q_range: list[int], d: dict) -> str:
    """Emit `{P}Open0/1/2.lean`: 7 queries per file using `opening_of_chunks`."""
    x = d["proof_bytes"]
    lines: list[str] = [
        f"""import d1replay.{geom_mod}
import d1replay.DecodeCore

/-!
# {pfx.upper()} per-query opening proofs `left = 0` and `rightValue = rv` (queries {q_range[0]}..{q_range[-1]})
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Sound.Concrete V2.Cost V2.Cost2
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
        oF = x[o + 736 : o + 896]
        cA = [oA[k : k + 128] for k in range(0, 512, 128)]
        cB = [oB[:128], oB[128:160]]
        cF = [oF[:128], oF[128:160]]
        gd = d["geom_data"][j]
        rv = d["right_vals"][j]
        hints = gd["hints"]

        lines.append(f"def {pfx}RV_{j} : G10 := {lb1.g10_lit(rv)}")
        lines.append(f"private def {pfx}CsA_{j} : List (ℕ × ℕ) := {chunks_list_lit(cA)}")
        lines.append(f"private def {pfx}CsB_{j} : List (ℕ × ℕ) := {chunks_list_lit(cB)}")
        lines.append(f"private def {pfx}CsF_{j} : List (ℕ × ℕ) := {chunks_list_lit(cF)}")
        lines.append(
            f"""theorem {pfx}Open_{j} (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T {pfx}Leaves) {pfx}Attempt.w ({ord_name} ⟨{j}, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T {pfx}Leaves) {pfx}Attempt.w ({ord_name} ⟨{j}, by decide⟩) = ({pfx}RV_{j}).toG := by
  have hlv := leavesOfOrd_at {pfx}Proof {ord_name} (by decide) (by decide) ⟨{j}, by decide⟩
  rw [{pfx}OpeningsAt_{j}] at hlv
  refine opening_of_chunks T {pfx}Leaves {pfx}Attempt.w ({ord_name} ⟨{j}, by decide⟩)
    {pfx}Affine {pfx}Fold0 {pfx}Fold1
    ({gd['xu']} : M) ({gd['yu']} : M) ({hints[0]} : M) ({hints[1]} : M)
    ({gd['lx']} : M) ({gd['ly']} : M) ({gd['lz']} : M) ({hints[2]} : M) ({hints[3]} : M) ({hints[4]} : M)
    {pfx}CsA_{j} {pfx}CsB_{j} {pfx}CsF_{j} {pfx}OpenS1_{j} {pfx}OpenS2_{j} {pfx}OpenSF_{j} {pfx}RV_{j}
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [{pfx}CsA_{j}, chunksBytes, D1Inst.T.Sized.size])
    (by simp [{pfx}CsB_{j}, chunksBytes, D1Inst.T.Sized.size])
    (by simp [{pfx}CsF_{j}, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun {pfx}W_affineBatch k) {pfx}W_fold0 {pfx}W_fold1
    {pfx}Geom_{j}.1 (by decide) (by decide)
    {pfx}Geom_{j}.2.1 {pfx}Geom_{j}.2.2.1 {pfx}Geom_{j}.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
"""
        )

    lines.append(f"#print axioms {pfx}Open_{q_range[0]}")
    lines.append(f"#print axioms {pfx}Open_{q_range[-1]}")
    lines.append("end V2Model.D1Replay\n")
    return "\n".join(lines)


def gen_semantic_module(pfx: str, base: int, pay_name: str, coins_mod: str, d: dict) -> str:
    """Emit `TSemantic.lean` or `WSemantic.lean`: 10-round semantic sumcheck + witnessed terminal evaluation."""
    wit = tw.compute_terminal_witness(d)
    lines: list[str] = [
        f"""import d1replay.{coins_mod}
import d1replay.DecodeCore
import d1replay.TerminalEval

/-!
# {pfx.upper()} 10-round semantic sumcheck (`OrderedAccept.semantic`) and OOD answer decoding
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
"""
    ]

    # Body equalities for eta (16), masked 0..9 (17..26), ood (27), affineBatch (30)
    body_specs = [
        ("eta", 0, 16),
        *[(f"masked", k, 17 + k) for k in range(10)],
        ("ood", 0, 27),
        ("affineBatch", 0, 30),
    ]
    for st, k, r in body_specs:
        abs_gi = base + d["row_abs_idx"][r]
        tag, n = rd.row_shape(r)
        tag_lean = "[" + ", ".join(str(b) for b in tag) + "]"
        prev_gi = next(
            base + q["idx"] for q in d["trans_qs"] if q["digest"] == d["trans_qs"][d["row_abs_idx"][r]]["key"][:32]
        )
        lines.append(
            f"theorem {pfx}BodyEq_{st}_{k} :\n"
            f"    Sequential.bodies tr (Run.script {pfx}Recorded) .{st} {k} = {pfx}Body_{r} :=\n"
            f"  body_of_script_framed tr (Run.script {pfx}Recorded) .{st} {k} (by decide)\n"
            f"    ⟨{abs_gi}, by decide⟩ (transDig ⟨{prev_gi}, by decide⟩) {r} {n} {tag_lean} {pfx}Body_{r}\n"
            f"    (by rw [{pfx}Script_{st}_{k}]) (tr_input_trans ⟨{abs_gi}, by decide⟩) (by decide)"
        )

    # Chunk lists matching Body_16, Body_17..26, Body_27, Body_30 definitionally (`rfl`)
    for r in [16, *range(17, 27), 27, 30]:
        body = d["frames"][r][2 + len(rd.row_shape(r)[0]) + 4 :]
        cs = la.canon_body_chunks(r, body)
        lines.append(f"private def {pfx}Cs_{r} : List (ℕ × ℕ) := {chunks_list_lit(cs)}")

    # Semantic step checkpoints sStep_0..10
    for i, st_val in enumerate(d["sem_steps"]):
        lines.append(f"def {pfx}SemStep_{i} : F5 := {lb1.f5_lit(st_val)}")

    # Precomputed literal answers array (7 × 30 F5) + chunk equivalence proofs
    answers = d["answers"]
    assert len(answers) == 7 and all(len(row) == 30 for row in answers)
    for r_idx in range(7):
        row_items = [lb1.f5_lit(answers[r_idx][col]) for col in range(30)]
        lines.append(f"private def {pfx}AnsRow_{r_idx} (j : Col) : F5 :=")
        lines.append(la.emit_btree("j.val", row_items, 0, "  "))
        cs_r = 27 if r_idx < 4 else 30
        rel_r = r_idx if r_idx < 4 else r_idx - 4
        lines.append(
            f"private theorem {pfx}AnsRow_eq_{r_idx} (j : Col) :\n"
            f"    chunksF5 {pfx}Cs_{cs_r} (20 * (30 * {rel_r} + j.val)) = {pfx}AnsRow_{r_idx} j := by\n"
            f"  have h : ∀ k : Col, chunksF5 {pfx}Cs_{cs_r} (20 * (30 * {rel_r} + k.val)) = {pfx}AnsRow_{r_idx} k := by decide\n"
            f"  exact h j"
        )

    lines.append(
        f"""
def {pfx}AnsF5 (i : Fin 7) (j : Col) : F5 :=
  match i.val with
  | 0 => {pfx}AnsRow_0 j
  | 1 => {pfx}AnsRow_1 j
  | 2 => {pfx}AnsRow_2 j
  | 3 => {pfx}AnsRow_3 j
  | 4 => {pfx}AnsRow_4 j
  | 5 => {pfx}AnsRow_5 j
  | _ => {pfx}AnsRow_6 j

theorem {pfx}Answers_eq (i : Fin 7) (j : Col) :
    (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages.answers i j = ({pfx}AnsF5 i j).toF := by
  change Sequential.readAnswers (Sequential.bodies tr (Run.script {pfx}Recorded) .ood 0)
    (Sequential.bodies tr (Run.script {pfx}Recorded) .affineBatch 0) i j = ({pfx}AnsF5 i j).toF
  rw [{pfx}BodyEq_ood_0, {pfx}BodyEq_affineBatch_0]
  unfold Sequential.readAnswers {pfx}AnsF5
  fin_cases i
  · rw [ite_eq_left (by decide)]; exact (readF_chunksBytes {pfx}Cs_27 (30 * 0 + j.val)).trans (congrArg F5.toF ({pfx}AnsRow_eq_0 j))
  · rw [ite_eq_left (by decide)]; exact (readF_chunksBytes {pfx}Cs_27 (30 * 1 + j.val)).trans (congrArg F5.toF ({pfx}AnsRow_eq_1 j))
  · rw [ite_eq_left (by decide)]; exact (readF_chunksBytes {pfx}Cs_27 (30 * 2 + j.val)).trans (congrArg F5.toF ({pfx}AnsRow_eq_2 j))
  · rw [ite_eq_left (by decide)]; exact (readF_chunksBytes {pfx}Cs_27 (30 * 3 + j.val)).trans (congrArg F5.toF ({pfx}AnsRow_eq_3 j))
  · rw [ite_eq_right (by decide)]; exact (readF_chunksBytes {pfx}Cs_30 (30 * 0 + j.val)).trans (congrArg F5.toF ({pfx}AnsRow_eq_4 j))
  · rw [ite_eq_right (by decide)]; exact (readF_chunksBytes {pfx}Cs_30 (30 * 1 + j.val)).trans (congrArg F5.toF ({pfx}AnsRow_eq_5 j))
  · rw [ite_eq_right (by decide)]; exact (readF_chunksBytes {pfx}Cs_30 (30 * 2 + j.val)).trans (congrArg F5.toF ({pfx}AnsRow_eq_6 j))
"""
    )

    # Chain 10 steps of `IOP.Sequential.running`
    lines.append(
        f"""theorem {pfx}Total_eq :
    (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages.total = {pfx}SemStep_0.toF := by
  change Sequential.readF (Sequential.bodies tr (Run.script {pfx}Recorded) .eta 0) 0 = {pfx}SemStep_0.toF
  rw [{pfx}BodyEq_eta_0]
  exact (readF_chunksBytes {pfx}Cs_16 0).trans (congrArg F5.toF (by decide))

private theorem {pfx}SemRun :
    let raw := fun j : Fin 10 => Sequential.sem (Sequential.bodies tr (Run.script {pfx}Recorded) .masked j.val)
    IOP.Sequential.running raw ({pfx}Attempt.w .masked)
      (Sequential.readF (Sequential.bodies tr (Run.script {pfx}Recorded) .eta 0) 0) 10 =
      {pfx}SemStep_10.toF := by
  intro raw
  rw [{pfx}W_masked]
  have h0 : IOP.Sequential.running raw (fun k => ({pfx}Masked k).toF)
      (Sequential.readF (Sequential.bodies tr (Run.script {pfx}Recorded) .eta 0) 0) 0 = {pfx}SemStep_0.toF :=
    {pfx}Total_eq"""
    )
    for k in range(10):
        r = 17 + k
        lines.append(
            f"  have h{k + 1} : IOP.Sequential.running raw (fun k => ({pfx}Masked k).toF)\n"
            f"      (Sequential.readF (Sequential.bodies tr (Run.script {pfx}Recorded) .eta 0) 0) {k + 1} = {pfx}SemStep_{k + 1}.toF := by\n"
            f"    rw [IOP.Sequential.running.eq_def]; dsimp only; rw [dite_eq_left (by decide : {k} < 10), h{k}]\n"
            f"    dsimp only [raw]; rw [{pfx}BodyEq_masked_{k}]\n"
            f"    exact (eval_restore_sem {pfx}Body_{r} (fun j : Fin 27 => chunksF5 {pfx}Cs_{r} (20 * j.val))\n"
            f"      {pfx}SemStep_{k} ({pfx}Masked ⟨{k}, by decide⟩)\n"
            f"      (fun j => readF_chunksBytes {pfx}Cs_{r} j.val)).trans (congrArg F5.toF (by decide))"
        )
    lines.append("  exact h10\n")

    # Emit concrete witnesses for `terminalAt_of_witness`
    def emit_nat_fn(name: str, vals: list[tuple[int, ...]]) -> None:
        lines.append(f"private def {name} (k : ℕ) : F5 := match k with")
        for idx, v in enumerate(vals):
            lines.append(f"  | {idx} => {lb1.f5_lit(v)}")
        lines.append("  | _ => F5.zero")

    lines.append(
        f"private def {pfx}BS : Array F5 := #[\n  "
        + ",\n  ".join(lb1.f5_lit(v) for v in wit["bs"])
        + "\n]"
    )
    lines.append(
        f"private def {pfx}LS : Array F5 := #[\n  "
        + ",\n  ".join(lb1.f5_lit(v) for v in wit["ls"])
        + "\n]"
    )
    emit_nat_fn(f"{pfx}LFn", wit["l_fn"])
    for nm, key in [
        ("S0Init", "s0_init"), ("S0V0", "s0_v0"), ("S0R0", "s0_r0"),
        ("S0V1", "s0_v1"), ("S0R1", "s0_r1"),
        ("RcExt0", "rc_ext0"), ("RcExt1", "rc_ext1"),
        ("ExtV0", "ext_v0"), ("ExtR0", "ext_r0"), ("ExtV1", "ext_v1"), ("ExtR1", "ext_r1"),
        ("QU", "q_u"), ("QV", "q_v"), ("QW", "q_w"), ("QOut", "q_out"),
        ("TwoU", "two_u"), ("TwoOut", "two_out"),
    ]:
        emit_nat_fn(f"{pfx}{nm}", wit[key])

    lines.append(
        f"private def {pfx}RcQuad (d : Fin 4) : F5 := match d.val with\n"
        + "\n".join(f"  | {i} => {lb1.f5_lit(wit['rc_quad'][i])}" for i in range(3))
        + f"\n  | _ => {lb1.f5_lit(wit['rc_quad'][3])}"
    )
    lines.append(
        f"private def {pfx}RcDbl (d : Fin 2) : F5 := match d.val with\n"
        f"  | 0 => {lb1.f5_lit(wit['rc_dbl'][0])}\n"
        f"  | _ => {lb1.f5_lit(wit['rc_dbl'][1])}"
    )
    lines.append(
        f"private def {pfx}PayVals (j : Fin 24) : F5 := match j.val with\n"
        + "\n".join(f"  | {i} => {lb1.f5_lit(wit['pay_vals'][i])}" for i in range(23))
        + f"\n  | _ => {lb1.f5_lit(wit['pay_vals'][23])}"
    )
    lines.append(f"private def {pfx}Ans4 (b : Fin 4) (c : Col) : F5 := {pfx}AnsF5 ⟨b.val, by omega⟩ c")

    # Separate per-lane payment proofs + helper proofs (each small and fast)
    for g in range(24):
        lines.append(
            f"private theorem {pfx}PayVal_{g} :\n"
            f"    paymentSumF5 {pay_name}.toStatement {pfx}BS {pfx}LS\n"
            f"      (fun k => {pfx}Ans4 0 (baseCol ⟨k % 27, by omega⟩))\n"
            f"      (fun k => {pfx}Ans4 1 (baseCol ⟨k % 27, by omega⟩))\n"
            f"      (fun k => {pfx}Ans4 2 (baseCol ⟨k % 27, by omega⟩)) {g} = {pfx}PayVals ⟨{g}, by decide⟩ := by decide"
        )
    for h_tag, z_a, z_b, col_idx, h_val, slots in [
        ("H31", f"{pfx}Copy_0", f"{pfx}Copy_1", 27, wit["h31"], wit["h31_slots"]),
        ("H32", f"{pfx}Copy_2", f"{pfx}Copy_3", 28, wit["h32"], wit["h32_slots"]),
    ]:
        su, sv, sw, sy = slots
        for s_nm, edge_side, slot_idx, s_val in [
            ("u", "src", 0, su),
            ("v", "src", 1, sv),
            ("w", "dst", 0, sw),
            ("y", "dst", 1, sy),
        ]:
            lines.append(
                f"private theorem {pfx}{h_tag}_{s_nm} :\n"
                f"    atSlotF5 {pay_name}.toStatement {pfx}BS {pfx}LS ({pfx}Ans4 0) Payment.Edge.{edge_side} {slot_idx} {z_a} {z_b} =\n"
                f"      ({lb1.f5_lit(s_val[0])}, {lb1.f5_lit(s_val[1])}) := by decide"
            )
        lines.append(
            f"private theorem {pfx}{h_tag}_eq :\n"
            f"    helperAtF5 {pay_name}.toStatement {pfx}BS {pfx}LS {lb1.f5_lit(wit['act'])} ({pfx}Ans4 0)\n"
            f"      {z_a} {z_b} ({pfx}Ans4 0 {col_idx}) = {lb1.f5_lit(h_val)} := by\n"
            f"  unfold helperAtF5; dsimp only\n"
            f"  rw [{pfx}{h_tag}_u, {pfx}{h_tag}_v, {pfx}{h_tag}_w, {pfx}{h_tag}_y]; decide"
        )

    # Terminal evaluation via `terminalAt_of_witness`
    lines.append(
        f"""
theorem {pfx}Semantic :
    let c := scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt
    let T := scaledFill v2ScaledLayout c.messages {pfx}Leaves
    IOP.Chain (fun i => (T.semantic i).val) ({pfx}Attempt.w .masked) T.total
      (IOP.terminal v2Geometry (Payment.Pin3.completeAir {pay_name}.toStatement v2Geometry)
        Record.excluded {pfx}Attempt.w T.answers) := by
  intro c T
  have hbound := IOP.Sequential.boundaries
    (fun j : Fin 10 => Sequential.sem (Sequential.bodies tr (Run.script {pfx}Recorded) .masked j.val))
    ({pfx}Attempt.w .masked)
    (Sequential.readF (Sequential.bodies tr (Run.script {pfx}Recorded) .eta 0) 0)
  have hterm : IOP.terminal v2Geometry (Payment.Pin3.completeAir {pay_name}.toStatement v2Geometry)
      Record.excluded {pfx}Attempt.w T.answers = {pfx}SemStep_10.toF := by
    change Payment.Pin3.terminalAt {pay_name}.toStatement ({pfx}Attempt.w .copy) ({pfx}Attempt.w .theta)
      ({pfx}Attempt.w .equality) ({pfx}Attempt.w .mu) ({pfx}Attempt.w .eta) ({pfx}Attempt.w .masked)
      (fun b col => c.messages.answers ⟨b.val, by omega⟩ col) = {pfx}SemStep_10.toF
    rw [{pfx}W_copy, {pfx}W_theta, {pfx}W_equality, {pfx}W_mu, {pfx}W_eta, {pfx}W_masked]
    have hans : (fun (b : Fin 4) (col : Col) => c.messages.answers ⟨b.val, by omega⟩ col) =
        fun (b : Fin 4) (col : Col) => ({pfx}Ans4 b col).toF := by
      funext b col; exact {pfx}Answers_eq ⟨b.val, by omega⟩ col
    rw [hans]
    refine terminalAt_of_witness {pay_name}.toStatement {pfx}Copy_0 {pfx}Copy_1 {pfx}Copy_2 {pfx}Copy_3 {pfx}Theta
      {pfx}Eq {pfx}Mu {pfx}Eta {pfx}Masked {pfx}Ans4
      {pfx}BS {pfx}LS {lb1.f5_lit(wit['act'])} {lb1.f5_lit(wit['b_sum'])} {pfx}LFn
      {pfx}S0Init {pfx}S0V0 {pfx}S0R0 {pfx}S0V1 {pfx}S0R1
      {pfx}RcExt0 {pfx}RcExt1 {pfx}ExtV0 {pfx}ExtR0 {pfx}ExtV1 {pfx}ExtR1
      {pfx}RcQuad
      {lb1.f5_lit(wit['qu_y0'])} {lb1.f5_lit(wit['qu_s'])}
      {lb1.f5_lit(wit['qv_y0'])} {lb1.f5_lit(wit['qv_s'])}
      {lb1.f5_lit(wit['qw_y0'])} {lb1.f5_lit(wit['qw_s'])}
      {lb1.f5_lit(wit['qo_y0'])} {lb1.f5_lit(wit['qo_s'])}
      {pfx}QU {pfx}QV {pfx}QW {pfx}QOut
      {pfx}RcDbl
      {lb1.f5_lit(wit['tu_y0'])} {lb1.f5_lit(wit['tu_s'])}
      {lb1.f5_lit(wit['to_y0'])} {lb1.f5_lit(wit['to_s'])}
      {pfx}TwoU {pfx}TwoOut
      {pfx}PayVals {lb1.f5_lit(wit['h31'])} {lb1.f5_lit(wit['h32'])} {pfx}SemStep_10
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun ⟨jv, hjv⟩ => match jv, hjv with\n"""
        + "\n".join(f"        | {g}, _ => {pfx}PayVal_{g}" for g in range(24))
        + f"""\n        | _ + 24, hj => absurd hj (by omega))
      {pfx}H31_eq {pfx}H32_eq (by decide)
  rw [hterm, ← {pfx}SemRun]
  exact hbound

#print axioms {pfx}Answers_eq
#print axioms {pfx}Semantic
end V2Model.D1Replay
"""
    )
    return "\n".join(lines)


def gen_final_module(
    pfx: str, base: int, pay_name: str, claims_name: str, ord_name: str,
    sem_mod: str, open_mods: list[str], d: dict,
) -> str:
    """Emit `TFinal.lean` or `WFinal.lean`: claim equalities, `first`, `second`, `check`, and 6-round `final`."""
    lines: list[str] = [
        f"""import d1replay.{sem_mod}
import d1replay.{open_mods[0]}
import d1replay.{open_mods[1]}
import d1replay.{open_mods[2]}

/-!
# {pfx.upper()} claim equalities, fold rounds, residual check, and 6-round final sumcheck
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Sound.Concrete V2.Cost V2.Cost2 V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
"""
    ]

    # Body equalities for kappa (31), fold0 (32), fold1 (33), queries (34), finalBatch (49), finalRounds 0..5 (50..55)
    body_specs = [
        ("kappa", 0, 31),
        ("fold₀", 0, 32),
        ("fold₁", 0, 33),
        ("queries", 0, 34),
        ("finalBatch", 0, 49),
        *[(f"finalRounds", k, 50 + k) for k in range(6)],
    ]
    for st, k, r in body_specs:
        abs_gi = base + d["row_abs_idx"][r]
        tag, n = rd.row_shape(r)
        tag_lean = "[" + ", ".join(str(b) for b in tag) + "]"
        prev_gi = next(
            base + q["idx"] for q in d["trans_qs"] if q["digest"] == d["trans_qs"][d["row_abs_idx"][r]]["key"][:32]
        )
        lines.append(
            f"theorem {pfx}BodyEq_{st}_{k} :\n"
            f"    Sequential.bodies tr (Run.script {pfx}Recorded) .{st} {k} = {pfx}Body_{r} :=\n"
            f"  body_of_script_framed tr (Run.script {pfx}Recorded) .{st} {k} (by decide)\n"
            f"    ⟨{abs_gi}, by decide⟩ (transDig ⟨{prev_gi}, by decide⟩) {r} {n} {tag_lean} {pfx}Body_{r}\n"
            f"    (by rw [{pfx}Script_{st}_{k}]) (tr_input_trans ⟨{abs_gi}, by decide⟩) (by decide)"
        )

    # Chunk lists matching Body_31, Body_32, Body_33.drop 32, Body_34, Claims (49), Body_50..55
    for r in [31, 32, 34, 49, *range(50, 56)]:
        body = d["frames"][r][6:]
        cs = [body] if r == 49 else la.canon_body_chunks(r, body)
        lines.append(f"private def {pfx}Cs_{r} : List (ℕ × ℕ) := {chunks_list_lit(cs)}")
    c33_tail = la.canon_body_chunks(33, d["frames"][33][6:])[1:]
    lines.append(f"private def {pfx}Cs_33tail : List (ℕ × ℕ) := {chunks_list_lit(c33_tail)}")

    # Concrete checkpoints
    lines.append(f"def {pfx}FirstOut : G10 := {lb1.g10_lit(d['first_out'])}")
    lines.append(f"def {pfx}SecondOut : G10 := {lb1.g10_lit(d['second_out'])}")
    lines.append(f"def {pfx}QueryClaim : G10 := {lb1.g10_lit(d['ordered_query_claim'])}")
    for i, fv in enumerate(d["final_steps"]):
        lines.append(f"def {pfx}FinStep_{i} : G10 := {lb1.g10_lit(fv)}")

    # Inverses of 1 + t_k^2 for OOD points 0, 1, 2
    ood_invs = []
    for k in range(3):
        tk = d["coins"]["ood"][k]
        den = rd.f_add(rd.F1, rd.f_mul(tk, tk))
        ood_invs.append(rd.f_inv(den))
        lines.append(f"private def {pfx}OodInv_{k} : F5 := {lb1.f5_lit(ood_invs[k])}")

    # `zNode` table
    z_vals = [gd["znode"] for gd in d["geom_data"]]
    lines.append(
        f"private def {pfx}ZNodes (j : Fin 21) : M := match j.val with\n"
        + "\n".join(f"  | {j} => ({z_vals[j]} : M)" for j in range(20))
        + f"\n  | _ => ({z_vals[20]} : M)"
    )

    # `rightValue` array
    lines.append(
        f"private def {pfx}RVArr (j : Fin 21) : G10 := match j.val with\n"
        + "\n".join(f"  | {j} => {pfx}RV_{j}" for j in range(20))
        + f"\n  | _ => {pfx}RV_20"
    )

    # Precomputed 64-entry `final` vector in G10 (removes `chunksG10` from `cubeEvalG10`)
    fvec = d["final_vec"]
    assert len(fvec) == 64
    lines.append(f"private def {pfx}FinTbl (i : Fin 64) : G10 :=")
    lines.append(la.emit_btree("i.val", [lb1.g10_lit(v) for v in fvec], 0, "  "))
    lines.append(
        f"private theorem {pfx}FinTbl_eq (i : Fin 64) : chunksG10 {pfx}Cs_34 (40 * i.val) = {pfx}FinTbl i := by\n"
        f"  have h : ∀ k : Fin 64, chunksG10 {pfx}Cs_34 (40 * k.val) = {pfx}FinTbl k := by decide\n"
        f"  exact h i"
    )

    # Precompute final evaluation and lastWeight component witnesses in G10
    def _g_of_f(a: tuple[int, ...]):
        return (a, rd.F0)

    def _g_of_bool(b: bool):
        return rd.G1 if b else rd.G0

    def _g_mul_m(c: int, g):
        return (tw.f_mul_m(c, g[0]), tw.f_mul_m(c, g[1]))

    def _g_sq(g):
        return rd.g_mul(g, g)

    _inv4 = pow(4, -1, rd.P)

    def _dual4(a, c0, c1, c2, c3):
        a2 = _g_sq(a)
        a3 = rd.g_mul(a2, a)
        return _g_mul_m(
            _inv4,
            rd.g_add(rd.g_add(c0, rd.g_mul(c1, a3)), rd.g_add(rd.g_mul(c2, a2), rd.g_mul(c3, a))),
        )

    def _cube_eval(v, r):
        cur = list(v)
        for rk in r:
            cur = [
                rd.g_add(cur[2 * j], rd.g_mul(rd.g_sub(cur[2 * j + 1], cur[2 * j]), rk))
                for j in range(len(cur) // 2)
            ]
        return cur[0]

    def _d_iter_g(k: int, x):
        y = x
        for _ in range(k):
            y2 = _g_sq(y)
            y = rd.g_sub(rd.g_add(y2, y2), rd.G1)
        return y

    def _d_iter_m(k: int, z: int) -> int:
        y = z % rd.P
        for _ in range(k):
            y = (2 * y * y - 1) % rd.P
        return y

    def _shifted_f5(x, r_idx: int, i: int):
        xi = x[i]
        carry = rd.F1
        for j in range(i + 1, 10):
            carry = rd.f_mul(carry, x[j])
        if r_idx == 0:
            return xi
        if r_idx == 1:
            return rd.f_sub(rd.f_add(xi, carry), rd.f_mul(rd.f_add(xi, xi), carry))
        if i in (6, 7):
            return rd.f_sub(rd.F1, xi)
        return xi

    def _sem_w(x, r_idx: int, a0, a1, r):
        u = [_g_of_f(_shifted_f5(x, r_idx, k)) for k in range(10)]
        os_ = [rd.g_sub(rd.G1, uk) for uk in u]
        h = (rd.g_mul(os_[3], os_[2]), rd.g_mul(u[3], os_[2]), rd.g_mul(os_[3], u[2]), rd.g_mul(u[3], u[2]))
        g = (rd.g_mul(os_[1], os_[0]), rd.g_mul(u[1], os_[0]), rd.g_mul(os_[1], u[0]), rd.g_mul(u[1], u[0]))
        prod6 = rd.G1
        for k, ui in [(0, 5), (1, 4), (2, 9), (3, 8), (4, 7), (5, 6)]:
            fac = rd.g_add(rd.g_mul(rd.g_sub(rd.G1, r[k]), os_[ui]), rd.g_mul(r[k], u[ui]))
            prod6 = rd.g_mul(prod6, fac)
        return rd.g_mul(rd.g_mul(_dual4(a0, *h), _dual4(a1, *g)), prod6)

    def _lane_dual(a, l: int):
        a2 = _g_sq(a)
        a3 = rd.g_mul(a2, a)
        return _g_mul_m(_inv4, rd.G1 if l == 0 else (a3 if l == 1 else (a2 if l == 2 else a)))

    def _cube_basis(r, t: int):
        res = rd.G1
        for b in range(6):
            res = rd.g_mul(res, r[b] if ((t >> b) & 1) else rd.g_sub(rd.G1, r[b]))
        return res

    def _mask_w(x, a0, a1, r):
        acc = rd.G0
        for i in range(10):
            pw = rd.F1
            for h in range(28):
                k = (64 if i < 8 else 704) + 32 * i + h + 2 * (h // 14)
                acc = rd.g_add(
                    acc,
                    rd.g_mul(
                        rd.g_mul(
                            rd.g_mul(_g_of_f(pw), _lane_dual(a0, k % 4)),
                            _lane_dual(a1, (k // 4) % 4),
                        ),
                        _cube_basis(r, k // 16),
                    ),
                )
                pw = rd.f_mul(pw, x[i])
        return acc

    def _ood_w(tk, inv_d, a0, a1, r):
        t2 = rd.f_mul(tk, tk)
        x = _g_of_f(rd.f_mul(rd.f_sub(rd.F1, t2), inv_d))
        y = _g_of_f(rd.f_mul(rd.f_add(tk, tk), inv_d))
        ds = [_d_iter_g(i, x) for i in range(9)]
        p0 = _dual4(a0, rd.G1, y, x, rd.g_mul(x, y))
        p1 = _dual4(a1, rd.G1, ds[1], ds[2], rd.g_mul(ds[1], ds[2]))
        prod6 = rd.G1
        for b in range(6):
            dd = ds[b + 3]
            prod6 = rd.g_mul(prod6, rd.g_add(rd.g_sub(rd.G1, r[b]), rd.g_mul(r[b], dd)))
        return rd.g_mul(rd.g_mul(p0, p1), prod6)

    def _query_w(z: int, r):
        res = rd.G1
        for b in range(6):
            res = rd.g_mul(res, rd.g_add(rd.g_sub(rd.G1, r[b]), _g_mul_m(_d_iter_m(b, z), r[b])))
        return res

    _r_g = [_g_of_f(rk) for rk in d["coins"]["finalRounds"]]
    _a0 = d["coins"]["fold0"]
    _a1 = d["coins"]["fold1"]
    _xm = d["coins"]["masked"]
    _kap = _g_of_f(d["coins"]["kappa"])
    _rho = _g_of_f(d["coins"]["residual"])
    _fb = _g_of_f(d["coins"]["finalBatch"])
    _fin_ev = _cube_eval(fvec, _r_g)
    _inact_blk = [
        _dual4(
            _a1,
            *[
                _dual4(
                    _a0,
                    *[_g_of_bool(tw.pin3_inactive(tw._s2_row(b + 4 * (a + 4 * ti)))) for b in range(4)],
                )
                for a in range(4)
            ],
        )
        for ti in range(64)
    ]
    _wt_c = [
        _cube_eval(_inact_blk, _r_g),
        _sem_w(_xm, 0, _a0, _a1, _r_g),
        _sem_w(_xm, 1, _a0, _a1, _r_g),
        _sem_w(_xm, 2, _a0, _a1, _r_g),
        _mask_w(_xm, _a0, _a1, _r_g),
        _ood_w(d["coins"]["ood"][0], ood_invs[0], _a0, _a1, _r_g),
        _ood_w(d["coins"]["ood"][1], ood_invs[1], _a0, _a1, _r_g),
        _ood_w(d["coins"]["ood"][2], ood_invs[2], _a0, _a1, _r_g),
    ]
    _folded_ev = rd.g_eval(_wt_c, _kap)
    _q_evs = [_query_w(z_vals[j], _r_g) for j in range(21)]
    _q_ev = rd.g_eval(_q_evs, _rho)
    _wt_ev = rd.g_add(_folded_ev, rd.g_mul(_fb, _q_ev))
    assert rd.g_mul(_fin_ev, _wt_ev) == d["final_steps"][-1], f"lastWeight mismatch for {pfx}"

    lines.append(
        f"private theorem {pfx}FinEval_eq :\n"
        f"    cubeEvalG10 6 {pfx}FinTbl (fun k => G10.ofF5 ({pfx}FinalR k)) = {lb1.g10_lit(_fin_ev)} := by decide"
    )
    # Split inactiveEvalG10 (64 blocks) into 8 groups of 8 blocks via precomputed block table
    lines.append(f"private def {pfx}InactTbl (t : Tail) : G10 :=")
    lines.append(la.emit_btree("t.val", [lb1.g10_lit(v) for v in _inact_blk], 0, "  "))
    for grp in range(8):
        lo_t, hi_t = grp * 8, grp * 8 + 8
        lines.append(
            f"private theorem {pfx}InactBlkG_{grp} :\n"
            f"    ∀ t : Fin 8, inactiveBlockG10 {pfx}Fold0 {pfx}Fold1 ⟨{lo_t} + t.val, by omega⟩ = {pfx}InactTbl ⟨{lo_t} + t.val, by omega⟩ := by decide"
        )
    lines.append(
        f"private theorem {pfx}WtC0_eq :\n"
        f"    inactiveEvalG10 {pfx}Fold0 {pfx}Fold1 (fun k => G10.ofF5 ({pfx}FinalR k)) = {lb1.g10_lit(_wt_c[0])} := by\n"
        f"  unfold inactiveEvalG10\n"
        f"  have htbl : inactiveBlockG10 {pfx}Fold0 {pfx}Fold1 = {pfx}InactTbl := by\n"
        f"    funext ⟨tv, htv⟩\n"
        f"    by_cases h0 : tv < 8\n"
        f"    · simpa using {pfx}InactBlkG_0 ⟨tv, h0⟩\n"
        f"    · by_cases h1 : tv < 16\n"
        f"      · simpa [show 8 + (tv - 8) = tv by omega] using {pfx}InactBlkG_1 ⟨tv - 8, by omega⟩\n"
        f"      · by_cases h2 : tv < 24\n"
        f"        · simpa [show 16 + (tv - 16) = tv by omega] using {pfx}InactBlkG_2 ⟨tv - 16, by omega⟩\n"
        f"        · by_cases h3 : tv < 32\n"
        f"          · simpa [show 24 + (tv - 24) = tv by omega] using {pfx}InactBlkG_3 ⟨tv - 24, by omega⟩\n"
        f"          · by_cases h4 : tv < 40\n"
        f"            · simpa [show 32 + (tv - 32) = tv by omega] using {pfx}InactBlkG_4 ⟨tv - 32, by omega⟩\n"
        f"            · by_cases h5 : tv < 48\n"
        f"              · simpa [show 40 + (tv - 40) = tv by omega] using {pfx}InactBlkG_5 ⟨tv - 40, by omega⟩\n"
        f"              · by_cases h6 : tv < 56\n"
        f"                · simpa [show 48 + (tv - 48) = tv by omega] using {pfx}InactBlkG_6 ⟨tv - 48, by omega⟩\n"
        f"                · simpa [show 56 + (tv - 56) = tv by omega] using {pfx}InactBlkG_7 ⟨tv - 56, by omega⟩\n"
        f"  rw [htbl]; decide"
    )
    for ri in range(3):
        lines.append(
            f"private theorem {pfx}WtC{ri + 1}_eq :\n"
            f"    semWeightEvalG10 {pfx}Masked {ri} {pfx}Fold0 {pfx}Fold1 (fun k => G10.ofF5 ({pfx}FinalR k)) = {lb1.g10_lit(_wt_c[ri + 1])} := by decide"
        )
    # Split maskWeightEvalG10 (10 x 28 terms) by i : Fin 10
    _mask_rows = []
    for _i in range(10):
        _acc = rd.G0
        _pw = rd.F1
        for _h in range(28):
            _k = (64 if _i < 8 else 704) + 32 * _i + _h + 2 * (_h // 14)
            _acc = rd.g_add(
                _acc,
                rd.g_mul(
                    rd.g_mul(
                        rd.g_mul(_g_of_f(_pw), _lane_dual(_a0, _k % 4)),
                        _lane_dual(_a1, (_k // 4) % 4),
                    ),
                    _cube_basis(_r_g, _k // 16),
                ),
            )
            _pw = rd.f_mul(_pw, _xm[_i])
        _mask_rows.append(_acc)
        lines.append(
            f"private theorem {pfx}MaskRow_{_i} :\n"
            f"    (List.ofFn fun h : Fin 28 => maskTermG10 {pfx}Masked {pfx}Fold0 {pfx}Fold1 (fun k => G10.ofF5 ({pfx}FinalR k)) ⟨{_i}, by decide⟩ h).foldl gAdd G10.zero = {lb1.g10_lit(_acc)} := by decide"
        )
    lines.append(
        f"private theorem {pfx}WtC4_eq :\n"
        f"    maskWeightEvalG10 {pfx}Masked {pfx}Fold0 {pfx}Fold1 (fun k => G10.ofF5 ({pfx}FinalR k)) = {lb1.g10_lit(_wt_c[4])} := by\n"
        f"  unfold maskWeightEvalG10\n"
        f"  have hrows : (List.ofFn fun i : Fin 10 =>\n"
        f"      (List.ofFn fun h : Fin 28 => maskTermG10 {pfx}Masked {pfx}Fold0 {pfx}Fold1 (fun k => G10.ofF5 ({pfx}FinalR k)) i h).foldl gAdd G10.zero) =\n"
        f"      [" + ", ".join(lb1.g10_lit(v) for v in _mask_rows) + "] := by\n"
        + "\n".join(
            f"    have hr{_i} := {pfx}MaskRow_{_i}" for _i in range(10)
        )
        + "\n    simp only [List.ofFn_succ, List.ofFn_zero]\n"
        + "    refine congrArg₂ List.cons hr0 (congrArg₂ List.cons hr1 (congrArg₂ List.cons hr2 (congrArg₂ List.cons hr3 (congrArg₂ List.cons hr4 (congrArg₂ List.cons hr5 (congrArg₂ List.cons hr6 (congrArg₂ List.cons hr7 (congrArg₂ List.cons hr8 (congrArg₂ List.cons hr9 rfl)))))))))\n"
        + "  rw [hrows]; decide"
    )
    for oi in range(3):
        lines.append(
            f"private theorem {pfx}WtC{oi + 5}_eq :\n"
            f"    oodWeightEvalG10 {pfx}Ood_{oi} {pfx}OodInv_{oi} {pfx}Fold0 {pfx}Fold1 (fun k => G10.ofF5 ({pfx}FinalR k)) = {lb1.g10_lit(_wt_c[oi + 5])} := by decide"
        )
    lines.append(
        f"private theorem {pfx}WtQ_eq :\n"
        f"    orderedQueryEvalG10 {pfx}ZNodes (G10.ofF5 {pfx}Residual) (fun k => G10.ofF5 ({pfx}FinalR k)) = {lb1.g10_lit(_q_ev)} := by decide"
    )
    lines.append(
        f"private theorem {pfx}WtEval_eq :\n"
        f"    orderedLastWeightEvalG10 {pfx}Masked {pfx}Ood_0 {pfx}Ood_1 {pfx}Ood_2\n"
        f"      {pfx}OodInv_0 {pfx}OodInv_1 {pfx}OodInv_2\n"
        f"      (G10.ofF5 {pfx}Kappa) {pfx}Fold0 {pfx}Fold1 (G10.ofF5 {pfx}Residual) (G10.ofF5 {pfx}FinalBatch)\n"
        f"      {pfx}ZNodes (fun k => G10.ofF5 ({pfx}FinalR k)) = {lb1.g10_lit(_wt_ev)} := by\n"
        f"  unfold orderedLastWeightEvalG10\n"
        f"  rw [{pfx}WtC0_eq, {pfx}WtC1_eq, {pfx}WtC2_eq, {pfx}WtC3_eq, {pfx}WtC4_eq, {pfx}WtC5_eq, {pfx}WtC6_eq, {pfx}WtC7_eq, {pfx}WtQ_eq]\n"
        f"  decide"
    )

    # 1) Claim 0: `readG claims 0 = secondOut ...`
    lines.append(
        f"""
theorem {pfx}SecondOut_eq :
    IOP.secondOut v2Geometry Record.excluded
      (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w =
      {pfx}SecondOut.toG := by
  have hfc : IOP.claim v2Geometry Record.excluded
      (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w =
      (gEval (chunksG10 {pfx}Cs_31 0 :: List.ofFn (fun j : Fin 7 => batchG10 {pfx}Affine ({pfx}AnsF5 j)))
        (G10.ofF5 {pfx}Kappa)).toG := by
    unfold IOP.claim IOP.claimPoly IOP.combined
    rw [{pfx}W_kappa]
    have hinact : (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages.inactive =
        (chunksG10 {pfx}Cs_31 0).toG := by
      change Sequential.readG (Sequential.bodies tr (Run.script {pfx}Recorded) .kappa 0) 0 = _
      rw [{pfx}BodyEq_kappa_0]; exact readG_chunksBytes {pfx}Cs_31 0
    have hbat (j : Fin 7) :
        IOP.batch ({pfx}Attempt.w .affineBatch : Coeff G)
          (fun col => v2Geometry.e ((scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages.answers j col)) =
          (batchG10 {pfx}Affine ({pfx}AnsF5 j)).toG := by
      rw [{pfx}W_affineBatch]
      have ha : (fun col => v2Geometry.e ((scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages.answers j col)) =
          fun col => algebraMap F G ({pfx}AnsF5 j col).toF := by
        funext col; rw [{pfx}Answers_eq j col]; rfl
      rw [ha, ← batchG10_toG]
    rw [hinact]
    let arr : Fin 8 → G10 := Fin.cons (chunksG10 {pfx}Cs_31 0) (fun j => batchG10 {pfx}Affine ({pfx}AnsF5 j))
    have hcons : Fin.cons (chunksG10 {pfx}Cs_31 0).toG
        (fun j : Fin 7 => IOP.batch ({pfx}Attempt.w .affineBatch : Coeff G)
          (fun col => v2Geometry.e ((scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages.answers j col))) =
        fun k : Fin 8 => (arr k).toG := by
      funext k; refine Fin.cases rfl (fun j => hbat j) k
    rw [hcons, show v2Geometry.e {pfx}Kappa.toF = (G10.ofF5 {pfx}Kappa).toG from (G10.toG_ofF5 _).symm, ← gEval_ofFn]
    rfl
  have hfo : IOP.firstOut v2Geometry Record.excluded
      (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w =
      {pfx}FirstOut.toG := by
    unfold IOP.firstOut
    change (Sequential.foldRound (Sequential.bodies tr (Run.script {pfx}Recorded) .fold₀ 0)
      (IOP.claim v2Geometry Record.excluded (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w)).val.eval
      (show G from {pfx}Attempt.w .fold₀) = {pfx}FirstOut.toG
    rw [{pfx}BodyEq_fold₀_0, hfc, {pfx}W_fold0]
    exact (eval_foldRound {pfx}Body_32 _ {pfx}Fold0 (fun k => chunksG10 {pfx}Cs_32 (40 * k.val))
      (fun k => readG_chunksBytes {pfx}Cs_32 k.val)).trans (congrArg G10.toG (by decide))
  unfold IOP.secondOut
  change (Sequential.foldRound ((Sequential.bodies tr (Run.script {pfx}Recorded) .fold₁ 0).drop 32)
    (IOP.firstOut v2Geometry Record.excluded (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w)).val.eval
    (show G from {pfx}Attempt.w .fold₁) = {pfx}SecondOut.toG
  rw [{pfx}BodyEq_fold₁_0, hfo, {pfx}W_fold1]
  have hd33 : ({pfx}Body_33).drop 32 = chunksBytes {pfx}Cs_33tail := by
    unfold {pfx}Body_33 {pfx}Cs_33tail chunksBytes
    rw [List.drop_append_of_le_length (by rw [D1Inst.T.Sized.size])]
    simp [D1Inst.T.Sized.size, chunksBytes]
  rw [hd33]
  exact (eval_foldRound _ _ {pfx}Fold1 (fun k => chunksG10 {pfx}Cs_33tail (40 * k.val))
    (fun k => readG_chunksBytes {pfx}Cs_33tail k.val)).trans (congrArg G10.toG (by decide))

theorem {pfx}Claim0 :
    Sequential.readG {claims_name} 0 =
      IOP.secondOut v2Geometry Record.excluded
        (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w := by
  rw [{pfx}SecondOut_eq]
  exact (readG_chunksBytes {pfx}Cs_49 0).trans (congrArg G10.toG (by decide))

theorem {pfx}QueryClaim_eq :
    orderedQueryClaim v2Geometry Record.excluded
      (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w {ord_name} =
      {pfx}QueryClaim.toG := by
  unfold orderedQueryClaim orderedResidual IOP.rho
  rw [{pfx}W_residual, show v2Geometry.e {pfx}Residual.toF = (G10.ofF5 {pfx}Residual).toG from (G10.toG_ofF5 _).symm]
  have hrv : (fun j : Fin 21 =>
      IOP.rightValue v2Geometry Record.excluded
        (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w ({ord_name} j)) =
      fun j : Fin 21 => ({pfx}RVArr j).toG := by
    funext ⟨jv, hjv⟩; match jv, hjv with"""
    )
    for j in range(21):
        lines.append(
            f"    | {j}, _ => exact ({pfx}Open_{j} (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages).2"
        )
    lines.append(
        f"""    | _ + 21, h => exact False.elim (by omega)
  rw [hrv, ← gEval_ofFn]
  exact congrArg G10.toG (by decide)

theorem {pfx}Claim1 :
    Sequential.readG {claims_name} 1 =
      orderedQueryClaim v2Geometry Record.excluded
        (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w {ord_name} := by
  rw [{pfx}QueryClaim_eq]
  exact (readG_chunksBytes {pfx}Cs_49 1).trans (congrArg G10.toG (by decide))

theorem {pfx}First :
    let c := scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt
    let T := scaledFill v2ScaledLayout c.messages {pfx}Leaves
    IOP.foldIn T.first.val = IOP.claim v2Geometry Record.excluded T {pfx}Attempt.w :=
  foldIn_foldRound _ _

theorem {pfx}Second :
    let c := scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt
    let T := scaledFill v2ScaledLayout c.messages {pfx}Leaves
    IOP.foldIn T.second.val = IOP.firstOut v2Geometry Record.excluded T {pfx}Attempt.w :=
  foldIn_foldRound _ _

theorem {pfx}Check :
    let c := scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt
    let T := scaledFill v2ScaledLayout c.messages {pfx}Leaves
    (orderedResidual {ord_name} (IOP.left v2Geometry Record.excluded T {pfx}Attempt.w)).eval
      (IOP.rho v2Geometry Record.excluded {pfx}Attempt.w) = 0 := by
  intro c T
  refine orderedResidual_zero {ord_name} _ ?_ _
  intro ⟨jv, hjv⟩; match jv, hjv with"""
    )
    for j in range(21):
        lines.append(f"  | {j}, _ => exact ({pfx}Open_{j} c.messages).1")
    lines.append("  | _ + 21, h => exact False.elim (by omega)")

    # 6-round final sumcheck
    lines.append(
        f"""
private theorem {pfx}StartLast_eq :
    let c := scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt
    Sequential.startLast v2Geometry ⟨Sequential.bodies tr (Run.script {pfx}Recorded), {pfx}Leaves, {pfx}Attempt.w⟩ =
      orderedLastClaim v2Geometry Record.excluded c.messages {pfx}Attempt.w {ord_name} := by
  intro c
  rw [orderedLastClaim]
  change Sequential.readG (Sequential.bodies tr (Run.script {pfx}Recorded) .finalBatch 0) 0 +
      v2Geometry.e (show F from {pfx}Attempt.w .finalBatch) *
        Sequential.readG (Sequential.bodies tr (Run.script {pfx}Recorded) .finalBatch 0) 1 = _
  rw [{pfx}BodyEq_finalBatch_0]
  change Sequential.readG {claims_name} 0 + v2Geometry.e (show F from {pfx}Attempt.w .finalBatch) * Sequential.readG {claims_name} 1 = _
  rw [{pfx}Claim0, {pfx}Claim1]

private theorem {pfx}FinRun :
    let raw := fun j : Fin 6 => Sequential.quad (Sequential.bodies tr (Run.script {pfx}Recorded) .finalRounds j.val)
    let lp := IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w
    let st := Sequential.startLast v2Geometry ⟨Sequential.bodies tr (Run.script {pfx}Recorded), {pfx}Leaves, {pfx}Attempt.w⟩
    IOP.Sequential.running raw lp st 6 = {pfx}FinStep_6.toG := by
  intro raw lp st
  have hlp (k : Fin 6) : lp k = (G10.ofF5 ({pfx}FinalR k)).toG := by
    change v2Geometry.e (({pfx}Attempt.w .finalRounds : Fin 6 → F) k) = _
    rw [{pfx}W_finalRounds]; exact (G10.toG_ofF5 _).symm
  have h0 : IOP.Sequential.running raw lp st 0 = {pfx}FinStep_0.toG := by
    change st = {pfx}FinStep_0.toG
    rw [show st = orderedLastClaim v2Geometry Record.excluded
      (scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt).messages {pfx}Attempt.w {ord_name} from {pfx}StartLast_eq]
    unfold orderedLastClaim
    rw [{pfx}SecondOut_eq, {pfx}QueryClaim_eq, {pfx}W_finalBatch,
        show v2Geometry.e {pfx}FinalBatch.toF = (G10.ofF5 {pfx}FinalBatch).toG from (G10.toG_ofF5 _).symm,
        ← gMul_toG, ← gAdd_toG]
    exact congrArg G10.toG (by decide)"""
    )
    for k in range(6):
        r = 50 + k
        lines.append(
            f"  have h{k + 1} : IOP.Sequential.running raw lp st {k + 1} = {pfx}FinStep_{k + 1}.toG := by\n"
            f"    rw [IOP.Sequential.running.eq_def]; dsimp only; rw [dite_eq_left (by decide : {k} < 6), h{k}, hlp ⟨{k}, by decide⟩]\n"
            f"    dsimp only [raw]; rw [{pfx}BodyEq_finalRounds_{k}]\n"
            f"    exact (eval_restore_quad {pfx}Body_{r} (chunksG10 {pfx}Cs_{r} 0) (chunksG10 {pfx}Cs_{r} 40)\n"
            f"      {pfx}FinStep_{k} (G10.ofF5 ({pfx}FinalR ⟨{k}, by decide⟩))\n"
            f"      (readG_chunksBytes {pfx}Cs_{r} 0) (readG_chunksBytes {pfx}Cs_{r} 1)).trans (congrArg G10.toG (by decide))"
        )
    lines.append("  exact h6\n")

    lines.append(
        f"""theorem {pfx}Final :
    let c := scaledClaim v2Geometry v2ScaledLayout tr {pfx}Attempt
    let T := scaledFill v2ScaledLayout c.messages {pfx}Leaves
    let A := Payment.Pin3.completeAir {pay_name}.toStatement v2Geometry
    IOP.Chain (fun i => (T.certificate i).val) (IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w)
      (orderedLastClaim v2Geometry Record.excluded T {pfx}Attempt.w {ord_name})
      (A.finalEval T.final (IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w) *
        A.finalEval (orderedLastWeight v2Geometry A Record.excluded {pfx}Attempt.w {ord_name})
          (IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w)) := by
  intro c T A
  have hbound := IOP.Sequential.boundaries
    (fun j : Fin 6 => Sequential.quad (Sequential.bodies tr (Run.script {pfx}Recorded) .finalRounds j.val))
    (IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w)
    (Sequential.startLast v2Geometry ⟨Sequential.bodies tr (Run.script {pfx}Recorded), {pfx}Leaves, {pfx}Attempt.w⟩)
  have hlp : IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w = fun k : Fin 6 => (G10.ofF5 ({pfx}FinalR k)).toG := by
    funext k; change v2Geometry.e (({pfx}Attempt.w .finalRounds : Fin 6 → F) k) = _
    rw [{pfx}W_finalRounds]; exact (G10.toG_ofF5 _).symm
  have hfin : A.finalEval T.final (IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w) =
      (cubeEvalG10 6 {pfx}FinTbl (fun k => G10.ofF5 ({pfx}FinalR k))).toG := by
    rw [hlp]
    change Cube.evaluate 6 (Payload.decode (Sequential.bodies tr (Run.script {pfx}Recorded) .queries 0)) _ = _
    rw [{pfx}BodyEq_queries_0]
    have hdec : Payload.decode {pfx}Body_34 = fun i : Tail => ({pfx}FinTbl i).toG := by
      funext i; exact (payload_decode_chunksBytes {pfx}Cs_34 i).trans (congrArg G10.toG ({pfx}FinTbl_eq i))
    rw [hdec]
    exact cubeEvalG10_toG 6 {pfx}FinTbl (fun k => G10.ofF5 ({pfx}FinalR k))
  have hwt : A.finalEval (orderedLastWeight v2Geometry A Record.excluded {pfx}Attempt.w {ord_name})
      (IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w) =
      (orderedLastWeightEvalG10 {pfx}Masked {pfx}Ood_0 {pfx}Ood_1 {pfx}Ood_2
        {pfx}OodInv_0 {pfx}OodInv_1 {pfx}OodInv_2
        (G10.ofF5 {pfx}Kappa) {pfx}Fold0 {pfx}Fold1 (G10.ofF5 {pfx}Residual) (G10.ofF5 {pfx}FinalBatch)
        {pfx}ZNodes (fun k => G10.ofF5 ({pfx}FinalR k))).toG := by
    rw [hlp]
    refine cube_eval_orderedLastWeight {pay_name}.toStatement {pfx}Attempt.w {ord_name}
      {pfx}Masked {pfx}Ood_0 {pfx}Ood_1 {pfx}Ood_2 {pfx}OodInv_0 {pfx}OodInv_1 {pfx}OodInv_2
      (G10.ofF5 {pfx}Kappa) {pfx}Fold0 {pfx}Fold1 (G10.ofF5 {pfx}Residual) (G10.ofF5 {pfx}FinalBatch)
      {pfx}ZNodes (fun k => G10.ofF5 ({pfx}FinalR k))
      (fun i => congrFun {pfx}W_masked i) {pfx}W_ood (by decide) (by decide) (by decide)
      (by rw [{pfx}W_kappa]; exact (G10.toG_ofF5 _).symm)
      {pfx}W_fold0 {pfx}W_fold1
      (by rw [{pfx}W_residual]; exact (G10.toG_ofF5 _).symm)
      (by rw [{pfx}W_finalBatch]; exact (G10.toG_ofF5 _).symm)
      ?_
    intro ⟨jv, hjv⟩; match jv, hjv with"""
    )
    for j in range(21):
        lines.append(f"    | {j}, _ => exact {pfx}Geom_{j}.2.2.2.2")
    lines.append(
        f"""    | _ + 21, h => exact False.elim (by omega)
  have hend : A.finalEval T.final (IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w) *
      A.finalEval (orderedLastWeight v2Geometry A Record.excluded {pfx}Attempt.w {ord_name})
        (IOP.lastPoint v2Geometry Record.excluded {pfx}Attempt.w) = {pfx}FinStep_6.toG := by
    rw [hfin, hwt, {pfx}FinEval_eq, {pfx}WtEval_eq, ← gMul_toG]
    exact congrArg G10.toG (by decide)
  rw [hend, ← {pfx}FinRun]
  have hst : orderedLastClaim v2Geometry Record.excluded T {pfx}Attempt.w {ord_name} =
      Sequential.startLast v2Geometry ⟨Sequential.bodies tr (Run.script {pfx}Recorded), {pfx}Leaves, {pfx}Attempt.w⟩ :=
    {pfx}StartLast_eq.symm
  rw [hst]
  exact hbound

#print axioms {pfx}Claim0
#print axioms {pfx}Claim1
#print axioms {pfx}Check
#print axioms {pfx}Final
end V2Model.D1Replay
"""
    )
    return "\n".join(lines)


def gen_accept_module(pfx: str, offer_idx: int, area_mod: str, final_mod: str) -> str:
    """Emit `TAccept.lean` or `WAccept.lean`: full `V2.Campaign.Pin3.accepts 2535 tr (offers i)`."""
    val_thm = "transfer_validate" if pfx == "t" else "withdrawal_validate"
    chg_thm = "transfer_change_sentinel" if pfx == "t" else "withdrawal_change_sentinel"
    stem = "transfer" if pfx == "t" else "withdrawal"
    rec_check = (
        "fun _ => transfer_recipient_sentinel"
        if pfx == "t"
        else "fun h => absurd h (by decide)"
    )
    return f"""import d1replay.{area_mod}
import d1replay.{final_mod}

/-!
# {pfx.upper()} accepted model-verifier replay: `V2.Campaign.Pin3.accepts 2535 tr (offers {offer_idx})`
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Refine.Fwd8 V2.Refine.Fwd8.Pin3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

theorem {pfx}Accepts : V2.Campaign.Pin3.accepts 2535 tr (offers ⟨{offer_idx}, by decide⟩) := by
  refine ⟨⟨{val_thm}, {pfx}Log, {pfx}Recorded, {pfx}Success, {pfx}Leaves, ?_⟩, {chg_thm}, {rec_check}⟩
  have hpp : parseProof tr (Run.script {pfx}Recorded) (offers ⟨{offer_idx}, by decide⟩).proof
      (offers ⟨{offer_idx}, by decide⟩).claims (offers ⟨{offer_idx}, by decide⟩).counters
      (publicBytes (offers ⟨{offer_idx}, by decide⟩).pay (offers ⟨{offer_idx}, by decide⟩).env) ≠ none := by
    change parseProof tr (Run.script {pfx}Recorded) (offers ⟨{offer_idx}, by decide⟩).proof
      {stem}Claims ⟨fun _ => 0, 2⟩
      (publicBytes {stem}Pay {stem}Env) ≠ none
    rw [show (offers ⟨{offer_idx}, by decide⟩).proof = {pfx}Proof from {pfx}Proof_eq.symm, {pfx}ParseProof]
    decide
  refine ⟨hpp, {pfx}ScanTuple, {pfx}Nodes, {pfx}Claim0, {pfx}Claim1, ?_⟩
  exact ⟨{pfx}Semantic, {pfx}Distinct, {pfx}First, {pfx}Second, {pfx}Check, {pfx}Final⟩

#print axioms {pfx}Accepts
end V2Model.D1Replay
"""
