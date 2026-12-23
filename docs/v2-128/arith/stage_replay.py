"""Stage universal (payment-independent, oracle-independent) verifier-replay refinement
modules against the V2-PIN-5 prover translation (AspisV2Prover/Funs.lean)."""
import argparse
import sys
import types
from pathlib import Path
from textwrap import dedent, indent

HERE = Path(__file__).resolve().parent
V2 = HERE.parent

HEAD = """
namespace V2.Coupling.Fifteen.Arith.Replay
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.IOP
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_format f5w24_verify
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option autoImplicit false
"""

END = """
end
end V2.Coupling.Fifteen.Arith.Replay
"""


def _load_lanes9():
    rec_stub = types.ModuleType("recording")
    rec_stub.emit = lambda *a, **kw: None
    rec_stub.prior = lambda *a, **kw: None
    sys.modules.setdefault("recording", rec_stub)
    sys.path.insert(0, str(V2 / "prover8"))
    sys.path.insert(0, str(V2 / "prover9"))
    import lanes as lanes9
    return dict(lanes9.sources())


def generate(funs_path: Path | None):
    lanes9_map = _load_lanes9()
    refine = V2 / "refine"
    p5 = V2 / "prover-refine5"

    def read_src(name: str) -> str:
        if name in lanes9_map:
            return lanes9_map[name]
        if name == "AspisV2Prover/Funs":
            if funs_path is None:
                raise FileNotFoundError("AspisV2Prover/Funs.lean required for ReplayTagRow")
            return funs_path.read_text()
        for d in (refine, p5):
            cand = d / (name + ".lean")
            if cand.exists():
                return cand.read_text()
        raise FileNotFoundError(name)

    def part(module: str, start: str, stop: str) -> str:
        src = read_src(module)
        i = src.index(start)
        return src[i:src.index(stop, i)] + "\n"

    def module(deps: str, body: str, axioms: str, extra_open: str = "") -> str:
        imports = "".join("import " + n + "\n" for n in deps.split())
        audit = "".join("#print axioms " + n + "\n" for n in axioms.split())
        hdr = HEAD + (extra_open + "\n" if extra_open else "")
        return imports + hdr + body + audit + END

    aliases = part("Dense9", "open Lean in", "theorem dense_finish").replace(
        "V2.Prover8.Term", "V2.Coupling.Fifteen.Arith.Replay"
    )

    # 1. ReplayRead
    field = (
        part("Basis", "theorem basis_value", "#print axioms")
        + part("Decode", "def atByte", "theorem limbs_check")
        + part("Decode", "def unpack", "theorem f_parse")
        + part("Decode", "theorem unpack_value", "theorem f_decode")
        + part("LeafBytes", "theorem usize_add_result", "theorem first_len")
        + part("LeafBytes", "theorem leaf_slice", "theorem key_three")
        + part("FieldRead", "theorem slice_word", "#print axioms")
        + part("WideGuard", "theorem groups_ok", "def twice")
        + part("LaneValsRefine", "theorem c1_leaf_bytes_ok", "def hadamardM")
        + part("KeyRows", "def at21 ", "def readyKeys")
    )
    yield "ReplayRead", module("Prover4Base P9.Packet", field, "field_read groups_ok opening_bytes_ok")

    # 2. ReplayInject
    inject = part("CoinDeterminism", "theorem limb_eq_of_abs", "theorem onCircle_unique")
    yield "ReplayInject", module("ReplayRead", inject, "absF_injective")

    # 3. ReplayParse
    parse = (
        part("Decode", "theorem limbs_check", "def unpack")
        + part("Decode", "theorem f_parse", "theorem unpack_value")
    )
    yield "ReplayParse", module("ReplayRead", parse, "f_parse")

    # 4. ReplayGeo (Hint12 + universal Step12 + universal Geometry12 + universal Projection12)
    wire_p1 = read_src("WireAssemblyPart1")
    check_geo = read_src("CheckedGeometry")
    chunks_src = read_src("ExactChunks")
    leaf_src = read_src("LeafBytes")
    proj_src = read_src("ProjectedRefine")

    hint_body = """
theorem cut {n : ℕ} (f : Fin n → Bytes) (w : ℕ) (h : ∀ i, (f i).length = w) (i : Fin n) :
    (((List.ofFn f).flatten.drop (w*i.val)).take w) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.mul_zero,List.drop_zero]
      exact List.take_left' (h 0)
    · rw [Fin.val_succ,Nat.mul_succ,Nat.add_comm,← List.drop_drop,
        show (f 0 ++ _).drop w = _ from List.drop_left' (h 0)]
      exact ih _ (fun k => h k.succ) j

def rowAt (li : Line₁) :=
  (List.ofFn (fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor li k)⁻¹).val)).flatten

theorem row_len (li : Line₁) : (rowAt li).length = 20 := by
  simp [rowAt,List.ofFn_succ,le32]

abbrev hintCall := checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call

theorem hint_accepted (d : U32) (hd : CanonM31 d) (nz : absM31 d ≠ 0)
    (s : Slice U8) (len : s.val.length = 4) (hs : bytes s.val = le32 ((absM31 d)⁻¹).val) :
    ∃ u, hintCall () (d,s) = .ok (.Ok u) ∧ CanonM31 u ∧ absM31 u = (absM31 d)⁻¹ := by
  let a := Array.from s.val (show s.val.length = (4#usize).val from len)
  have arr : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s =
      Result.ok (.Ok a) := by simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, len, a]
  let u := core.num.U32.from_le_bytes a
  have val : u.val = ((absM31 d)⁻¹).val := by
    rw [show u = _ from rfl, codec_u32_from_le_bytes]
    rw [show a.val = s.val by simp [a]]
    rw [hs]
    have hlt := ((absM31 d)⁻¹).val_lt
    change _ < 2147483647 at hlt
    unfold Payload.word le32
    simp only [Nat.zero_add,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some,Nat.toUInt8,UInt8.toNat_ofNat']
    omega
  have cu : CanonM31 u := by rw [CanonM31,val]; exact ((absM31 d)⁻¹).val_lt
  have eu : absM31 u = (absM31 d)⁻¹ := by rw [absM31,val,ZMod.natCast_zmod_val]
  obtain ⟨m,em,cm,vm⟩ := m31_mul_refines u d cu hd
  rw [eu,inv_mul_cancel₀ nz] at vm
  have one : m = M31.ONE := by
    apply UScalar.val_eq_imp
    rw [← ZMod.val_natCast_of_lt cm]
    change (absM31 m).val = _
    rw [vm,M31.ONE]
    rfl
  have lt : ¬ u ≥ aspis_core.field.P := by
    change ¬ aspis_core.field.P.val ≤ u.val
    rw [emitted_P_val]
    exact Nat.not_le.mpr cu
  refine ⟨u,?_,cu,eu⟩
  rw [one] at em
  simp only [hintCall,checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call,
    Aeneas.Std.uncurry,arr,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_lift,
    show core.num.U32.from_le_bytes a = u from rfl,lt,↓reduceIte,em]
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,M31.Insts.CoreCmpPartialEqM31.eq,bind_ok]
"""
    geo_steps = []
    for k, (d, h) in enumerate(zip(("pt.x", "pt.y", "lx", "ly", "z"),
                                   ("hpt_x", "hpt_y", "hlx_c", "hly_c", "hz_c"))):
        geo_steps.append(f"""  obtain ⟨s{k},es{k},v{k}⟩ := slice_index_range_u8_ok row {4*k}#usize {4*k+4}#usize
    (by decide) (by rw [rlen]; decide)
  obtain ⟨x{k},ex{k},cx{k},ax{k}⟩ := hint_accepted {d} {h} (hd{k} ▸ V2.Sound.Geom.run_divisor_ne_zero li {k}) s{k}
    (by rw [v{k},List.length_take,List.length_drop,rlen]; decide) (by
      rw [hd{k},v{k},bytes,List.map_take,List.map_drop,← bytes,rbytes]
      exact cut (fun j : Fin 5 => le32 ((Exchange.Strict.Run.divisor li j)⁻¹).val) 4
        (fun _ => rfl) {k})""")

    step_body = (
        """
def enumChunksGeo (xs : List (Slice U8)) (rem : Slice U8) (i : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8) :=
  { iter := ⟨xs,rem⟩, count := i }

"""
        + chunks_src[chunks_src.index("theorem exact_chunks"):chunks_src.index("#print axioms")]
        + wire_p1[wire_p1.index("private theorem slice_index_range_u8_ok"):wire_p1.index("private theorem slice_index_range_to")]
        + wire_p1[wire_p1.index("private lemma zk3_mul_eq"):wire_p1.index("/-- **Headline `geometry_row")]
        + """
abbrev InvRow := Array M31 5#usize

def rowOK (li : Line₁) (r : InvRow) :=
  ∀ k : Fin 5, ∃ u, r.val[k.val]? = some u ∧ CanonM31 u ∧
    absM31 u = (Exchange.Strict.Run.divisor li k)⁻¹

theorem geo_step (queries : Array U32 21#usize) (q : U32) (li : Line₁)
    (hli : (Exchange.line li).val = q.val)
    (row : Slice U8) (xs : List (Slice U8)) (rem : Slice U8)
    (idx : Usize) (hi : idx.val < 21) (hq : Array.index_usize queries idx = Result.ok q)
    (inverses : alloc.vec.Vec InvRow) (line_z : alloc.vec.Vec M31)
    (hilen : inverses.val.length = idx.val) (hzlen : line_z.val.length = idx.val)
    (rlen : row.val.length = 20) (rbytes : bytes row.val = rowAt li) :
    ∃ (invRow : InvRow) (lz : M31) (inv1 : alloc.vec.Vec InvRow) (lz1 : alloc.vec.Vec M31),
      checked_geometry_f5_loop.body queries (enumChunksGeo (row :: xs) rem idx) inverses line_z =
        Result.ok (ControlFlow.cont (enumChunksGeo xs rem (Usize.wrapping_add idx 1#usize), inv1, lz1)) ∧
      inv1.val = inverses.val ++ [invRow] ∧ lz1.val = line_z.val ++ [lz] ∧
      rowOK li invRow ∧ CanonM31 lz ∧ absM31 lz = replayLineZ q.val := by
"""
        + wire_p1[wire_p1.index("  have hq_lt :", wire_p1.index("theorem geometry_row_refines")):
                  wire_p1.index("  obtain ⟨x0, hx0_ok", wire_p1.index("theorem geometry_row_refines"))]
        + "\n".join(geo_steps)
        + """
  obtain ⟨inv1,einv1,vinv1⟩ := vec_push_ok' inverses (Array.make 5#usize [x0,x1,x2,x3,x4]) (by omega)
  obtain ⟨lz1,elz1,vlz1⟩ := vec_push_ok' line_z z (by omega)
  have nxt := usize_add_wrap_eq idx 1#usize (by simp; omega)
"""
        + check_geo[check_geo.index("  have next_it :"):check_geo.index("  simp only [checked_geometry_f5_loop.body")]
            .replace("enumChunks", "enumChunksGeo")
            .replace("(next_val idx 21#usize hi).symm", "nxt.symm")
        + """
  refine ⟨_,z,inv1,lz1,?_,vinv1,vlz1,?_,hz_c,?_⟩
  · simp only [checked_geometry_f5_loop.body, next_it, Aeneas.Std.uncurry, bind_ok, hq, bind_lift,
      show UScalar.cast .Usize q = u from rfl, hfi0, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, hpt_ok, hdiv_ok,
      show Usize.wrapping_mul i 4#usize = i1 from rfl, hfi1, hlx_ok,
      show Usize.wrapping_add i1 3#usize = i3 from rfl,hfi2,hly_ok,hm_ok,hm1_ok,hz_ok,
      es0,es1,es2,es3,es4,ex0,ex1,ex2,ex3,ex4,einv1,elz1]
  · intro k
    fin_cases k
"""
        + "".join(f"    · exact ⟨x{k},rfl,cx{k},by rw [ax{k},hd{k}]; rfl⟩\n" for k in range(5))
        + """  · rw [hz_a,hm1_a,hm_a,show absM31 M31.ONE = 1 by rw [M31.ONE]; rfl,
      hlx_a,hi1,Nat.mul_comm 4,replayLineZ]
    ring

def PartialRows (lines : Fin 21 → Line₁) (n : ℕ) (inv : alloc.vec.Vec InvRow) (z : alloc.vec.Vec M31) :=
  ∀ i : Fin 21, i.val < n → ∃ r x,
    inv.val[i.val]? = some r ∧ z.val[i.val]? = some x ∧
    rowOK (lines i) r ∧ CanonM31 x ∧ absM31 x = replayLineZ (Exchange.line (lines i)).val

def GeoValid (lines : Fin 21 → Line₁) (g : QueryGeometryF5) :=
  g.inverses.val.length = 21 ∧ g.line_z.val.length = 21 ∧ PartialRows lines 21 g.inverses g.line_z

theorem geo_rows (lines : Fin 21 → Line₁) (queries : Array U32 21#usize)
    (hord : ∀ j : Fin 21, (Exchange.line (lines j)).val = (queries.val[j.val]'(by rw [queries.property]; exact j.isLt)).val)
    (hints_bytes : Bytes) (hhints : hints_bytes = (List.ofFn (fun i : Fin 21 => rowAt (lines i))).flatten)
    (xs : List (Slice U8)) (rem : Slice U8) (idx : Usize)
    (inv : alloc.vec.Vec InvRow) (z : alloc.vec.Vec M31)
    (hsum : idx.val + xs.length = 21)
    (hi : inv.val.length = idx.val) (hz : z.val.length = idx.val)
    (hrows : ∀ k (c : Slice U8), xs[k]? = some c →
      c.val.length = 20 ∧ bytes c.val = slice hints_bytes (20 * (idx.val + k)) 20)
    (prev : PartialRows lines idx.val inv z) :
    ∃ g, checked_geometry_f5_loop (enumChunksGeo xs rem idx) queries inv z =
      Result.ok (.Ok g) ∧ GeoValid lines g := by
  induction xs generalizing idx inv z with
  | nil =>
    have h21 : idx.val = 21 := by simpa using hsum
    have stop : checked_geometry_f5_loop.body queries (enumChunksGeo [] rem idx) inv z =
        Result.ok (ControlFlow.done (.Ok ⟨inv,z⟩)) := by
      simp [checked_geometry_f5_loop.body,enumChunksGeo,
        core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorChunksExact.next,Aeneas.Std.uncurry]
    refine ⟨⟨inv,z⟩,?_,hi.trans h21,hz.trans h21,h21 ▸ prev⟩
    unfold checked_geometry_f5_loop
    rw [loop]
    simp only [stop,bind_ok]
  | cons row xs ih =>
    rw [List.length_cons] at hsum
    have lt : idx.val < 21 := by omega
    let j : Fin 21 := ⟨idx.val,lt⟩
    have bound : idx.val < queries.val.length := by rw [queries.property]; exact lt
    have hq : Array.index_usize queries idx =
        .ok (queries.val[idx.val]'bound) := by
      simp [Array.index_usize,List.getElem?_eq_getElem bound]
    obtain ⟨len,b⟩ := hrows 0 row rfl
    have rowbytes : bytes row.val = rowAt (lines j) := by
      rw [b,Nat.add_zero,hhints]
      exact cut (fun i => rowAt (lines i)) 20 (fun i => row_len _) j
    obtain ⟨r,x,inv1,z1,go,ei,ez,hr,cx,vx⟩ :=
      geo_step queries _ (lines j) (hord j) row xs rem idx lt hq inv z hi hz len rowbytes
    let next := Usize.wrapping_add idx 1#usize
    have n : next.val = idx.val + 1 := usize_add_wrap_eq idx 1#usize (by simp; omega)
    have prev1 : PartialRows lines next.val inv1 z1 := by
      intro i le
      rw [ei,ez]
      by_cases before : i.val < idx.val
      · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
        exact prev i before
      · have eq : i = j := Fin.ext (by change i.val = idx.val; omega)
        subst i
        rw [List.getElem?_append_right (by exact hi.le),List.getElem?_append_right (by exact hz.le)]
        refine ⟨r,x,?_,?_,hr,cx,by rw [hord j]; exact vx⟩ <;> simp [j,hi,hz]
    obtain ⟨g,hg,valid⟩ := ih next inv1 z1 (by omega)
      (by simp [ei,hi,n]) (by simp [ez,hz,n]) (by
        intro k c e
        rw [n,show idx.val + 1 + k = idx.val + (k+1) by omega]
        exact hrows (k+1) c e) prev1
    refine ⟨g,?_,valid⟩
    unfold checked_geometry_f5_loop
    rw [loop]
    simp only [go,bind_ok]
    exact hg

theorem checked_geometry_universal (lines : Fin 21 → Line₁) (queries : Array U32 21#usize)
    (hord : ∀ j : Fin 21, (Exchange.line (lines j)).val = (queries.val[j.val]'(by rw [queries.property]; exact j.isLt)).val)
    (hints : alloc.vec.Vec U8) (hlen : hints.val.length = 420)
    (hdata : bytes hints.val = (List.ofFn (fun i : Fin 21 => rowAt (lines i))).flatten) :
    ∃ g, checked_geometry_f5 queries (alloc.vec.Vec.deref hints) =
      Result.ok (.Ok g) ∧ GeoValid lines g := by
  have len : (alloc.vec.Vec.deref hints).val.length = 420 := by
    rw [vec_deref_val_w]; exact hlen
  obtain ⟨xs,rem,hce,hcard,hpart⟩ := chunk_list _ 20#usize (by decide) 21 len
  have hne : (Slice.len (alloc.vec.Vec.deref hints) != 420#usize) = false := by
    have eq : Slice.len (alloc.vec.Vec.deref hints) = 420#usize := UScalar.eq_of_val_eq (by simp [Slice.len,len])
    simp [eq]
  have fmt : f5w24_format.GEOMETRY_BYTES = Result.ok 420#usize := by
    unfold f5w24_format.GEOMETRY_BYTES f5w24_format.QUERIES
    rw [show (21#usize * 20#usize : Result Usize) = Result.ok 420#usize by
      change UScalar.mul 21#usize 20#usize = _
      unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
      have hz : 420 < 2 ^ System.Platform.numBits := UScalar.hBounds 420#usize
      simp [hz, Result.ofOption]]
  simp only [checked_geometry_f5,fmt,bind_ok,hne,Bool.false_eq_true,↓reduceIte,
    hce,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [vec_deref_val_w, hdata] at hpart
  exact geo_rows lines queries hord _ rfl xs rem 0#usize _ _ (by simp [hcard]) rfl rfl (by simpa using hpart)
    (fun i h => False.elim (Nat.not_lt_zero i.val h))
"""
    )

    proj_body = proj_src[proj_src.index("def CircleProjOK"):proj_src.index("theorem source_rho_powers")]
    proj_body = (
        proj_body.replace("(x : Bytes) (lines : Fin 21 → Line₁)", "(lines : Fin 21 → Line₁)")
        .replace("GeoValues x lines geo", "GeoValid lines geo")
        .replace("projected_f5_loop_refines x lines", "projected_f5_loop_refines lines")
        .replace("hrowGeo⟩ := hgeo.2.2 idx", "hrowGeo,_,_⟩ := hgeo.2.2 idx hlt")
        .replace("⟨_, _, i", "⟨i")
        .replace("⟨_, _, lz", "⟨lz")
        .replace("hrowGeo.1 ", "hrowGeo ")
        .replace(" := scale ", " := V2.Prover8.Term.scale ")
    )
    proj_prelude = """
abbrev inc (i : Usize) := Usize.wrapping_add i 1#usize

theorem quarter_base : absM31 weights.QUARTER * 4 = (1 : M) := by
  unfold weights.QUARTER
  decide +kernel

""" + (
        check_geo[check_geo.index("theorem vec_push_ok"):check_geo.index("abbrev InvRow")]
        + proj_src[proj_src.index("theorem quarter_canon"):proj_src.index("theorem four_ne_f")]
        + proj_src[proj_src.index("theorem quarter_f"):proj_src.index("theorem four_ne_g")]
        + proj_src[proj_src.index("theorem range_next_lt"):proj_src.index("theorem powers_f_loop_refines")]
    )
    yield (
        "ReplayGeo",
        module(
            "ReplayRead WireAssemblyPart1 Inversion9",
            (hint_body + step_body + proj_prelude + proj_body).replace(
                "fibre_index_new_ok", "V2.ProverRefine4.fibre_index_new_ok"
            ),
            "hint_accepted geo_step checked_geometry_universal projected_f5_refines",
            "open V2.ZK3.Honest.Trial",
        ),
    )

    # 5. ReplayDots
    tools = (
        aliases
        + part("Arithmetic9", "theorem reduce_twice", "def add3raw")
        + part("Dense9", "theorem dense_finish", "#print axioms")
    )
    yield "ReplayDots", module("ReplayRead ReplayGeo", tools, "dense_done array_update_ok")

    # 6. ReplayLane, ReplayExt, ReplayJoint
    for name, dep, old, begin, audit in [
        ("ReplayLane", "ReplayDots", "LaneValsRefine", "def hadamardM", "lane_vals_f_refines"),
        ("ReplayExt", "ReplayLane", "ExtColRefine", "abbrev Row9", "ext_col_vals_f_refines"),
        ("ReplayJoint", "ReplayExt", "JointBaseRefine", "def openingWord", "joint_base_g_refines"),
    ]:
        body = part(old, begin, "#print axioms").replace("Refine.cap", "cap")
        if name == "ReplayLane":
            body = part("DomainPoint", "theorem usize_div_ok", "theorem usize_mod_ok") + body
        yield name, module(dep, aliases + body, audit)

    # 7. ReplayInner & ReplayLine (universal in `lines : Fin 21 → Line₁`!)
    inner = aliases + part("LineSumsRefine", "theorem eval5_scale", "/-! ### 2.")
    yield "ReplayInner", module("ReplayDots", inner, "line_limb_step line_sums_inner_refines")

    outer = part("LineSumsRefine", "def foldedHalfF", "/-! ### 4.")
    outer = (
        outer.replace("(xfull : Bytes) (lines : Fin 21 → Line₁)", "(lines : Fin 21 → Line₁)")
        .replace("GeoValues xfull lines geo", "GeoValid lines geo")
        .replace("half_idx xfull lines", "half_idx lines")
        .replace("hrowGeo⟩ := hgeo.2.2 idx", "hrowGeo, _, _⟩ := hgeo.2.2 idx hlt")
        .replace("hrowGeo.1 ", "hrowGeo ")
        .replace("⟨_, _, lx,", "⟨lx,")
        .replace("⟨_, _, ly,", "⟨ly,")
    )
    yield "ReplayLine", module("ReplayInner ReplayGeo", aliases + outer, "line_sums_half_g_refines")

    # 8. ReplayColumns, ReplayFirst, ReplayDecode, ReplayWindow, ReplayTags
    cols = (
        "open V2.Prover8.Term (Multiplier built build_multiplier prepared_mul_add)\n"
        + part("DecodeData", "def Decoded", "theorem decode_data").replace("(v : Vec", "(v : alloc.vec.Vec")
        + part("TaggedShape", "theorem wrapping_product", "theorem emitted_shape")
        + part("HornerReads", "theorem vector_read", "#print axioms")
        + part("ColumnsRun", "variable {data", "#print axioms")
    )
    yield "ReplayColumns", module("ReplayDots Horner8", cols, "columns_run")

    claim = (
        "open V2.Prover8.Term (build_multiplier)\n"
        + "abbrev BatchValues := Array Decic 30#usize\n"
        + aliases
        + part("FirstClaim", "theorem batch_loop1_run", "theorem columnValue_eq_sum")
    )
    claim = (
        claim.replace("Refine.cap", "cap")
        .replace("DenseValue", "DenseVal")
        .replace("dense_push", "dense_step")
        .replace("dense_initial", "dense_init")
        .replace("{k : Quintic} {z : Decic}", "{k : Quintic}")
        .replace("(run : batch_parts_and_horner_g_commuted", ":\n    ∃ z, batch_parts_and_horner_g_commuted")
        .replace("Result.ok z) :\n    absG z", "Result.ok z ∧ CanonG z ∧\n    absG z")
        .replace(
            "⟨u, eu, _, ru⟩ := g_scale_add ⟨lo, hi⟩ inactive k ⟨clo, chi⟩ ci ck",
            "⟨u, eu, cu, ru⟩ := g_mul_f_add ⟨lo, hi⟩ k inactive ⟨clo, chi⟩ ck ci\n  refine ⟨u,?_,cu,?_⟩",
        )
        .replace("eu, bind_ok] at run\n  rw [Result.ok.injEq] at run\n  subst z", "eu, bind_ok]")
    )
    assert "subst z" not in claim and "∃ z, batch_parts" in claim
    yield "ReplayFirst", module("ReplayColumns", claim, "batch_parts_value")

    decode = (
        "open alloc.vec\n"
        + part("BadWord", "def clear31", "#print axioms")
        + part("DecodeBody", "def enumChunks", "#print axioms")
        + part("DecodeLoop", "theorem vec_step", "#print axioms")
        + part("DecodeData", "theorem decode_data", "#print axioms")
        + part("Reserve", "def reserveF", "#print axioms")
        + part("DecodeSlice", "def noWrapCount", "#print axioms")
    )
    yield "ReplayDecode", module("ReplayColumns", decode, "decode_data decode_reserved")

    window = (
        part("ScanOffsets", "theorem semantic_size", "theorem nodes_start")
        + part("SemanticWindow", "theorem semantic_start", "theorem tail_record")
        + part("PaddingWord", "theorem padding_tail", "def zeroPad")
        + part("WireAssemblyPart1", "private theorem slice_index_range_u8_ok", "theorem usize_range_next_lt_w")
            .replace("private theorem", "theorem")
    )
    yield (
        "ReplayWindow",
        module(
            "ReplayColumns HidingElimRefine",
            window.replace("INACTIVE_BYTES,OOD", "INACTIVE_BYTES,G_BYTES,OOD"),
            "semantic_size row27_start openings_start",
        ),
    )

    tags = (
        part("LibraryLaws", "theorem equal_bytes", "theorem slice_eq")
        + part("TaggedShape", "def tagged", "theorem shape_tagged")
        + part("TaggedShape", "theorem tagged_limits", "theorem wrapping_product")
        + part("TaggedShape", "theorem emitted_shape", "#print axioms")
        + part("TaggedParse", "def tagHeader", "#print axioms")
            .replace("  expandBranches\n  simp only [erase_tuple,erase_uncurry,size]", "  simp only [Aeneas.Std.uncurry,size]")
        + part("StdSemantics", "theorem chunk_rows", "variable {T F U")
    )
    yield "ReplayTags", module("ReplayColumns", tags, "emitted_shape parse_tagged chunk_rows")

    # 9. ReplayWideLoops & ReplayWide
    wider = (
        "open V2.Prover8.Term (Multiplier built build_multiplier prepared_mul_add)\n"
        + part("WideScan", "abbrev Coeffs27", "theorem wide_body")
        + part("Order", "abbrev predIx", "def Increasing")
        + part("PrepHorner", "def wideCoeff", "#print axioms")
        + part("WideGuard", "def twice", "theorem wide_invalid")
        + part("SemanticRunningRefine", "theorem wide_round_loop0_values", "theorem restore_sem_eval_eq")
    )
    yield "ReplayWideLoops", module("ReplayDecode", wider, "horner_wide wide_round_loop0_values wide_round_loop1_refines")

    spec = part("SemanticRunningRefine", "theorem restore_sem_eval_eq", "/-! ### 3.")
    spec = (
        spec[:spec.index("    (running alpha out")]
        + """    (running alpha : Quintic) (cr : CanonF running) (ca : CanonF alpha)
    (hok_words : wordsOK (bytes b.val) 540) :
    ∃ out, wide_round_f5 b running alpha = Result.ok (.Ok out) ∧ CanonF out ∧
    absF out = (IOP.Sequential.restore (sem (bytes b.val)) (absF running)).val.eval (absF alpha) := by
"""
        + spec[spec.index("  have hok :"):]
    )
    spec = (
        spec[:spec.index("  rw [hrun_eq,")]
        + "  refine ⟨acc3, hrun_eq, cacc3, ?_⟩\n"
        + spec[spec.index("  rw [vacc3,"):]
    )
    spec = "open V2.Prover8.Term (build_multiplier prepared_mul_add)\n" + spec
    yield "ReplayWide", module("ReplayWideLoops", spec, "restore_sem_eval_eq wide_round_f5_refines")

    # 10. ReplayTagRow: universal in `{H} inst hash O (hO : DigestSpec inst hash O)`!
    if funs_path is None:
        return
    funs_body = part("AspisV2Prover/Funs", "def f5w24_verify.read_row\n", "          if row < 16#u8")
    funs_body = indent(dedent(funs_body[funs_body.index("          let hdr :="):]), "  ")
    funs_body = funs_body.replace("aspis_coredigestDigest32Inst.digest_into hash", "inst.digest_into hash")
    tag_src = (
        part("Header", "theorem row_byte", "theorem header_bytes")
        + part("Header", "theorem advance_bytes", "#print axioms")
        + "def suffix (d : Block) (i : UInt8) := octets (value d) ++ [i]\n"
        + "def rowFrame (r : U8) (b : Bytes) := [0,(160+r.val).toUInt8] ++ b\n"
        + part("TaggedHash", "abbrev Hdr", "#print axioms")
        + part("TagCalls", "def taggedKey", "def tagKeys")
        + """
def tagRun {H α : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (row : U8) (size : Usize) (v1 : Slice U8)
    (state : Block) (finish : Block → Quintic → Result α) : Result α := do
"""
        + funs_body
        + """  finish state1 sample

theorem tag_calls {H α : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (r : U8) (state : Block) (v : Slice U8)
    (size : Usize) (len : v.val.length = 5 + size.val)
    (finish : Block → Quintic → Result α) :
    let d := O (taggedKey r state v)
    ∃ t, CanonF t ∧ absF t = RO.reduce sampleBasis (value (O (suffix d 1))) ∧
      tagRun inst hash r size v state finish = finish (O (suffix d 2)) t := by
"""
        + (
            part("TagCalls", "  intro d\n", "#print axioms")
            .replace("ordinary_reduce (H ", "ordinary_sample_f_refines (O ")
            .replace("  intro n", "  have digest := hO.2")
            .replace("tagHash,", "tagRun,")
            .replace("local_ok,ask_view,Dialogue.read,", "bind_ok,Aeneas.Std.uncurry,digest,")
            .replace("ez1,hz1,Option.map_map,Function.comp_def,tagKeys,List.cons_append,List.nil_append]", "ez1,hz1]")
        )
    )
    row_src = (
        part("RowRead", "def rowEnd", "theorem row_rejected")
        .replace("(s : SolanaDigest)", "{H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)")
        .replace(" (n : ℕ) :", " :")
        .replace("(Observed.read_row r b i s state old).view n", "read_row inst r b i hash state old")
        .replace(
            "(tagHash r (tagged r).2 v state s (rowTail r (rowEnd r i) data old)).view n",
            "tagRun inst hash r (tagged r).2 v state (rowTail r (rowEnd r i) data old)",
        )
        .replace("unfold Observed.read_row", "unfold read_row")
        .replace("local_ok,Aeneas.Std.lift", "tagRun,rowTail,bind_ok,Aeneas.Std.lift,Aeneas.Std.uncurry")
    )
    row_src = (
        part("TaggedFrame", "def rowRecord", "def rowFrame")
        + part("RowTail", "abbrev RowResult", "def tailValue")
            .replace("Plan RowResult", "Result RowResult")
            .replace("pure (", "Result.ok (")
        + row_src.replace("    rfl\n", "    all_goals rfl\n")
        + part("RowOffset", "theorem offset_step", "#print axioms")
    )
    pub_src = (
        "open alloc.vec\n"
        + part("PublicKey", "def publicParts", "theorem root_prefix")
            .replace(": Parts", ": Slice (Slice U8)")
            .replace("Pin3Wire.pin3Header", "V2.Sound.RO.Exchange.Strict.Sequential.domainHeader")
            .replace(
                "  have eq :",
                """  have domain_header :
      bytes r1_wire.DOMAIN.val ++ bytes DOMAIN_TAG.val ++ [0] ++ le32 2037 =
        bytes r1_wire.DOMAIN.val ++ bytes DOMAIN_TAG.val ++ [0] ++ le32 2037 := rfl
  have eq :""",
            )
            .replace("V2.Sound.RO.Exchange.Strict.Sequential.domainHeader", "bytes r1_wire.DOMAIN.val ++ bytes DOMAIN_TAG.val ++ [0] ++ le32 2037")
    )
    yield (
        "ReplayTagRow",
        module(
            "ReplayTags ReplayWindow TranscriptAndOodRefine",
            tag_src + row_src + pub_src,
            "tag_calls row_view fetch_record public_key",
        ),
    )


ORDER = [
    "ReplayRead",
    "ReplayInject",
    "ReplayParse",
    "ReplayGeo",
    "ReplayDots",
    "ReplayLane",
    "ReplayExt",
    "ReplayJoint",
    "ReplayInner",
    "ReplayLine",
    "ReplayColumns",
    "ReplayFirst",
    "ReplayDecode",
    "ReplayWindow",
    "ReplayTags",
    "ReplayWideLoops",
    "ReplayWide",
    "ReplayTagRow",
]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    ap.add_argument("funs", type=Path)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    emitted = []
    for name, src in generate(args.funs):
        emitted.append(name)
        p = args.out / f"{name}.lean"
        if args.check:
            if p.read_text() != src:
                raise ValueError(f"mismatch: {name}")
        else:
            p.write_text(src)
    assert emitted == ORDER, f"{emitted} != {ORDER}"
    print("STAGED:", " ".join(emitted))


if __name__ == "__main__":
    main()
