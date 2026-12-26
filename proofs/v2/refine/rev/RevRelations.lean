import rev.RevPrep
import CheckedGeometry
import LineSumsRefine
import TwoFolds

/-!
# Stage 2 reverse refinement (`Relations`)

Proves the reverse direction for Stage 2 of `verify_unobserved_with_slices`:
1. `checked_geometry_f5_rev`: given `hints (bytes b.val) lines` (from `NodesOrd.geometry`),
   `checked_geometry_f5` succeeds with `Result.ok (.Ok geo)` and satisfies `GeoValues`.
2. `relations_rev_core`: chains `checked_geometry_f5_rev`, `powers_f_refines`, `projected_f5_refines`,
   `joint_base_g_refines`, `line_sums_half_g_refines`, `cubic`, `absG_injective` (via `AcceptOrd.check`),
   and `finish_fold` twice to construct `Relations b p g1 msg claim rhs geo cert w root` and
   `RelationsRevSpec`.
3. Specializes cleanly to both the concrete `(v2Geometry, v2Layout, fillScaled)` case (`relations_rev_v2`)
   and the general `(D, layout)` case under `GeometryLineMatch D` + `LayoutOpeningMatch layout`
   (`relations_rev_general`).
-/

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Refine V2.Refine.OnlineProof
open AspisV2.aspis_r1_cost_probe aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF

/-! ### 1. Reverse refinement of `checked_geometry_f5` -/

private theorem geometry_step_rev (queries : Keys) (lines : Fin 21 → Line₁)
    (ids : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val)
    (x : Bytes) (hhints : hints x lines)
    (row : Slice U8) (xs : List (Slice U8)) (rem : Slice U8)
    (idx : Usize) (hi : idx.val < 21)
    (inverses : alloc.vec.Vec InvRow) (line_z : alloc.vec.Vec M31)
    (hilen : inverses.val.length = idx.val) (hzlen : line_z.val.length = idx.val)
    (rlen : row.val.length = 20) (rbytes : bytes row.val = slice x (64952 + 20 * idx.val) 20) :
    ∃ (invRow : InvRow) (lz : M31) (inv1 : alloc.vec.Vec InvRow) (lz1 : alloc.vec.Vec M31),
      checked_geometry_f5_loop.body queries (enumChunks (row :: xs) rem idx) inverses line_z =
        Result.ok (ControlFlow.cont (enumChunks xs rem (Usize.wrapping_add idx 1#usize), inv1, lz1)) ∧
      inv1.val = inverses.val ++ [invRow] ∧ lz1.val = line_z.val ++ [lz] ∧
      RowGeoOK x lines ⟨idx.val, hi⟩ invRow lz := by
  let j : Fin 21 := ⟨idx.val, hi⟩
  have hq : Array.index_usize queries idx = Result.ok (at21 queries j) := by
    have e : idx.val < queries.val.length := by rw [queries.property]; exact hi
    simp [Array.index_usize, at21, List.getElem?_eq_getElem e, j]
  have h2 : 2097156 < UScalar.size .Usize := by
    simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 2097156#usize
  let u : Usize := UScalar.cast .Usize (at21 queries j)
  have hu_val : u.val = (Exchange.line (lines j)).val := by
    have h1 : (at21 queries j).val < 2097152 := by rw [ids j]; exact (Exchange.line _).isLt
    have hc : u.val = (at21 queries j).val % UScalar.size .Usize := by
      change (BitVec.setWidth UScalarTy.Usize.numBits (at21 queries j).bv).toNat = _
      rw [BitVec.toNat_setWidth, UScalar.size_def]; rfl
    rw [hc, Nat.mod_eq_of_lt (by omega), ids j]
  have hu_lt : u.val < 2097152 := by rw [hu_val]; exact (Exchange.line (lines j)).isLt
  have hf0 : aspis_core.r0.domain.FibreIndex.new u = Result.ok (.Ok u) := fibre_index_new_ok u hu_lt
  obtain ⟨p1, ep1, cpx, cpy, vp1⟩ := fibre_point_refines u hu_lt
  obtain ⟨qi, eqi, vqi⟩ := usize_div_ok u 4#usize (by decide)
  have vqi' : qi.val = (lines j).1.val := by
    rw [vqi, hu_val, UScalar.ofNatCore_val_eq, folded_index]
  let i1 := Usize.wrapping_mul qi 4#usize
  have vi1 : i1.val = (Exchange.line ((lines j).1, 0)).val := by
    have hlt : qi.val * 4 < UScalar.size .Usize := by
      have := (lines j).1.isLt; change (lines j).1.val < 524288 at this; omega
    have hmul : i1.val = qi.val * 4 := by
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt hlt]
    rw [hmul, vqi']; change (lines j).1.val * 4 = 0 + 4 * (lines j).1.val; omega
  have hi1_lt : i1.val < 2097152 := by rw [vi1]; exact (Exchange.line _).isLt
  have hf1 : aspis_core.r0.domain.FibreIndex.new i1 = Result.ok (.Ok i1) := fibre_index_new_ok i1 hi1_lt
  obtain ⟨lx, elx, clx, vlx⟩ := line_node_refines i1 ((lines j).1, 0) vi1
  let i3 := Usize.wrapping_add i1 3#usize
  have vi3 : i3.val = (Exchange.line ((lines j).1, 3)).val := by
    have hlt : i1.val + 3 < UScalar.size .Usize := by omega
    have hadd : i3.val = i1.val + 3 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt hlt]
    rw [hadd, vi1]; change (0 + 4 * (lines j).1.val) + 3 = 3 + 4 * (lines j).1.val; omega
  have hi3_lt : i3.val < 2097152 := by rw [vi3]; exact (Exchange.line _).isLt
  have hf2 : aspis_core.r0.domain.FibreIndex.new i3 = Result.ok (.Ok i3) := fibre_index_new_ok i3 hi3_lt
  obtain ⟨ly, ely, cly, vly⟩ := line_node_refines i3 ((lines j).1, 3) vi3
  obtain ⟨m0, m1, lz, em0, em1, elz, clz, vlz⟩ := folded_node lx clx
  obtain ⟨s0, es0, ls0, bs0⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 0#usize 4#usize rfl (by decide)
  obtain ⟨s1, es1, ls1, bs1⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 4#usize 8#usize rfl (by decide)
  obtain ⟨s2, es2, ls2, bs2⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 8#usize 12#usize rfl (by decide)
  obtain ⟨s3, es3, ls3, bs3⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 12#usize 16#usize rfl (by decide)
  obtain ⟨s4, es4, ls4, bs4⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 16#usize 20#usize rfl (by decide)
  have d0 : absM31 p1.x = divisor (lines j) 0 := by
    simpa [divisor, hu_val] using congrArg Prod.fst vp1
  have d1 : absM31 p1.y = divisor (lines j) 1 := by
    simpa [divisor, hu_val] using congrArg Prod.snd vp1
  have d2 : absM31 lx = divisor (lines j) 2 := by simpa [divisor] using vlx
  have d3 : absM31 ly = divisor (lines j) 3 := by simpa [divisor] using vly
  have d4 : absM31 lz = divisor (lines j) 4 := by simpa [divisor, vlx] using vlz
  have cell0 : CellAt x (lines j) j 0 p1.x s0 := ⟨cpx, d0, by simpa using bs0, ls0⟩
  have cell1 : CellAt x (lines j) j 1 p1.y s1 := ⟨cpy, d1, by simpa using bs1, ls1⟩
  have cell2 : CellAt x (lines j) j 2 lx s2 := ⟨clx, d2, by simpa using bs2, ls2⟩
  have cell3 : CellAt x (lines j) j 3 ly s3 := ⟨cly, d3, by simpa using bs3, ls3⟩
  have cell4 : CellAt x (lines j) j 4 lz s4 := ⟨clz, d4, by simpa using bs4, ls4⟩
  obtain ⟨v0, ev0⟩ := (cell_check cell0).mpr (hhints j 0)
  obtain ⟨v1, ev1⟩ := (cell_check cell1).mpr (hhints j 1)
  obtain ⟨v2, ev2⟩ := (cell_check cell2).mpr (hhints j 2)
  obtain ⟨v3, ev3⟩ := (cell_check cell3).mpr (hhints j 3)
  obtain ⟨v4, ev4⟩ := (cell_check cell4).mpr (hhints j 4)
  have hmax : 21 < U32.max := by simp [U32.max, U32.numBits]
  obtain ⟨inv1, einv1, vinv1⟩ := vec_push_ok inverses (Array.make 5#usize [v0, v1, v2, v3, v4]) (by omega)
  obtain ⟨lz1, elz1, vlz1⟩ := vec_push_ok line_z lz (by omega)
  have next_it :
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorChunksExact U8) (enumChunks (row :: xs) rem idx) =
      Result.ok (some (idx, row), enumChunks xs rem (Usize.wrapping_add idx 1#usize)) := by
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, enumChunks,
      core.slice.iter.IteratorChunksExact.next, bind_ok,
      usize_add_result idx 1#usize (Usize.wrapping_add idx 1#usize)
        (next_val idx 21#usize hi).symm]
    rfl
  have hbody : checked_geometry_f5_loop.body queries (enumChunks (row :: xs) rem idx) inverses line_z =
      Result.ok (ControlFlow.cont (enumChunks xs rem (Usize.wrapping_add idx 1#usize), inv1, lz1)) := by
    simp only [checked_geometry_f5_loop.body, next_it, Aeneas.Std.uncurry, bind_ok, hq, bind_lift,
      show UScalar.cast .Usize (at21 queries j) = u from rfl,
      hf0, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      ep1, eqi, show Usize.wrapping_mul qi 4#usize = i1 from rfl,
      hf1, elx, show Usize.wrapping_add i1 3#usize = i3 from rfl, hf2, ely, em0, em1, elz,
      es0, show checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call () (p1.x, s0) = hintCall p1.x s0 from rfl, ev0,
      es1, show checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call () (p1.y, s1) = hintCall p1.y s1 from rfl, ev1,
      es2, show checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call () (lx, s2) = hintCall lx s2 from rfl, ev2,
      es3, show checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call () (ly, s3) = hintCall ly s3 from rfl, ev3,
      es4, show checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call () (lz, s4) = hintCall lz s4 from rfl, ev4,
      einv1, elz1]
  obtain ⟨invRow, lz', inv1', lz1', hcont, vinv1', vlz1', hrok⟩ :=
    geometry_step queries lines ids x row xs rem idx hi inverses line_z hilen hzlen rlen rbytes
      hbody (by intro e h; cases h)
  cases hcont
  exact ⟨invRow, lz', inv1, lz1, hbody, vinv1', vlz1', hrok⟩

private theorem geometry_loop_rev (queries : Keys) (lines : Fin 21 → Line₁)
    (ids : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val)
    (x : Bytes) (hhints : hints x lines)
    (xs : List (Slice U8)) (rem : Slice U8)
    (idx : Usize) (inverses : alloc.vec.Vec InvRow) (line_z : alloc.vec.Vec M31)
    (hsum : idx.val + xs.length = 21)
    (hilen : inverses.val.length = idx.val) (hzlen : line_z.val.length = idx.val)
    (hrows : ∀ k (c : Slice U8), xs[k]? = some c →
      c.val.length = 20 ∧ bytes c.val = slice x (64952 + 20 * (idx.val + k)) 20)
    (hprev : ∀ j : Fin 21, j.val < idx.val → ∃ invRow lz,
      inverses.val[j.val]? = some invRow ∧ line_z.val[j.val]? = some lz ∧
      RowGeoOK x lines j invRow lz) :
    ∃ geo, checked_geometry_f5_loop (enumChunks xs rem idx) queries inverses line_z =
      Result.ok (.Ok geo) ∧ GeoValues x lines geo := by
  induction xs generalizing idx inverses line_z with
  | nil =>
    have h21 : idx.val = 21 := by simpa using hsum
    have stop : checked_geometry_f5_loop.body queries (enumChunks [] rem idx) inverses line_z =
        Result.ok (ControlFlow.done (.Ok { inverses, line_z })) := by
      simp [checked_geometry_f5_loop.body, enumChunks,
        core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorChunksExact.next, Aeneas.Std.uncurry]
    refine ⟨{ inverses, line_z }, ?_, hilen.trans h21, hzlen.trans h21, fun j => hprev j (by omega)⟩
    unfold checked_geometry_f5_loop; rw [loop]; simp only [stop, bind_ok]
  | cons row xs ih =>
    simp only [List.length_cons] at hsum
    have hi : idx.val < 21 := by omega
    have hrow0 := hrows 0 row rfl
    simp only [Nat.add_zero] at hrow0
    obtain ⟨invRow, lz, inv1, lz1, hbody, vinv1, vlz1, hrok⟩ :=
      geometry_step_rev queries lines ids x hhints row xs rem idx hi inverses line_z
        hilen hzlen hrow0.1 hrow0.2
    have hnext : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 := next_val idx 21#usize hi
    obtain ⟨geo, hrun, hgv⟩ := ih (Usize.wrapping_add idx 1#usize) inv1 lz1 (by omega)
      (by simp [vinv1, hilen, hnext]) (by simp [vlz1, hzlen, hnext])
      (fun k c hc => by
        have hk := hrows (k + 1) c hc
        rw [hnext, show idx.val + 1 + k = idx.val + (k + 1) by omega]; exact hk)
      (fun j hj => by
        rw [hnext] at hj
        by_cases hlt : j.val < idx.val
        · obtain ⟨ir, z', hir, hz', hok⟩ := hprev j hlt
          exact ⟨ir, z', by rw [vinv1, List.getElem?_append_left (by omega)]; exact hir,
            by rw [vlz1, List.getElem?_append_left (by omega)]; exact hz', hok⟩
        · have hjeq : j.val = idx.val := by omega
          have hj' : j = ⟨idx.val, hi⟩ := Fin.ext hjeq
          subst hj'
          exact ⟨invRow, lz, by rw [vinv1, List.getElem?_append_right (by omega), hilen, Nat.sub_self]; rfl,
            by rw [vlz1, List.getElem?_append_right (by omega), hzlen, Nat.sub_self]; rfl, hrok⟩)
    refine ⟨geo, ?_, hgv⟩
    unfold checked_geometry_f5_loop; rw [loop]; simp only [hbody, bind_ok]; exact hrun

/-- Reverse refinement for `checked_geometry_f5`: `hints (bytes b.val) lines` suffices for
`checked_geometry_f5` to return `Result.ok (.Ok geo)` with `GeoValues (bytes b.val) lines geo`. -/
theorem checked_geometry_f5_rev {b : Slice U8} {queries : Keys} {lines : Fin 21 → Line₁}
    {hintsSlice : Slice U8}
    (len : b.val.length = 65372)
    (ids : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val)
    (hhints : hints (bytes b.val) lines)
    (hslice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      b { start := 64952#usize } = Result.ok hintsSlice) :
    ∃ geo, checked_geometry_f5 queries hintsSlice = Result.ok (.Ok geo) ∧
      GeoValues (bytes b.val) lines geo := by
  obtain ⟨hs, ehs, vhs⟩ := padding_tail b 64952#usize (by simp [len])
  rw [hslice, Result.ok.injEq] at ehs
  subst hs
  have hlen : hintsSlice.val.length = 420 := by rw [vhs, List.length_drop, len]; decide
  obtain ⟨xs, rem, hce, hcard, hpart⟩ := chunk_list hintsSlice 20#usize (by decide) 21 (by simp [hlen])
  have hne : (Slice.len hintsSlice != 420#usize) = false := by
    have heq : Slice.len hintsSlice = 420#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hlen])
    simp [heq]
  obtain ⟨geo, hloop, hgv⟩ := geometry_loop_rev queries lines ids (bytes b.val) hhints xs rem 0#usize
    (alloc.vec.Vec.with_capacity (Array M31 5#usize) QUERIES)
    (alloc.vec.Vec.with_capacity M31 QUERIES)
    (by simp [hcard]) (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
    (fun k c hc => by
      obtain ⟨clen, cbytes⟩ := hpart k c hc
      refine ⟨clen, ?_⟩
      rw [cbytes, vhs, bytes, List.map_drop, ← bytes]
      simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, slice, List.drop_drop, Nat.mul_comm 20 k])
    (by intro j hj; simp at hj)
  refine ⟨geo, ?_, hgv⟩
  simp only [checked_geometry_f5, geometry_bytes_val, bind_ok, hne, Bool.false_eq_true, ↓reduceIte,
    hce, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact hloop

/-! ### 2. Stage 2 postcondition and unified reverse theorem (`Relations`) -/

/-- Complete postcondition of Stage 2 (`Relations`) consumed by Stages 3 (`RevFinal`) and
4 (`RevMerkle`). -/
structure RelationsRevSpec {Q : ℕ} (D : Geometry M F G) (T : Messages M F G)
    (t : Exchange.Trace) {l : List (Fin Q)} (log : Run.Recorded t bF l)
    (success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome)
    (leaves : Leaves Bytes) (b : Slice U8) (p : PreparedF5W24) (g1 : BatchValues)
    (msg : Slice U8) (claim rhs : Decic) (geo : QueryGeometryF5) (cert : Slice U8)
    (w : Weights) (root : Block) : Prop where
  rel : Relations b p g1 msg claim rhs geo cert w root
  claim_canon : CanonG claim
  claim_val : let r := Online.attempt bF D (v2Packing D) t log success leaves
    absG claim = secondOut D m T r.w
  rhs_canon : CanonG rhs
  rhs_val : let r := Online.attempt bF D (v2Packing D) t log success leaves
    let ord := OnlineV2.ordOf t log (r.w .queries)
    absG rhs = queryClaimOrd D m T r.w ord
  geo_vals : let r := Online.attempt bF D (v2Packing D) t log success leaves
    let ord := OnlineV2.ordOf t log (r.w .queries)
    GeoValues (bytes b.val) (indexOrd D m r.w ord) geo
  w_spec : ∀ j < 21, ∃ wj, w.val[j]? = some wj ∧ CanonF wj ∧ absF wj = (absF p.rho) ^ j
  msg_len : msg.val.length = 2560
  msg_bytes : bytes msg.val = slice (bytes b.val) 10392 2560
  cert_len : cert.val.length = 480
  cert_bytes : bytes cert.val = slice (bytes b.val) 64472 480
  root_bytes : bytes root.val = slice (bytes b.val) 10120 32

private theorem residualOrd_eval_eq (D : Geometry M F G) (w : Coins D m)
    (ord : Fin 21 ≃ ↥(w .queries : Sample).val) (v : Line₁ → G) :
    (residualOrd D m w ord v).eval (rho D m w) =
      ∑ i : Fin 21, (rho D m w) ^ i.val * v (indexOrd D m w ord i) := by
  unfold residualOrd
  rw [Polynomial.ofFn_eq_sum_monomial, ← Polynomial.coe_evalRingHom, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]

private theorem openingWord_eq_model_word_gen {D : Geometry M F G} {layout : Layout M F G Bytes}
    {a : Packet D} {x : Bytes} {lines : Fin 21 → Line₁}
    (hb : D.b = algebraMap M F) (hlay : LayoutOpeningMatch layout)
    (hlen : x.length = 65372) (hleaves : LeavesAt x lines a.leaves)
    (i : Fin 21) (l : Lane) (col : Col) :
    openingWord (slice x 12952 19488) i l col =
      IOP.word D (Sequential.messages D layout a) (lines i, l) col := by
  have hl := hleaves i
  have hfirst : a.leaves.first (lines i) =
      [0x10, 0x71] ++ slice x (12952 + 928 * i.val) 512 ++ slice x (12952 + 928 * i.val + 672) 32 := by
    have h := congrArg Prod.fst hl; simpa [openingsAt] using h.symm
  have hsecond : a.leaves.second (lines i) =
      [0x10, 0xf1] ++ slice x (12952 + 928 * i.val + 512) 160 ++ slice x (12952 + 928 * i.val + 704) 32 := by
    have h := congrArg (fun p => p.2.1) hl; simpa [openingsAt] using h.symm
  have hlen512 : (slice x (12952 + 928 * i.val) 512).length = 512 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hlen160 : (slice x (12952 + 928 * i.val + 512) 160).length = 160 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  unfold openingWord IOP.word
  by_cases h27 : col.val < 27
  · simp only [h27, ↓reduceDIte, Sequential.messages, hb, hlay.c1_base, hfirst]
    have h2 : Payload.word ([0x10, 0x71] ++ slice x (12952 + 928 * i.val) 512 ++
        slice x (12952 + 928 * i.val + 672) 32) (2 + 128 * l.val + 4 * col.val) =
      Payload.word (slice x (12952 + 928 * i.val) 512 ++
        slice x (12952 + 928 * i.val + 672) 32) (128 * l.val + 4 * col.val) := by
      have hdrop : ∀ (bs : Bytes) (k : ℕ), Payload.word ([0x10, 0x71] ++ bs) (2 + k) = Payload.word bs k := by
        intro bs k
        have hg : ∀ n, (([0x10, 0x71] : Bytes) ++ bs)[2 + n]? = bs[n]? := fun n => by
          rw [show 2 + n = n + 2 by omega]; rfl
        simp only [Payload.word, show 2 + k + 1 = 2 + (k + 1) by omega,
          show 2 + k + 2 = 2 + (k + 2) by omega, show 2 + k + 3 = 2 + (k + 3) by omega, hg]
      simpa only [List.append_assoc, Nat.add_assoc] using hdrop _ (128 * l.val + 4 * col.val)
    rw [h2, payload_word_append_left _ _ _ (by rw [hlen512]; omega),
      slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
    simp only [↓reduceIte]
    rw [show 12952 + (928 * i.val + 128 * l.val + 4 * col.val) =
      12952 + 928 * i.val + (128 * l.val + 4 * col.val) by omega]
  · by_cases h29 : col.val < 29
    · simp only [h27, h29, ↓reduceDIte, Sequential.messages, hlay.c2_eq, hsecond]
      have hdrop2 : ([0x10, 0xf1] ++ slice x (12952 + 928 * i.val + 512) 160 ++
          slice x (12952 + 928 * i.val + 704) 32).drop (2 + 40 * l.val + 20 * (col.val - 27)) =
        (slice x (12952 + 928 * i.val + 512) 160 ++
          slice x (12952 + 928 * i.val + 704) 32).drop (40 * l.val + 20 * (col.val - 27)) := by
        rw [show 2 + 40 * l.val + 20 * (col.val - 27) = 2 + (40 * l.val + 20 * (col.val - 27)) by omega,
          ← List.drop_drop]; rfl
      rw [hdrop2, readF_drop_eq_readExtAt, readExtAt_append_left _ _ _ (by rw [hlen160]; omega)]
      by_cases h27eq : col.val = 27
      · simp only [h27eq, ↓reduceIte]
        unfold readExtAt
        rw [slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
        congr 1 <;> congr 1 <;> congr 1 <;> omega
      · have h28 : col.val = 28 := by omega
        simp only [h28, ↓reduceIte]
        unfold readExtAt
        rw [slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
        congr 1 <;> congr 1 <;> congr 1 <;> omega
    · have h29eq : col.val = 29 := by omega
      simp only [h27, h29, ↓reduceDIte, ↓reduceIte, Sequential.messages, hlay.c1_mask, hfirst]
      have hdrop2 : ([0x10, 0x71] ++ slice x (12952 + 928 * i.val) 512 ++
          slice x (12952 + 928 * i.val + 672) 32).drop (2 + 128 * l.val + 108) =
        (slice x (12952 + 928 * i.val) 512 ++
          slice x (12952 + 928 * i.val + 672) 32).drop (128 * l.val + 108) := by
        rw [show 2 + 128 * l.val + 108 = 2 + (128 * l.val + 108) by omega, ← List.drop_drop]; rfl
      rw [hdrop2, readF_drop_eq_readExtAt, readExtAt_append_left _ _ _ (by rw [hlen512]; omega)]
      unfold readExtAt
      rw [slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
      congr 1 <;> congr 1 <;> congr 1 <;> omega

private theorem try_from_copy_32_rel (s : Slice U8) (hlen : s.val.length = 32) :
    ∃ a : Block,
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s = Result.ok (.Ok a) ∧
      bytes a.val = bytes s.val := by
  have hl : s.length = (32#usize).val := by simpa [Slice.length] using hlen
  refine ⟨Array.from s.val hl, ?_, by simp⟩
  unfold core.array.TryFromArrayCopySlice.try_from
  rw [dite_eq_left hl]

private theorem openingsAt_swapMagic_rev (x : Bytes) (k : Fin 21) :
    openingsAt (Pin3Wire.swapMagic x) k = openingsAt x k := by
  unfold openingsAt
  dsimp only
  rw [Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega)]

private theorem payload_word_swapMagic_rev (x : Bytes) (off : ℕ) (ho : 7 ≤ off) :
    Payload.word (Pin3Wire.swapMagic x) off = Payload.word x off := by
  unfold Payload.word
  have hg (n : ℕ) (hn : 7 ≤ n) : (Pin3Wire.swapMagic x)[n]? = x[n]? := by
    have := congrArg List.head? (Pin3Wire.swapMagic_drop_ge7 x n hn)
    simpa [List.head?_drop] using this
  rw [hg off (by omega), hg (off + 1) (by omega), hg (off + 2) (by omega), hg (off + 3) (by omega)]

private theorem hints_swapMagic_rev {x : Bytes} {lines : Fin 21 → Line₁}
    (h : hints (Pin3Wire.swapMagic x) lines) : hints x lines := by
  intro k f
  have hk := h k f
  unfold hint at hk ⊢
  rwa [payload_word_swapMagic_rev x _ (by omega)] at hk

/-- Core Stage 2 reverse theorem, unified over any model table `T` whose `U`, `Vchan`, `V`,
`first`, `second` match the unscaled wire formulas (covers both `(v2Geometry, v2Layout, fillScaled)`
and general `(D, layout, c.messages)` under `GeometryLineMatch`). -/
theorem relations_rev_core {Q : ℕ} {D : Geometry M F G} {layout : Layout M F G Bytes}
    (hb : D.b = algebraMap M F) (hEmb : D.e = algebraMap F G) (hlay : LayoutOpeningMatch layout)
    (H : Bytes → Block) {t : Exchange.Trace} {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes} {b : Slice U8} {claims pubBytes : Bytes} {stops : Stops} {z : RO.Digest}
    (ok : parseProof t (script log) (Pin3Wire.swapMagic (bytes b.val)) claims stops pubBytes = some z)
    {p : PreparedF5W24} {g1 : BatchValues}
    (hPrep : PreparedRevSpec D H t log success leaves (bytes b.val) claims stops z p g1)
    {c₁ c₂ v : Layers}
    (hNodes : let r := Online.attempt bF D (v2Packing D) t log success leaves
      NodesOrd D t r (OnlineV2.ordOf t log (r.w .queries)) (Pin3Wire.swapMagic (bytes b.val)) c₁ c₂ v)
    (T : Messages M F G)
    (hInv0 : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      ∀ (u : Line₁) (k : Lane), U D m T r.w k u = circleInvMap u (fun s => Bword D m c.messages r.w (u, s)) k)
    (hInv1 : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      ∀ (j : Line₂) (k : Lane), Vchan D T k j = lineInvMap j (fun s => c.messages.V (j, s)) k)
    (hV_eq : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      ∀ u : Line₁, T.V u = c.messages.V u)
    (hFirst_eq : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      T.first = c.messages.first ∧ T.second = c.messages.second)
    (hCheck : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let ord := OnlineV2.ordOf t log (r.w .queries)
      (residualOrd D m r.w ord (left D m T r.w)).eval (rho D m r.w) = 0) :
    ∃ msg claim rhs geo cert w root,
      RelationsRevSpec D T t log success leaves b p g1 msg claim rhs geo cert w root := by
  let x := bytes b.val
  let r := Online.attempt bF D (v2Packing D) t log success leaves
  let c := Sequential.claim D layout t r
  let ord := OnlineV2.ordOf t log (r.w .queries)
  let lines : Fin 21 → Line₁ := indexOrd D m r.w ord
  dsimp only at hNodes hInv0 hInv1 hV_eq hFirst_eq hCheck
  have hwire : wireChecks x := parseProof_implies_wireChecks ok
  have hlenB : b.val.length = 65372 := by rw [← bytes_length]; exact hwire.1.1
  have hlenX : x.length = 65372 := hwire.1.1
  -- 1. Geometry hints + `checked_geometry_f5`
  obtain ⟨hintsSlice, ehints, _⟩ := padding_tail b 64952#usize (by simp [hlenB])
  obtain ⟨geo, egeo, hgv⟩ := checked_geometry_f5_rev hlenB hPrep.queries_ord
    (hints_swapMagic_rev hNodes.geometry) ehints
  -- 2. `powers_f 21 p.rho`
  obtain ⟨w, ew, hw_spec⟩ := powers_f_refines (N := 21#usize) (by decide) p.rho hPrep.rho_canon
  have hw_c : ∀ i < 21, ∃ wi, w.val[i]? = some wi ∧ CanonF wi := fun i hi => by
    obtain ⟨wi, hwi, cwi, _⟩ := hw_spec i hi; exact ⟨wi, hwi, cwi⟩
  have hrho : rho D m r.w = algebraMap F G (absF p.rho) := by
    change D.e (r.w .residual) = _; rw [hEmb, hPrep.rho_val]
  have hw_eq : ∀ i : Fin 21, algebraMap F G (absF (w.val[i.val]?.getD Quintic.ZERO)) =
      (rho D m r.w) ^ i.val := by
    intro i
    obtain ⟨wi, hwi, _, vwi⟩ := hw_spec i.val i.isLt
    rw [hwi, Option.getD_some, vwi, map_pow, hrho]
  -- 3. `openings` slice `[12952..32440)` and word canonicality
  obtain ⟨openings, eop, hop_len, hop_bytes⟩ :=
    region b 12952#usize 32440#usize 19488 (by decide) (by simp; omega)
  have hop_bytes' : bytes openings.val = slice x 12952 19488 := by simpa [x] using hop_bytes
  have hok_c12 : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val) 672) 672 := by
    intro i
    have h := (hwire.1.2.2 i.val i.isLt).1
    rwa [hop_bytes', slice, slice, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (show 672 ≤ 19488 - 928 * i.val by omega)]
  have hok_fold : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val + 736) 160) 160 := by
    intro i
    have h := (hwire.1.2.2 i.val i.isLt).2
    rwa [hop_bytes', slice, slice, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (show 160 ≤ 19488 - (928 * i.val + 736) by omega), ← Nat.add_assoc]
  -- 4. `projected_f5`
  obtain ⟨proj, eproj, hcirc, hline⟩ := projected_f5_refines x lines w hw_c geo hgv
  have hcircle_c : ∀ k < 4, ∃ ck, proj.circle.val[k]? = some ck ∧
      ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q := by
    intro k hk
    obtain ⟨_, _, _, _, _, r0, r1, r2, r3, _, hr0, _, hr1, _, hr2, _, hr3, _⟩ := hcirc 0 (by decide)
    match k with
    | 0 =>
      refine ⟨r0, hr0, fun i hi => ?_⟩
      obtain ⟨_, c0, _, _, _, r0', _, _, _, _, hr0', hc0, _, _, _, _, _, _, cc0, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr0.symm.trans hr0'); subst e; exact ⟨c0, hc0, cc0⟩
    | 1 =>
      refine ⟨r1, hr1, fun i hi => ?_⟩
      obtain ⟨_, _, c1, _, _, _, r1', _, _, _, _, _, hr1', hc1, _, _, _, _, _, cc1, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr1.symm.trans hr1'); subst e; exact ⟨c1, hc1, cc1⟩
    | 2 =>
      refine ⟨r2, hr2, fun i hi => ?_⟩
      obtain ⟨_, _, _, c2, _, _, _, r2', _, _, _, _, _, _, hr2', hc2, _, _, _, _, cc2, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr2.symm.trans hr2'); subst e; exact ⟨c2, hc2, cc2⟩
    | 3 =>
      refine ⟨r3, hr3, fun i hi => ?_⟩
      obtain ⟨_, _, _, _, c3, _, _, _, r3', _, _, _, _, _, _, _, hr3', hc3, _, _, _, cc3, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr3.symm.trans hr3'); subst e; exact ⟨c3, hc3, cc3⟩
  -- 5. `joint_base_g`
  have hg_c : ∀ j < 30, ∃ gj, g1.val[j]? = some gj ∧ CanonG gj := fun j hj => by
    have hlt : j < g1.val.length := by rw [g1.property]; exact hj
    exact ⟨g1.val[j], List.getElem?_eq_getElem hlt, hPrep.g_canon _ (List.getElem_mem hlt)⟩
  obtain ⟨c0, c1, c2, c3, ejoint, cc0, cc1, cc2, cc3, hjoint_val⟩ :=
    joint_base_g_refines openings g1 proj.circle hop_len hok_c12 hg_c hcircle_c
  let joint : Array Decic 4#usize := Array.make 4#usize [c0, c1, c2, c3]
  -- 6. `line_sums_half_g` (halves 0 and 1) + `cubic` → `line_sums_and_cubic_g`
  obtain ⟨lo, elo, hlo_val⟩ := line_sums_half_g_refines openings p.queries geo w proj.line 0#usize
    x lines hop_len hok_fold hPrep.queries_ord hgv hw_c hline (by decide)
  obtain ⟨hi, ehi, hhi_val⟩ := line_sums_half_g_refines openings p.queries geo w proj.line 1#usize
    x lines hop_len hok_fold hPrep.queries_ord hgv hw_c hline (by decide)
  obtain ⟨d0, d1, halpha_val, cd0, cd1, vd0, vd1⟩ := hPrep.alpha_pair
  have ed0 : Array.index_usize p.alpha 0#usize = Result.ok d0 := by
    simp [Array.index_usize, halpha_val]
  have ed1 : Array.index_usize p.alpha 1#usize = Result.ok d1 := by
    simp [Array.index_usize, halpha_val]
  obtain ⟨lhs1, elhs1, clhs1, vlhs1⟩ := cubic d0 c0 c1 c2 c3 cd0 cc0 cc1 cc2 cc3
  have ⟨clo0, clo1, clo2, clo3, clo4⟩ := half_canonical elo
  have ⟨chi0, chi1, chi2, chi3, chi4⟩ := half_canonical ehi
  obtain ⟨rhs, erhs, crhs, vrhs⟩ := cubic d1 (joinHalf lo hi 0) (joinHalf lo hi 1)
    (joinHalf lo hi 2) (joinHalf lo hi 3) cd1 ⟨clo0, chi0⟩ ⟨clo1, chi1⟩ ⟨clo2, chi2⟩ ⟨clo3, chi3⟩
  let lhs2 : Decic := joinHalf lo hi 4
  have clhs2 : CanonG lhs2 := ⟨clo4, chi4⟩
  -- Prove `absG lhs1 = absG lhs2` (using `hCheck`) and `absG rhs = queryClaimOrd`!
  have hleavesA : LeavesAt x lines (packet D t r).leaves := fun k => by
    have hk := hNodes.bytes k
    rwa [openingsAt_swapMagic_rev] at hk
  have hBword : ∀ (i : Fin 21) (ln : Lane),
      algebraMap F G (openingWord (bytes openings.val) i ln 0) +
      ∑ j : Fin 29, absG (g1.val[j.val + 1]?.getD Decic.ZERO) *
        algebraMap F G (openingWord (bytes openings.val) i ln j.succ) =
      Bword D m c.messages r.w (lines i, ln) := by
    intro i ln
    simp only [Bword, batch, smul_eq_mul, hEmb]
    rw [hop_bytes', openingWord_eq_model_word_gen hb hlay hlenX hleavesA i ln 0]
    apply congrArg (algebraMap F G (IOP.word D c.messages (lines i, ln) 0) + ·)
    apply Finset.sum_congr rfl; intro j _
    obtain ⟨gv, hgv', _, hvg⟩ := hPrep.g_vals j
    rw [hgv', Option.getD_some, ← hvg,
      openingWord_eq_model_word_gen hb hlay hlenX hleavesA i ln j.succ]
    rfl
  have hjoin_val : ∀ k : Fin 5,
      absG (joinHalf lo hi k.val) = ∑ i : Fin 21,
        (rho D m r.w) ^ i.val *
        match k.val with
        | 0 => lineInvMap (lines i).1 (fun ln => c.messages.V ((lines i).1, ln)) 0
        | 1 => lineInvMap (lines i).1 (fun ln => c.messages.V ((lines i).1, ln)) 1
        | 2 => lineInvMap (lines i).1 (fun ln => c.messages.V ((lines i).1, ln)) 2
        | 3 => lineInvMap (lines i).1 (fun ln => c.messages.V ((lines i).1, ln)) 3
        | _ => c.messages.V (lines i) := by
    intro k
    obtain ⟨ql, hql, _, vql⟩ := hlo_val k
    obtain ⟨qh, hqh, _, vqh⟩ := hhi_val k
    rw [joinHalf_absG lo hi k hql hqh, vql, vqh]
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hV : ∀ ln : Lane,
        c.messages.V ((lines i).1, ln) =
          algebraMap F G (foldedHalfF (bytes openings.val) i ln 0) +
          AdjoinRoot.root (quadratic F) * algebraMap F G (foldedHalfF (bytes openings.val) i ln 1) := by
      intro ln
      rw [hop_bytes']
      exact folded_V_eq_pair hlay hlenX hleavesA i ln
    have hwi := hw_eq i
    have hklt := k.isLt
    match hk : k.val with
    | 0 =>
      simp only [lineInvMap, Fin.val_zero, map_mul, map_add, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]; ring
    | 1 =>
      simp only [lineInvMap, Fin.val_one, map_mul, map_add, map_sub, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]
      have hd2 : divisor ((lines i).1, 0) 2 = divisor (lines i) 2 := rfl
      have hd3 : divisor ((lines i).1, 0) 3 = divisor (lines i) 3 := rfl
      rw [hd2, hd3]; ring
    | 2 =>
      simp only [lineInvMap, Fin.val_two, map_mul, map_add, map_sub, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]
      have hd4 : divisor ((lines i).1, 0) 4 = divisor (lines i) 4 := rfl
      rw [hd4]; ring
    | 3 =>
      simp only [lineInvMap, show (3 : Lane).val = 3 by rfl, map_mul, map_sub, hwi,
        hV 0, hV 1, hV 2, hV 3, UScalar.ofNatCore_val_eq]
      have hd2 : divisor ((lines i).1, 0) 2 = divisor (lines i) 2 := rfl
      have hd3 : divisor ((lines i).1, 0) 3 = divisor (lines i) 3 := rfl
      have hd4 : divisor ((lines i).1, 0) 4 = divisor (lines i) 4 := rfl
      rw [hd2, hd3, hd4]; ring
    | 4 =>
      simp only [UScalar.ofNatCore_val_eq]
      have hVi : c.messages.V (lines i) = c.messages.V ((lines i).1, (lines i).2) := rfl
      rw [hVi, hV (lines i).2]; simp only [map_mul, hwi]; ring
    | _ + 5 => omega
  have hc_val : ∀ k : Fin 4,
      absG (([c0, c1, c2, c3] : List Decic)[k.val]?.getD Decic.ZERO) =
        ∑ i : Fin 21, (rho D m r.w) ^ i.val *
          circleInvMap (lines i) (fun ln => Bword D m c.messages r.w (lines i, ln)) k := by
    intro k
    obtain ⟨ck, hck, hvk⟩ := hjoint_val k
    rw [hvk]
    apply Finset.sum_congr rfl; intro i _
    obtain ⟨wi, p0, p1, p2, p3, r0, r1, r2, r3, hwi,
      hr0, hp0, hr1, hp1, hr2, hp2, hr3, hp3, _, _, _, _, vp0, vp1, vp2, vp3⟩ := hcirc i i.isLt
    have hwi' : algebraMap F G (absF wi) = (rho D m r.w) ^ i.val := by
      have := hw_eq i; rwa [hwi, Option.getD_some] at this
    rw [hBword i 0, hBword i 1, hBword i 2, hBword i 3]
    have hklt := k.isLt
    match hk : k.val with
    | 0 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr0); subst er
      simp only [hp0, vp0, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 1 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr1); subst er
      simp only [hp1, vp1, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 2 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr2); subst er
      simp only [hp2, vp2, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 3 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr3); subst er
      simp only [hp3, vp3, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | _ + 4 => omega
  have hlhs_diff : absG lhs1 - absG lhs2 = (residualOrd D m r.w ord (left D m T r.w)).eval (rho D m r.w) := by
    rw [residualOrd_eval_eq, vlhs1]
    have h0 := hc_val 0; have h1 := hc_val 1; have h2 := hc_val 2; have h3 := hc_val 3
    have h4 := hjoin_val 4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h0 h1 h2 h3
    simp only [show (4 : Fin 5).val = 4 by rfl] at h4
    change (absG c0 + absG c1 * absG d0 + absG c2 * absG d0 ^ 2 + absG c3 * absG d0 ^ 3) -
      absG (joinHalf lo hi 4) = _
    rw [h0, h1, h2, h3, h4]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    let α0 : G := r.w .fold₀
    have hv0 : absG d0 = α0 := vd0
    simp only [left, mix, hV_eq, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, add_zero,
      show Fin.succ (0 : Fin 3) = (1 : Lane) from rfl,
      show Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Lane) from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Lane) from rfl]
    change (rho D m r.w) ^ i.val * circleInvMap (lines i) (fun ln => Bword D m c.messages r.w (lines i, ln)) 0 +
      (rho D m r.w) ^ i.val * circleInvMap (lines i) (fun ln => Bword D m c.messages r.w (lines i, ln)) 1 * absG d0 +
      (rho D m r.w) ^ i.val * circleInvMap (lines i) (fun ln => Bword D m c.messages r.w (lines i, ln)) 2 * absG d0 ^ 2 +
      (rho D m r.w) ^ i.val * circleInvMap (lines i) (fun ln => Bword D m c.messages r.w (lines i, ln)) 3 * absG d0 ^ 3 -
      (rho D m r.w) ^ i.val * c.messages.V (lines i) =
      (rho D m r.w) ^ i.val * (
        (α0 ^ 0 * U D m T r.w 0 (lines i) +
        (α0 ^ 1 * U D m T r.w 1 (lines i) +
        (α0 ^ 2 * U D m T r.w 2 (lines i) +
        α0 ^ 3 * U D m T r.w 3 (lines i)))) -
        c.messages.V (lines i))
    rw [hv0, hInv0 (lines i) 0, hInv0 (lines i) 1, hInv0 (lines i) 2, hInv0 (lines i) 3]
    ring
  have hlhs_eq : lhs1 = lhs2 := by
    apply absG_injective clhs1 clhs2
    have hzero : absG lhs1 - absG lhs2 = 0 := hlhs_diff.trans hCheck
    exact sub_eq_zero.mp hzero
  have hrhs_eq : absG rhs = queryClaimOrd D m T r.w ord := by
    simp only [queryClaimOrd, residualOrd_eval_eq]
    rw [vrhs]
    have h0 := hjoin_val 0; have h1 := hjoin_val 1; have h2 := hjoin_val 2; have h3 := hjoin_val 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl] at h0 h1 h2 h3
    change absG (joinHalf lo hi 0) + absG (joinHalf lo hi 1) * absG d1 +
      absG (joinHalf lo hi 2) * absG d1 ^ 2 + absG (joinHalf lo hi 3) * absG d1 ^ 3 = _
    rw [h0, h1, h2, h3]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    let α1 : G := r.w .fold₁
    have hv1 : absG d1 = α1 := vd1
    simp only [rightValue, mix, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, add_zero,
      show Fin.succ (0 : Fin 3) = (1 : Lane) from rfl,
      show Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Lane) from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Lane) from rfl]
    change (rho D m r.w) ^ i.val * lineInvMap (lines i).1 (fun ln => c.messages.V ((lines i).1, ln)) 0 +
      (rho D m r.w) ^ i.val * lineInvMap (lines i).1 (fun ln => c.messages.V ((lines i).1, ln)) 1 * absG d1 +
      (rho D m r.w) ^ i.val * lineInvMap (lines i).1 (fun ln => c.messages.V ((lines i).1, ln)) 2 * absG d1 ^ 2 +
      (rho D m r.w) ^ i.val * lineInvMap (lines i).1 (fun ln => c.messages.V ((lines i).1, ln)) 3 * absG d1 ^ 3 =
      (rho D m r.w) ^ i.val * (
        α1 ^ 0 * Vchan D T 0 (lines i).1 +
        (α1 ^ 1 * Vchan D T 1 (lines i).1 +
        (α1 ^ 2 * Vchan D T 2 (lines i).1 +
        α1 ^ 3 * Vchan D T 3 (lines i).1)))
    rw [hv1, hInv1 (lines i).1 0, hInv1 (lines i).1 1, hInv1 (lines i).1 2,
      hInv1 (lines i).1 3]
    ring
  have eline : line_sums_and_cubic_g openings p.queries geo w (alloc.vec.Vec.deref proj.line)
      p.alpha joint = Result.ok (lhs1, lhs1, rhs) := by
    unfold line_sums_and_cubic_g
    simp only [ed0, joint, elhs1, elo, ehi, idx0, idx1, idx2, idx3, idx4, Decic.new, ed1, bind_ok]
    have erhs' : cubic_g d1 (Array.make 4#usize [⟨limb lo 0, limb hi 0⟩, ⟨limb lo 1, limb hi 1⟩,
        ⟨limb lo 2, limb hi 2⟩, ⟨limb lo 3, limb hi 3⟩]) = Result.ok rhs := erhs
    rw [erhs', bind_ok]
    exact congrArg Result.ok (Prod.ext rfl (Prod.ext hlhs_eq.symm rfl))
  -- 7. Two relation fold rounds (`finish_relation_round_g`)
  obtain ⟨r0, er0, _, hr0_bytes⟩ := region b 9880#usize 10120#usize 240 (by decide) (by simp; omega)
  obtain ⟨r1, er1, _, hr1_bytes⟩ := region b 10152#usize 10392#usize 240 (by decide) (by simp; omega)
  obtain ⟨hr0_x, hr1_x, hr0_ok, hr1_ok⟩ := fold_windows b r0 r1 hwire er0 er1
  obtain ⟨first, efirst, cfirst, vfirst⟩ := finish_fold r0 hr0_ok d0 p.claim cd0 hPrep.claim_canon
  obtain ⟨claim, eclaim, cclaim, vclaim⟩ := finish_fold r1 hr1_ok d1 first cd1 cfirst
  have hclaim_eq : absG claim = secondOut D m T r.w := by
    let α0 : G := r.w .fold₀
    let α1 : G := r.w .fold₁
    have hv0 : absG d0 = α0 := vd0
    have hv1 : absG d1 = α1 := vd1
    have hbody32 : (packet D t r).body .fold₀ 0 = slice x 9880 240 := by
      have h := boundBody t (script log) (Pin3Wire.swapMagic x) claims stops pubBytes z ok 32 [] 240 (by decide) rfl (by decide)
      rwa [Pin3Wire.pieces_swapMagic] at h
    have hbody33 : (packet D t r).body .fold₁ 0 = slice x 10120 272 := by
      have h := boundBody t (script log) (Pin3Wire.swapMagic x) claims stops pubBytes z ok 33 [] 272 (by decide) rfl (by decide)
      rwa [Pin3Wire.pieces_swapMagic] at h
    have hfc : c.messages.first = foldRound (slice x 9880 240) (firstClaim D (packet D t r)) := by
      change foldRound ((packet D t r).body .fold₀ 0) (firstClaim D (packet D t r)) = _
      rw [hbody32]
    have hsc : c.messages.second = foldRound ((slice x 10120 272).drop 32)
        ((c.messages.first).val.eval α0) := by
      change foldRound (((packet D t r).body .fold₁ 0).drop 32) (firstOut D m c.messages r.w) = _
      rw [hbody33]; rfl
    change absG claim = (T.second.val).eval α1
    rw [hFirst_eq.2, hsc, hfc, vclaim, vfirst, hr1_x, hr0_x, hPrep.claim_val, hv0, hv1]
  -- 8. Remaining slices `msg`, `cert`, `folded`, `root`
  obtain ⟨msg, emsg, hmsg_len, hmsg_bytes⟩ :=
    region b 10392#usize 12952#usize 2560 (by decide) (by simp; omega)
  obtain ⟨cert, ecert, hcert_len, hcert_bytes⟩ :=
    region b 64472#usize 64952#usize 480 (by decide) (by simp; omega)
  obtain ⟨folded, efolded, hfolded_len, hfolded_bytes⟩ :=
    region b 10120#usize 10152#usize 32 (by decide) (by simp; omega)
  obtain ⟨root, eroot, hroot_bytes⟩ := try_from_copy_32_rel folded hfolded_len
  refine ⟨msg, claim, rhs, geo, cert, w, root, ?_⟩
  exact {
    rel := ⟨hintsSlice, openings, proj, joint, lhs1, r0, d0, first, r1, d1, folded, .Ok root,
      ehints, egeo, ew, eop, eproj, ejoint, eline, er0, ed0, efirst, er1, ed1, eclaim,
      emsg, ecert, efolded, eroot, rfl⟩
    claim_canon := cclaim
    claim_val := hclaim_eq
    rhs_canon := crhs
    rhs_val := hrhs_eq
    geo_vals := hgv
    w_spec := hw_spec
    msg_len := hmsg_len
    msg_bytes := by simpa [UScalar.ofNatCore_val_eq] using hmsg_bytes
    cert_len := hcert_len
    cert_bytes := by simpa [UScalar.ofNatCore_val_eq] using hcert_bytes
    root_bytes := by rw [hroot_bytes]; simpa [UScalar.ofNatCore_val_eq] using hfolded_bytes
  }

/-- Concrete Stage 2 reverse theorem at `(v2Geometry, v2Layout, fillScaled)` (wire-scaled
concrete V2 model). -/
theorem relations_rev_v2 {Q : ℕ} (H : Bytes → Block) {t : Exchange.Trace} {l : List (Fin Q)}
    {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry (v2Packing v2Geometry) t log i).isSome}
    {leaves : Leaves Bytes} {b : Slice U8} {claims pubBytes : Bytes} {stops : Stops} {z : RO.Digest}
    (ok : parseProof t (script log) (Pin3Wire.swapMagic (bytes b.val)) claims stops pubBytes = some z)
    {p : PreparedF5W24} {g1 : BatchValues}
    (hPrep : PreparedRevSpec v2Geometry H t log success leaves (bytes b.val) claims stops z p g1)
    {c₁ c₂ v : Layers}
    (hNodes : let r := Online.attempt bF v2Geometry (v2Packing v2Geometry) t log success leaves
      NodesOrd v2Geometry t r (OnlineV2.ordOf t log (r.w .queries)) (Pin3Wire.swapMagic (bytes b.val)) c₁ c₂ v)
    (hCheck : let r := Online.attempt bF v2Geometry (v2Packing v2Geometry) t log success leaves
      let c := Sequential.claim v2Geometry v2Layout t r
      let ord := OnlineV2.ordOf t log (r.w .queries)
      (residualOrd v2Geometry m r.w ord (left v2Geometry m (fillScaled v2Layout c.messages leaves) r.w)).eval
        (rho v2Geometry m r.w) = 0) :
    let r := Online.attempt bF v2Geometry (v2Packing v2Geometry) t log success leaves
    let c := Sequential.claim v2Geometry v2Layout t r
    ∃ msg claim rhs geo cert w root,
      RelationsRevSpec v2Geometry (fillScaled v2Layout c.messages leaves) t log success leaves
        b p g1 msg claim rhs geo cert w root := by
  intro r c
  have hfill : fill v2Layout c.messages leaves = c.messages := by rfl
  have hT : fillScaled v2Layout c.messages leaves = scaleMessages c.messages := by
    unfold fillScaled; rw [hfill]
  exact relations_rev_core v2Geometry_b_eq v2Geometry_e_eq v2Layout_openingMatch H ok hPrep hNodes
    (fillScaled v2Layout c.messages leaves)
    (fun u k => by rw [hT]; exact v2Geometry_inv0_scaleMessages c.messages r.w u k)
    (fun j k => by
      change v2Geometry.inv₁ j (fun s => (fillScaled v2Layout c.messages leaves).V (j, s)) k = _
      exact v2Geometry_inv1_eq j (fun s => c.messages.V (j, s)) k)
    (fun _ => rfl) ⟨rfl, rfl⟩ hCheck

/-- General Stage 2 reverse theorem for any `(D, layout)` satisfying `GeometryLineMatch D` and
`LayoutOpeningMatch layout`. -/
theorem relations_rev_general {Q : ℕ} {D : Geometry M F G} {layout : Layout M F G Bytes}
    (hGeoD : GeometryLineMatch D) (hlay : LayoutOpeningMatch layout)
    (H : Bytes → Block) {t : Exchange.Trace} {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes} {b : Slice U8} {claims pubBytes : Bytes} {stops : Stops} {z : RO.Digest}
    (ok : parseProof t (script log) (Pin3Wire.swapMagic (bytes b.val)) claims stops pubBytes = some z)
    {p : PreparedF5W24} {g1 : BatchValues}
    (hPrep : PreparedRevSpec D H t log success leaves (bytes b.val) claims stops z p g1)
    {c₁ c₂ v : Layers}
    (hNodes : let r := Online.attempt bF D (v2Packing D) t log success leaves
      NodesOrd D t r (OnlineV2.ordOf t log (r.w .queries)) (Pin3Wire.swapMagic (bytes b.val)) c₁ c₂ v)
    (hCheck : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      let ord := OnlineV2.ordOf t log (r.w .queries)
      (residualOrd D m r.w ord (left D m c.messages r.w)).eval (rho D m r.w) = 0) :
    let r := Online.attempt bF D (v2Packing D) t log success leaves
    let c := Sequential.claim D layout t r
    ∃ msg claim rhs geo cert w root,
      RelationsRevSpec D c.messages t log success leaves b p g1 msg claim rhs geo cert w root := by
  intro r c
  exact relations_rev_core hGeoD.b_eq hGeoD.e_eq hlay H ok hPrep hNodes c.messages
    (fun u k => hGeoD.inv₀_eq u _ k)
    (fun j k => hGeoD.inv₁_eq j _ k)
    (fun _ => rfl) ⟨rfl, rfl⟩ hCheck

#print axioms checked_geometry_f5_rev
#print axioms relations_rev_core
#print axioms relations_rev_v2
#print axioms relations_rev_general
end
end V2.Refine.Rev
