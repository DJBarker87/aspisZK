import DomainPoint
import GeometryCells

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK.Honest.Trial
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

theorem hint_call_val (d : U32) (hd : CanonM31 d) (b : Slice U8) (len : b.val.length = 4)
    {u : U32} (ok : hintCall d b = Result.ok (.Ok u)) :
    let v := Payload.word (bytes b.val) 0
    v < V2.Sound.p ∧ (v : M) * absM31 d = 1 ∧ CanonM31 u ∧ absM31 u = (absM31 d)⁻¹ := by
  intro v
  have hv := (hint_word d hd b len).mp ⟨u, ok⟩
  let a : Array U8 4#usize := Array.from b.val (by simp [len])
  have arr : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 b =
      Result.ok (.Ok a) := by simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, len, a]
  let i := core.num.U32.from_le_bytes a
  have val : i.val = v := by rw [show i = _ from rfl, codec_u32_from_le_bytes]; simp [a, v]
  have run : hintCall d b = (do
      let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 b
      let r1 ← core.result.Result.map_err
        checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue w =>
        let j ← lift (core.num.U32.from_le_bytes w)
        if j ≥ aspis_core.field.P then Result.ok (core.result.Result.Err verifier.Error.Query)
        else
          let z ← M31.mul j d
          let ne ← core.cmp.PartialEq.ne.trait_default M31.Insts.CoreCmpPartialEqM31 z M31.ONE
          if ne then Result.ok (core.result.Result.Err verifier.Error.Query) else Result.ok (.Ok j)
      | core.ops.control_flow.ControlFlow.Break res =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual M31
          (core.convert.FromSame verifier.Error) res) := rfl
  rw [run, arr] at ok
  simp only [bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_lift, ge_iff_le, UScalar.le_equiv, emitted_P_val] at ok
  change (if V2.Sound.p ≤ i.val then Result.ok (core.result.Result.Err verifier.Error.Query)
      else do
        let z ← M31.mul i d
        let ne ← core.cmp.PartialEq.ne.trait_default M31.Insts.CoreCmpPartialEqM31 z M31.ONE
        if ne then Result.ok (core.result.Result.Err verifier.Error.Query) else Result.ok (.Ok i)) =
      Result.ok (.Ok u) at ok
  obtain ⟨z, ez, hz, eq⟩ := m31_mul_refines i d (by rw [CanonM31, val]; exact hv.1) hd
  have nle : ¬ V2.Sound.p ≤ i.val := by rw [val]; omega
  simp [nle, ez, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, M31.Insts.CoreCmpPartialEqM31.eq] at ok
  split at ok
  · rw [Result.ok.injEq, core.result.Result.Ok.injEq] at ok
    subst u
    have cu : CanonM31 i := by rw [CanonM31, val]; exact hv.1
    have nz : absM31 d ≠ 0 := fun z0 => by rw [z0, mul_zero] at hv; exact zero_ne_one hv.2
    have inv : absM31 i = (absM31 d)⁻¹ := by
      rw [absM31, val, ← one_div, eq_div_iff nz]
      exact hv.2
    exact ⟨hv.1, hv.2, cu, inv⟩
  · simp at ok

def RowGeoOK (x : Bytes) (lines : Fin 21 → Line₁) (j : Fin 21)
    (invRow : Array M31 5#usize) (lz : M31) : Prop :=
  (∀ k : Fin 5, hint x j k < V2.Sound.p ∧ (hint x j k : M) * divisor (lines j) k = 1 ∧
    ∃ u, invRow.val[k.val]? = some u ∧ CanonM31 u ∧ absM31 u = (divisor (lines j) k)⁻¹) ∧
  CanonM31 lz ∧ absM31 lz = divisor (lines j) 4

def GeoValues (x : Bytes) (lines : Fin 21 → Line₁) (geo : QueryGeometryF5) : Prop :=
  geo.inverses.val.length = 21 ∧ geo.line_z.val.length = 21 ∧
  ∀ j : Fin 21, ∃ invRow lz,
    geo.inverses.val[j.val]? = some invRow ∧ geo.line_z.val[j.val]? = some lz ∧
    RowGeoOK x lines j invRow lz

theorem row_slice4 (row : Slice U8) (x : Bytes) (off : ℕ) (len : row.val.length = 20)
    (eq : bytes row.val = slice x off 20) (a b : Usize) (ha : b.val = a.val + 4) (hb : b.val ≤ 20) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) row
      { start := a, «end» := b } = Result.ok s ∧
      s.val.length = 4 ∧ bytes s.val = slice x (off + a.val) 4 := by
  obtain ⟨s, es, bs⟩ := leaf_slice row a b (by omega) (by omega)
  have hlen : s.val.length = 4 := by
    have h := congrArg List.length bs
    simp only [bytes_length, slice, List.length_take, List.length_drop, len] at h
    omega
  refine ⟨s, es, hlen, ?_⟩
  rw [bs, eq, show b.val - a.val = 4 by omega]
  simp only [slice, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem branch_ok_only {α β : Type} (r : core.result.Result α verifier.Error)
    (k : α → Result (ControlFlow β (core.result.Result QueryGeometryF5 verifier.Error)))
    {res : ControlFlow β (core.result.Result QueryGeometryF5 verifier.Error)}
    (ev : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue v => k v
      | .Break residual =>
        let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          QueryGeometryF5 (core.convert.FromSame verifier.Error) residual
        Result.ok (ControlFlow.done r')) = Result.ok res)
    (notErr : ∀ e, res ≠ ControlFlow.done (core.result.Result.Err e)) :
    ∃ v, r = .Ok v ∧ k v = Result.ok res := by
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ev
    exact ⟨v, rfl, ev⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ev
    exact False.elim (notErr e ev.symm)

theorem vec_push_ok {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hlt : v.val.length < U32.max) :
    ∃ v', alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  have hor : v.val.length < U32.max ∨ v.val.length < Usize.max := Or.inl hlt
  unfold alloc.vec.Vec.push
  simp [hor]

abbrev InvRow := Array M31 5#usize

abbrev GeoState :=
  (core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8)) ×
    (alloc.vec.Vec InvRow) × (alloc.vec.Vec M31)

theorem geometry_step (queries : Keys) (lines : Fin 21 → Line₁)
    (ids : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val)
    (x : Bytes) (row : Slice U8) (xs : List (Slice U8)) (rem : Slice U8)
    (idx : Usize) (hi : idx.val < 21)
    (inverses : alloc.vec.Vec InvRow) (line_z : alloc.vec.Vec M31)
    (hilen : inverses.val.length = idx.val) (hzlen : line_z.val.length = idx.val)
    (rlen : row.val.length = 20) (rbytes : bytes row.val = slice x (64952 + 20 * idx.val) 20)
    {res : ControlFlow GeoState (core.result.Result QueryGeometryF5 verifier.Error)}
    (ev : checked_geometry_f5_loop.body queries (enumChunks (row :: xs) rem idx) inverses line_z =
      Result.ok res)
    (notErr : ∀ e, res ≠ ControlFlow.done (core.result.Result.Err e)) :
    ∃ (invRow : InvRow) (lz : M31) (inv1 : alloc.vec.Vec InvRow)
      (lz1 : alloc.vec.Vec M31),
      res = ControlFlow.cont (enumChunks xs rem (Usize.wrapping_add idx 1#usize), inv1, lz1) ∧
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
      rw [BitVec.toNat_setWidth, UScalar.size_def]
      rfl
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
      have := (lines j).1.isLt
      change (lines j).1.val < 524288 at this
      omega
    have hmul : i1.val = qi.val * 4 := by
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt hlt]
    rw [hmul, vqi']
    change (lines j).1.val * 4 = 0 + 4 * (lines j).1.val
    omega
  have hi1_lt : i1.val < 2097152 := by rw [vi1]; exact (Exchange.line _).isLt
  have hf1 : aspis_core.r0.domain.FibreIndex.new i1 = Result.ok (.Ok i1) := fibre_index_new_ok i1 hi1_lt
  obtain ⟨lx, elx, clx, vlx⟩ := line_node_refines i1 ((lines j).1, 0) vi1
  let i3 := Usize.wrapping_add i1 3#usize
  have vi3 : i3.val = (Exchange.line ((lines j).1, 3)).val := by
    have hlt : i1.val + 3 < UScalar.size .Usize := by omega
    have hadd : i3.val = i1.val + 3 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt hlt]
    rw [hadd, vi1]
    change (0 + 4 * (lines j).1.val) + 3 = 3 + 4 * (lines j).1.val
    omega
  have hi3_lt : i3.val < 2097152 := by rw [vi3]; exact (Exchange.line _).isLt
  have hf2 : aspis_core.r0.domain.FibreIndex.new i3 = Result.ok (.Ok i3) := fibre_index_new_ok i3 hi3_lt
  obtain ⟨ly, ely, cly, vly⟩ := line_node_refines i3 ((lines j).1, 3) vi3
  obtain ⟨m0, m1, lz, em0, em1, elz, clz, vlz⟩ := folded_node lx clx
  obtain ⟨s0, es0, ls0, bs0⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 0#usize 4#usize rfl (by decide)
  obtain ⟨s1, es1, ls1, bs1⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 4#usize 8#usize rfl (by decide)
  obtain ⟨s2, es2, ls2, bs2⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 8#usize 12#usize rfl (by decide)
  obtain ⟨s3, es3, ls3, bs3⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 12#usize 16#usize rfl (by decide)
  obtain ⟨s4, es4, ls4, bs4⟩ := row_slice4 row x (64952 + 20 * idx.val) rlen rbytes 16#usize 20#usize rfl (by decide)
  have next_it :
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorChunksExact U8) (enumChunks (row :: xs) rem idx) =
      Result.ok (some (idx, row), enumChunks xs rem (Usize.wrapping_add idx 1#usize)) := by
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, enumChunks,
      core.slice.iter.IteratorChunksExact.next, bind_ok,
      usize_add_result idx 1#usize (Usize.wrapping_add idx 1#usize)
        (next_val idx 21#usize hi).symm]
    rfl
  simp only [checked_geometry_f5_loop.body, next_it, Aeneas.Std.uncurry, bind_ok, hq, bind_lift,
    show UScalar.cast .Usize (at21 queries j) = u from rfl,
    hf0, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    ep1, eqi, show Usize.wrapping_mul qi 4#usize = i1 from rfl,
    hf1, elx, show Usize.wrapping_add i1 3#usize = i3 from rfl, hf2, ely, em0, em1, elz, es0] at ev
  obtain ⟨r6, er6, ev⟩ := bind_result ev
  cases r6 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ev
    exact False.elim (notErr e ev.symm)
  | Ok v0 =>
  simp only [bind_ok, es1] at ev
  obtain ⟨r7, er7, ev⟩ := bind_result ev
  cases r7 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ev
    exact False.elim (notErr e ev.symm)
  | Ok v1 =>
  simp only [bind_ok, es2] at ev
  obtain ⟨r8, er8, ev⟩ := bind_result ev
  cases r8 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ev
    exact False.elim (notErr e ev.symm)
  | Ok v2 =>
  simp only [bind_ok, es3] at ev
  obtain ⟨r9, er9, ev⟩ := bind_result ev
  cases r9 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ev
    exact False.elim (notErr e ev.symm)
  | Ok v3 =>
  simp only [bind_ok, es4] at ev
  obtain ⟨r10, er10, ev⟩ := bind_result ev
  cases r10 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ev
    exact False.elim (notErr e ev.symm)
  | Ok v4 =>
  simp only [bind_ok] at ev
  have hmax : 21 < U32.max := by simp [U32.max, U32.numBits]
  obtain ⟨inv1, einv1, vinv1⟩ := vec_push_ok inverses (Array.make 5#usize [v0, v1, v2, v3, v4]) (by omega)
  obtain ⟨lz1, elz1, vlz1⟩ := vec_push_ok line_z lz (by omega)
  simp only [einv1, elz1, bind_ok, Result.ok.injEq] at ev
  have d0 : absM31 p1.x = divisor (lines j) 0 := by
    have := congrArg Prod.fst vp1
    simpa [divisor, hu_val] using this
  have d1 : absM31 p1.y = divisor (lines j) 1 := by
    have := congrArg Prod.snd vp1
    simpa [divisor, hu_val] using this
  have d2 : absM31 lx = divisor (lines j) 2 := by simpa [divisor] using vlx
  have d3 : absM31 ly = divisor (lines j) 3 := by simpa [divisor] using vly
  have d4 : absM31 lz = divisor (lines j) 4 := by
    simpa [divisor, vlx] using vlz
  have h0 := hint_call_val p1.x cpx s0 ls0 er6
  have h1 := hint_call_val p1.y cpy s1 ls1 er7
  have h2 := hint_call_val lx clx s2 ls2 er8
  have h3 := hint_call_val ly cly s3 ls3 er9
  have h4 := hint_call_val lz clz s4 ls4 er10
  have hw0 : Payload.word (bytes s0.val) 0 = hint x j 0 := by
    rw [bs0, slice_word _ _ _ _ (by decide)]; rfl
  have hw1 : Payload.word (bytes s1.val) 0 = hint x j 1 := by
    rw [bs1, slice_word _ _ _ _ (by decide)]; rfl
  have hw2 : Payload.word (bytes s2.val) 0 = hint x j 2 := by
    rw [bs2, slice_word _ _ _ _ (by decide)]; rfl
  have hw3 : Payload.word (bytes s3.val) 0 = hint x j 3 := by
    rw [bs3, slice_word _ _ _ _ (by decide)]; rfl
  have hw4 : Payload.word (bytes s4.val) 0 = hint x j 4 := by
    rw [bs4, slice_word _ _ _ _ (by decide)]; rfl
  refine ⟨Array.make 5#usize [v0, v1, v2, v3, v4], lz, inv1, lz1, ev.symm, vinv1, vlz1, ?_, clz, d4⟩
  intro k
  fin_cases k
  · exact ⟨hw0 ▸ h0.1, by change (hint x j 0 : M) * divisor (lines j) 0 = 1; rw [← hw0, ← d0]; exact h0.2.1,
      v0, rfl, h0.2.2.1, by change absM31 v0 = (divisor (lines j) 0)⁻¹; rw [← d0]; exact h0.2.2.2⟩
  · exact ⟨hw1 ▸ h1.1, by change (hint x j 1 : M) * divisor (lines j) 1 = 1; rw [← hw1, ← d1]; exact h1.2.1,
      v1, rfl, h1.2.2.1, by change absM31 v1 = (divisor (lines j) 1)⁻¹; rw [← d1]; exact h1.2.2.2⟩
  · exact ⟨hw2 ▸ h2.1, by change (hint x j 2 : M) * divisor (lines j) 2 = 1; rw [← hw2, ← d2]; exact h2.2.1,
      v2, rfl, h2.2.2.1, by change absM31 v2 = (divisor (lines j) 2)⁻¹; rw [← d2]; exact h2.2.2.2⟩
  · exact ⟨hw3 ▸ h3.1, by change (hint x j 3 : M) * divisor (lines j) 3 = 1; rw [← hw3, ← d3]; exact h3.2.1,
      v3, rfl, h3.2.2.1, by change absM31 v3 = (divisor (lines j) 3)⁻¹; rw [← d3]; exact h3.2.2.2⟩
  · exact ⟨hw4 ▸ h4.1, by change (hint x j 4 : M) * divisor (lines j) 4 = 1; rw [← hw4, ← d4]; exact h4.2.1,
      v4, rfl, h4.2.2.1, by change absM31 v4 = (divisor (lines j) 4)⁻¹; rw [← d4]; exact h4.2.2.2⟩

theorem geometry_loop (queries : Keys) (lines : Fin 21 → Line₁)
    (ids : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val)
    (x : Bytes) (xs : List (Slice U8)) (rem : Slice U8)
    (idx : Usize) (inverses : alloc.vec.Vec (Array M31 5#usize)) (line_z : alloc.vec.Vec M31)
    (hsum : idx.val + xs.length = 21)
    (hilen : inverses.val.length = idx.val) (hzlen : line_z.val.length = idx.val)
    (hrows : ∀ k (c : Slice U8), xs[k]? = some c →
      c.val.length = 20 ∧ bytes c.val = slice x (64952 + 20 * (idx.val + k)) 20)
    (hprev : ∀ j : Fin 21, j.val < idx.val → ∃ invRow lz,
      inverses.val[j.val]? = some invRow ∧ line_z.val[j.val]? = some lz ∧
      RowGeoOK x lines j invRow lz)
    {geo : QueryGeometryF5}
    (run : checked_geometry_f5_loop (enumChunks xs rem idx) queries inverses line_z =
      Result.ok (.Ok geo)) :
    GeoValues x lines geo := by
  induction xs generalizing idx inverses line_z with
  | nil =>
    have h21 : idx.val = 21 := by simpa using hsum
    have stop : checked_geometry_f5_loop.body queries (enumChunks [] rem idx) inverses line_z =
        Result.ok (ControlFlow.done (.Ok { inverses, line_z })) := by
      simp [checked_geometry_f5_loop.body, enumChunks,
        core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorChunksExact.next, Aeneas.Std.uncurry]
    unfold checked_geometry_f5_loop at run
    rw [loop] at run
    simp only [stop, bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at run
    subst geo
    exact ⟨hilen.trans h21, hzlen.trans h21, fun j => hprev j (by omega)⟩
  | cons row xs ih =>
    simp only [List.length_cons] at hsum
    have hi : idx.val < 21 := by omega
    have hrow0 := hrows 0 row rfl
    simp only [Nat.add_zero] at hrow0
    unfold checked_geometry_f5_loop at run
    rw [loop] at run
    obtain ⟨res, eres, erest⟩ := bind_result run
    have notErr : ∀ e, res ≠ ControlFlow.done (core.result.Result.Err e) := by
      intro e he
      rw [he] at erest
      simp at erest
    obtain ⟨invRow, lz, inv1, lz1, rfl, vinv1, vlz1, hok⟩ :=
      geometry_step queries lines ids x row xs rem idx hi inverses line_z hilen hzlen
        hrow0.1 hrow0.2 eres notErr
    have hnext : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 := next_val idx 21#usize hi
    refine ih (Usize.wrapping_add idx 1#usize) inv1 lz1 (by omega)
      (by simp [vinv1, hilen, hnext]) (by simp [vlz1, hzlen, hnext]) ?_ ?_ erest
    · intro k c hc
      have hk := hrows (k + 1) c hc
      rw [hnext, show idx.val + 1 + k = idx.val + (k + 1) by omega]
      exact hk
    · intro j hj
      rw [hnext] at hj
      by_cases hlt : j.val < idx.val
      · obtain ⟨ir, z', hir, hz', hrok⟩ := hprev j hlt
        refine ⟨ir, z', ?_, ?_, hrok⟩
        · rw [vinv1, List.getElem?_append_left (by omega)]; exact hir
        · rw [vlz1, List.getElem?_append_left (by omega)]; exact hz'
      · have heq : j.val = idx.val := by omega
        have hj' : j = ⟨idx.val, hi⟩ := Fin.ext heq
        subst hj'
        refine ⟨invRow, lz, ?_, ?_, hok⟩
        · rw [vinv1, List.getElem?_append_right (by omega), hilen, Nat.sub_self]; rfl
        · rw [vlz1, List.getElem?_append_right (by omega), hzlen, Nat.sub_self]; rfl

theorem geometry_bytes_val : GEOMETRY_BYTES = Result.ok 420#usize := by
  unfold GEOMETRY_BYTES QUERIES
  exact usize_mul_result 21#usize 20#usize 420#usize (by decide)

theorem checked_geometry_refines {b : Slice U8} {queries : Keys} {lines : Fin 21 → Line₁}
    {hintsSlice : Slice U8} {geo : QueryGeometryF5}
    (len : b.val.length = 65372)
    (ids : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val)
    (hslice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      b { start := 64952#usize } = Result.ok hintsSlice)
    (run : checked_geometry_f5 queries hintsSlice = Result.ok (.Ok geo)) :
    GeoValues (bytes b.val) lines geo ∧ hints (bytes b.val) lines := by
  obtain ⟨hs, ehs, vhs⟩ := padding_tail b 64952#usize (by simp [len])
  rw [hslice, Result.ok.injEq] at ehs
  subst hs
  have hlen : hintsSlice.val.length = 420 := by
    rw [vhs, List.length_drop, len]; decide
  obtain ⟨xs, rem, hce, hcard, hpart⟩ := chunk_list hintsSlice 20#usize (by decide) 21 (by simp [hlen])
  have hne : (Slice.len hintsSlice != 420#usize) = false := by
    have heq : Slice.len hintsSlice = 420#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hlen])
    simp [heq]
  simp only [checked_geometry_f5, geometry_bytes_val, bind_ok, hne, Bool.false_eq_true, ↓reduceIte,
    hce, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at run
  have hgv : GeoValues (bytes b.val) lines geo := by
    apply geometry_loop queries lines ids (bytes b.val) xs rem 0#usize
      (alloc.vec.Vec.with_capacity (Array M31 5#usize) QUERIES)
      (alloc.vec.Vec.with_capacity M31 QUERIES)
      (by simp [hcard]) (by simp [alloc.vec.Vec.with_capacity])
      (by simp [alloc.vec.Vec.with_capacity]) ?_ (by intro j hj; simp at hj) run
    intro k c hc
    obtain ⟨clen, cbytes⟩ := hpart k c hc
    refine ⟨clen, ?_⟩
    rw [cbytes, vhs, bytes, List.map_drop, ← bytes]
    simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, slice, List.drop_drop, Nat.mul_comm 20 k]
  refine ⟨hgv, fun j k => ?_⟩
  obtain ⟨invRow, lz, _, _, hrow, _, _⟩ := hgv.2.2 j
  exact ⟨(hrow k).1, (hrow k).2.1⟩

theorem source_geometry {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    (src : Source H pub o b s ks r) :
    GeoValues (bytes b.val) r.lines r.geo ∧ hints (bytes b.val) r.lines := by
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨hintsSlice, _, _, _, _, _, _, _, _, _, _, _, hslice, hgeo, _⟩ := src.rel
  exact checked_geometry_refines len src.sample.1 hslice hgeo

#print axioms hint_call_val
#print axioms geometry_step
#print axioms geometry_loop
#print axioms checked_geometry_refines
#print axioms source_geometry
end
end V2.Refine.OnlineProof
