import R2LS57EncodeCore

/-!
# Stages 5–6 Column Writing & C2 Encoding Locality (`R2LS57WriteCols`)

Pure value-level theorems connecting emitted column conversion and writing:
1. `encode_lanes_c2_eq_of_lane_agree`: C2 lane locality of `host_commitment.encode_lanes`
   (depends only on lanes `26` and `27`).
2. `StdVecAsSliceM31`: adopted stdlib row for `Vec<M31>::as_slice` (exact same stdlib
   function as `I3.StdVecAsSliceQM31Adopted16Nov`).
3. `as_rows_eq` and `first_columns_eq`: exact deterministic output of `host_semantic.as_rows`
   and `host_semantic.first_columns`.
4. `write_base_eq`, `write_extension_eq`, and `write_c1_columns_total`: exact deterministic
   outputs of `prover.write_base`, `prover.write_extension`, and `prover.write_c1_columns`
   on canonical inputs, together with `wideExactEqE5` laws linking them to `m31ToE5` and
   `qm31ToE5`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Causal PVSim.Prelude PVSim.Semantic
open PTOP.R2L PTOP.R2L.Facts PTOP.R2L.X8

local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited WideLane :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_semantic.Column :=
  ⟨host_semantic.Column.Extension (Array.repeat 1024#usize aspis_core.field.QM31.ZERO)⟩
local instance : Inhabited (alloc.vec.Vec aspis_core.field.M31) :=
  ⟨alloc.vec.Vec.new aspis_core.field.M31⟩

/-! ## 1. C2 Lane Locality of `host_commitment.encode_lanes` -/

/-- C2 lane locality of `encode_lanes`: on `lanes` with `lanes.val = [26#usize, 27#usize]`,
if `messages1` and `messages2` agree at lanes `26` and `27`, then `encode_lanes` returns the
exact same result on both. -/
theorem encode_lanes_c2_eq_of_lane_agree (platform : I1.PlatformWord64)
    (domain : host_commitment.EncodingDomain) (variant : transport.Variant)
    (messages1 messages2 : Slice WideLane)
    (lanes : Slice Usize) (hlanes : lanes.val = [26#usize, 27#usize])
    (h26 : Slice.index_usize messages1 26#usize = Slice.index_usize messages2 26#usize)
    (h27 : Slice.index_usize messages1 27#usize = Slice.index_usize messages2 27#usize)
    (words0 : alloc.vec.Vec host_commitment.Word)
    (saved0 : alloc.vec.Vec WideLane) :
    host_commitment.encode_lanes domain messages1 variant lanes words0 saved0 =
      host_commitment.encode_lanes domain messages2 variant lanes words0 saved0 := by
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have hlen : lanes.val.length = 2 := by rw [hlanes]; rfl
  have hlt0 : 0#usize < Slice.len lanes := by change (0#usize).val < lanes.val.length; omega
  have hlt1 : 1#usize < Slice.len lanes := by change (1#usize).val < lanes.val.length; omega
  have hnot2 : ¬ (2#usize < Slice.len lanes) := by
    intro h; change (2#usize).val < lanes.val.length at h; omega
  have hl0 : Slice.index_usize lanes 0#usize = ok 26#usize := by
    simp [Slice.index_usize, h0v, hlanes]
  have hl1 : Slice.index_usize lanes 1#usize = ok 27#usize := by
    simp [Slice.index_usize, h1v, hlanes]
  have hadd0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    have := usize_wrapping_add_one_x8 platform 0#usize (by omega)
    omega
  have hadd1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq
    have := usize_wrapping_add_one_x8 platform 1#usize (by omega)
    omega
  have hbody0 : ∀ w s,
      host_commitment.encode_lanes_loop.body domain messages1 variant lanes w s 0#usize =
      host_commitment.encode_lanes_loop.body domain messages2 variant lanes w s 0#usize := fun w s => by
    unfold host_commitment.encode_lanes_loop.body
    simp only [hlt0, ↓reduceIte, hl0, bind_ok]
    rw [h26]
  have hbody1 : ∀ w s,
      host_commitment.encode_lanes_loop.body domain messages1 variant lanes w s 1#usize =
      host_commitment.encode_lanes_loop.body domain messages2 variant lanes w s 1#usize := fun w s => by
    unfold host_commitment.encode_lanes_loop.body
    simp only [hlt1, ↓reduceIte, hl1, bind_ok]
    rw [h27]
  have hstep2 : ∀ w s,
      host_commitment.encode_lanes_loop domain messages1 variant lanes w s 2#usize =
      host_commitment.encode_lanes_loop domain messages2 variant lanes w s 2#usize := fun w s => by
    unfold host_commitment.encode_lanes_loop
    rw [loop.eq_def, loop.eq_def]
    simp [host_commitment.encode_lanes_loop.body, hnot2]
  have hbody_cont : ∀ (j : Usize) (hlt : j < Slice.len lanes)
      (w : alloc.vec.Vec host_commitment.Word) (s : alloc.vec.Vec WideLane)
      (k1 k2 : ControlFlow (alloc.vec.Vec host_commitment.Word × alloc.vec.Vec WideLane × Usize)
        (core.result.Result Unit aspis_core.r0.Error ×
          alloc.vec.Vec host_commitment.Word × alloc.vec.Vec WideLane) →
        Result (core.result.Result Unit aspis_core.r0.Error ×
          alloc.vec.Vec host_commitment.Word × alloc.vec.Vec WideLane)),
      (∀ w1 s1, k1 (.cont (w1, s1, Usize.wrapping_add j 1#usize)) =
                k2 (.cont (w1, s1, Usize.wrapping_add j 1#usize))) →
      (∀ d, k1 (.done d) = k2 (.done d)) →
      Aeneas.Std.bind (host_commitment.encode_lanes_loop.body domain messages2 variant lanes w s j) k1 =
      Aeneas.Std.bind (host_commitment.encode_lanes_loop.body domain messages2 variant lanes w s j) k2 := by
    intro j hlt w s k1 k2 hk hdone
    unfold host_commitment.encode_lanes_loop.body
    simp only [hlt, ↓reduceIte, Std.bind_assoc]
    apply congrArg (Aeneas.Std.bind _); funext l
    apply congrArg (Aeneas.Std.bind _); funext a
    apply congrArg (Aeneas.Std.bind _); funext i1
    apply congrArg (Aeneas.Std.bind _); funext b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
      apply congrArg (Aeneas.Std.bind _); funext r1
      apply congrArg (Aeneas.Std.bind _); funext cf
      cases cf with
      | Break residual =>
        simp only [Std.bind_assoc]
        apply congrArg (Aeneas.Std.bind _); funext r2
        simp only [bind_ok]
        exact hdone _
      | Continue val =>
        simp only [Std.bind_assoc]
        apply congrArg (Aeneas.Std.bind _); funext w1
        apply congrArg (Aeneas.Std.bind _); funext s1
        simp only [lift, bind_ok]
        exact hk w1 s1
    · simp only [↓reduceIte, bind_ok]
      exact hdone _
  have hstep1 : ∀ w s,
      host_commitment.encode_lanes_loop domain messages1 variant lanes w s 1#usize =
      host_commitment.encode_lanes_loop domain messages2 variant lanes w s 1#usize := fun w s => by
    unfold host_commitment.encode_lanes_loop
    rw [loop.eq_def, loop.eq_def]
    dsimp only
    rw [hbody1 w s]
    apply hbody_cont 1#usize hlt1 w s
    · intro w1 s1
      change host_commitment.encode_lanes_loop domain messages1 variant lanes w1 s1
          (Usize.wrapping_add 1#usize 1#usize) =
        host_commitment.encode_lanes_loop domain messages2 variant lanes w1 s1
          (Usize.wrapping_add 1#usize 1#usize)
      rw [hadd1]
      exact hstep2 w1 s1
    · intro d; rfl
  unfold host_commitment.encode_lanes host_commitment.encode_lanes_loop
  rw [loop.eq_def, loop.eq_def]
  dsimp only
  rw [hbody0 words0 saved0]
  apply hbody_cont 0#usize hlt0 words0 saved0
  · intro w1 s1
    change host_commitment.encode_lanes_loop domain messages1 variant lanes w1 s1
        (Usize.wrapping_add 0#usize 1#usize) =
      host_commitment.encode_lanes_loop domain messages2 variant lanes w1 s1
        (Usize.wrapping_add 0#usize 1#usize)
    rw [hadd0]
    exact hstep1 w1 s1
  · intro d; rfl

/-! ## 2. `host_semantic.as_rows` and `host_semantic.first_columns` -/

theorem as_rows_eq (_platform : I1.PlatformWord64)
    (v : alloc.vec.Vec aspis_core.field.M31) (hv : v.val.length = 1024) :
    host_semantic.as_rows v =
      ok (Array.from v.val (by
        have h1024 : (1024#usize).val = 1024 := rfl
        rw [h1024]; exact hv)) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlen : (alloc.vec.Vec.deref v).len = 1024#usize := by
    apply UScalar.eq_of_val_eq
    change (alloc.vec.Vec.deref v).val.length = (1024#usize).val
    simp only [alloc.vec.Vec.deref, Slice.from_val, hv, h1024]
  unfold host_semantic.as_rows
  unfold core.array.TryFromSharedArraySlice.try_from
  simp only [hlen, ↓reduceDIte, bind_ok, core.result.Result.unwrap]
  congr 1
  apply Aeneas.Std.Array.ext
  simp [Array.from_val, alloc.vec.Vec.deref, Slice.from_val]

theorem first_columns_eq (platform : I1.PlatformWord64)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (hc1 : ∀ i, i < 26 → (c1.val[i]!).val.length = 1024) :
    ∃ cols : Array host_semantic.Column 27#usize,
      host_semantic.first_columns c1 d = ok cols ∧
      (∀ i (hi : i < 26), ∃ a : Array aspis_core.field.M31 1024#usize,
        cols.val[i]! = host_semantic.Column.Base a ∧ a.val = (c1.val[i]!).val) ∧
      cols.val[26]! = host_semantic.Column.Extension d := by
  have hc1_len : c1.val.length = 26 := by
    have h26 : (26#usize).val = 26 := rfl
    simpa [h26] using c1.property
  have hidx : ∀ (i : Usize) (hi : i.val < 26),
      Array.index_usize c1 i = ok (c1.val[i.val]!) := fun i hi => by
    have hlt : i.val < c1.val.length := by omega
    simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos c1.val i.val hlt]
  have hasr : ∀ (i : Nat) (hi : i < 26),
      ∃ a : Array aspis_core.field.M31 1024#usize,
        host_semantic.as_rows (c1.val[i]!) = ok a ∧ a.val = (c1.val[i]!).val := fun i hi => by
    refine ⟨Array.from (c1.val[i]!).val (by
        have h1024 : (1024#usize).val = 1024 := rfl
        rw [h1024]; exact hc1 i hi),
      as_rows_eq platform (c1.val[i]!) (hc1 i hi), ?_⟩
    simp [Array.from_val]
  obtain ⟨a0, ha0, hv0⟩ := hasr 0 (by omega)
  obtain ⟨a1, ha1, hv1⟩ := hasr 1 (by omega)
  obtain ⟨a2, ha2, hv2⟩ := hasr 2 (by omega)
  obtain ⟨a3, ha3, hv3⟩ := hasr 3 (by omega)
  obtain ⟨a4, ha4, hv4⟩ := hasr 4 (by omega)
  obtain ⟨a5, ha5, hv5⟩ := hasr 5 (by omega)
  obtain ⟨a6, ha6, hv6⟩ := hasr 6 (by omega)
  obtain ⟨a7, ha7, hv7⟩ := hasr 7 (by omega)
  obtain ⟨a8, ha8, hv8⟩ := hasr 8 (by omega)
  obtain ⟨a9, ha9, hv9⟩ := hasr 9 (by omega)
  obtain ⟨a10, ha10, hv10⟩ := hasr 10 (by omega)
  obtain ⟨a11, ha11, hv11⟩ := hasr 11 (by omega)
  obtain ⟨a12, ha12, hv12⟩ := hasr 12 (by omega)
  obtain ⟨a13, ha13, hv13⟩ := hasr 13 (by omega)
  obtain ⟨a14, ha14, hv14⟩ := hasr 14 (by omega)
  obtain ⟨a15, ha15, hv15⟩ := hasr 15 (by omega)
  obtain ⟨a16, ha16, hv16⟩ := hasr 16 (by omega)
  obtain ⟨a17, ha17, hv17⟩ := hasr 17 (by omega)
  obtain ⟨a18, ha18, hv18⟩ := hasr 18 (by omega)
  obtain ⟨a19, ha19, hv19⟩ := hasr 19 (by omega)
  obtain ⟨a20, ha20, hv20⟩ := hasr 20 (by omega)
  obtain ⟨a21, ha21, hv21⟩ := hasr 21 (by omega)
  obtain ⟨a22, ha22, hv22⟩ := hasr 22 (by omega)
  obtain ⟨a23, ha23, hv23⟩ := hasr 23 (by omega)
  obtain ⟨a24, ha24, hv24⟩ := hasr 24 (by omega)
  obtain ⟨a25, ha25, hv25⟩ := hasr 25 (by omega)
  let cols : Array host_semantic.Column 27#usize := Array.make 27#usize [
    host_semantic.Column.Base a0, host_semantic.Column.Base a1,
    host_semantic.Column.Base a2, host_semantic.Column.Base a3,
    host_semantic.Column.Base a4, host_semantic.Column.Base a5,
    host_semantic.Column.Base a6, host_semantic.Column.Base a7,
    host_semantic.Column.Base a8, host_semantic.Column.Base a9,
    host_semantic.Column.Base a10, host_semantic.Column.Base a11,
    host_semantic.Column.Base a12, host_semantic.Column.Base a13,
    host_semantic.Column.Base a14, host_semantic.Column.Base a15,
    host_semantic.Column.Base a16, host_semantic.Column.Base a17,
    host_semantic.Column.Base a18, host_semantic.Column.Base a19,
    host_semantic.Column.Base a20, host_semantic.Column.Base a21,
    host_semantic.Column.Base a22, host_semantic.Column.Base a23,
    host_semantic.Column.Base a24, host_semantic.Column.Base a25,
    host_semantic.Column.Extension d]
  refine ⟨cols, ?_, ?_, ?_⟩
  · unfold host_semantic.first_columns
    have hc : ∀ (u : Usize) (n : Nat), u.val = n → n < 26 → Array.index_usize c1 u = ok (c1.val[n]!) := by
      intro u n hun hn
      rw [← hun]
      exact hidx u (by omega)
    rw [hc 0#usize 0 rfl (by omega), bind_ok, ha0, bind_ok,
        hc 1#usize 1 rfl (by omega), bind_ok, ha1, bind_ok,
        hc 2#usize 2 rfl (by omega), bind_ok, ha2, bind_ok,
        hc 3#usize 3 rfl (by omega), bind_ok, ha3, bind_ok,
        hc 4#usize 4 rfl (by omega), bind_ok, ha4, bind_ok,
        hc 5#usize 5 rfl (by omega), bind_ok, ha5, bind_ok,
        hc 6#usize 6 rfl (by omega), bind_ok, ha6, bind_ok,
        hc 7#usize 7 rfl (by omega), bind_ok, ha7, bind_ok,
        hc 8#usize 8 rfl (by omega), bind_ok, ha8, bind_ok,
        hc 9#usize 9 rfl (by omega), bind_ok, ha9, bind_ok,
        hc 10#usize 10 rfl (by omega), bind_ok, ha10, bind_ok,
        hc 11#usize 11 rfl (by omega), bind_ok, ha11, bind_ok,
        hc 12#usize 12 rfl (by omega), bind_ok, ha12, bind_ok,
        hc 13#usize 13 rfl (by omega), bind_ok, ha13, bind_ok,
        hc 14#usize 14 rfl (by omega), bind_ok, ha14, bind_ok,
        hc 15#usize 15 rfl (by omega), bind_ok, ha15, bind_ok,
        hc 16#usize 16 rfl (by omega), bind_ok, ha16, bind_ok,
        hc 17#usize 17 rfl (by omega), bind_ok, ha17, bind_ok,
        hc 18#usize 18 rfl (by omega), bind_ok, ha18, bind_ok,
        hc 19#usize 19 rfl (by omega), bind_ok, ha19, bind_ok,
        hc 20#usize 20 rfl (by omega), bind_ok, ha20, bind_ok,
        hc 21#usize 21 rfl (by omega), bind_ok, ha21, bind_ok,
        hc 22#usize 22 rfl (by omega), bind_ok, ha22, bind_ok,
        hc 23#usize 23 rfl (by omega), bind_ok, ha23, bind_ok,
        hc 24#usize 24 rfl (by omega), bind_ok, ha24, bind_ok,
        hc 25#usize 25 rfl (by omega), bind_ok, ha25, bind_ok]
  · intro i hi
    have hcols_val : cols.val = [
        host_semantic.Column.Base a0, host_semantic.Column.Base a1,
        host_semantic.Column.Base a2, host_semantic.Column.Base a3,
        host_semantic.Column.Base a4, host_semantic.Column.Base a5,
        host_semantic.Column.Base a6, host_semantic.Column.Base a7,
        host_semantic.Column.Base a8, host_semantic.Column.Base a9,
        host_semantic.Column.Base a10, host_semantic.Column.Base a11,
        host_semantic.Column.Base a12, host_semantic.Column.Base a13,
        host_semantic.Column.Base a14, host_semantic.Column.Base a15,
        host_semantic.Column.Base a16, host_semantic.Column.Base a17,
        host_semantic.Column.Base a18, host_semantic.Column.Base a19,
        host_semantic.Column.Base a20, host_semantic.Column.Base a21,
        host_semantic.Column.Base a22, host_semantic.Column.Base a23,
        host_semantic.Column.Base a24, host_semantic.Column.Base a25,
        host_semantic.Column.Extension d] := rfl
    rw [hcols_val]
    match i with
    | 0 => exact ⟨a0, rfl, hv0⟩ | 1 => exact ⟨a1, rfl, hv1⟩
    | 2 => exact ⟨a2, rfl, hv2⟩ | 3 => exact ⟨a3, rfl, hv3⟩
    | 4 => exact ⟨a4, rfl, hv4⟩ | 5 => exact ⟨a5, rfl, hv5⟩
    | 6 => exact ⟨a6, rfl, hv6⟩ | 7 => exact ⟨a7, rfl, hv7⟩
    | 8 => exact ⟨a8, rfl, hv8⟩ | 9 => exact ⟨a9, rfl, hv9⟩
    | 10 => exact ⟨a10, rfl, hv10⟩ | 11 => exact ⟨a11, rfl, hv11⟩
    | 12 => exact ⟨a12, rfl, hv12⟩ | 13 => exact ⟨a13, rfl, hv13⟩
    | 14 => exact ⟨a14, rfl, hv14⟩ | 15 => exact ⟨a15, rfl, hv15⟩
    | 16 => exact ⟨a16, rfl, hv16⟩ | 17 => exact ⟨a17, rfl, hv17⟩
    | 18 => exact ⟨a18, rfl, hv18⟩ | 19 => exact ⟨a19, rfl, hv19⟩
    | 20 => exact ⟨a20, rfl, hv20⟩ | 21 => exact ⟨a21, rfl, hv21⟩
    | 22 => exact ⟨a22, rfl, hv22⟩ | 23 => exact ⟨a23, rfl, hv23⟩
    | 24 => exact ⟨a24, rfl, hv24⟩ | 25 => exact ⟨a25, rfl, hv25⟩
    | n + 26 => omega
  · rfl

/-! ## 3. Canonical `WideExact` Lifts & Exact `write_base` / `write_extension` -/

def wideExactOfM31 (m : aspis_core.field.M31) : aspis_core.field.wide_exact.WideExact :=
  { c0 := { c0 := { a := m, b := aspis_core.field.M31.ZERO },
            c1 := aspis_core.field.CM31.ZERO },
    c1 := aspis_core.field.QM31.ZERO }

def wideExactOfQM31 (q : aspis_core.field.QM31) : aspis_core.field.wide_exact.WideExact :=
  { c0 := q, c1 := aspis_core.field.QM31.ZERO }

def wideLaneOfM31 (v : Array aspis_core.field.M31 1024#usize) : WideLane :=
  Array.from ((List.range 1024).map fun r => wideExactOfM31 (v.val[r]!)) (by simp)

def wideLaneOfQM31 (v : Array aspis_core.field.QM31 1024#usize) : WideLane :=
  Array.from ((List.range 1024).map fun r => wideExactOfQM31 (v.val[r]!)) (by simp)

theorem wideLaneOfM31_getElem! (v : Array aspis_core.field.M31 1024#usize) {r : Nat} (hr : r < 1024) :
    (wideLaneOfM31 v).val[r]! = wideExactOfM31 (v.val[r]!) := by
  have hval : (wideLaneOfM31 v).val = (List.range 1024).map fun j => wideExactOfM31 (v.val[j]!) :=
    Array.from_val _ _
  rw [hval, getElem!_pos _ r (by simp [hr])]
  simp [hr]

theorem wideLaneOfQM31_getElem! (v : Array aspis_core.field.QM31 1024#usize) {r : Nat} (hr : r < 1024) :
    (wideLaneOfQM31 v).val[r]! = wideExactOfQM31 (v.val[r]!) := by
  have hval : (wideLaneOfQM31 v).val = (List.range 1024).map fun j => wideExactOfQM31 (v.val[j]!) :=
    Array.from_val _ _
  rw [hval, getElem!_pos _ r (by simp [hr])]
  simp [hr]

private theorem u32_rem_P_of_lt {m : aspis_core.field.M31} (hm : m.val < 2147483647) :
    (m % aspis_core.field.P : Result U32) = ok m := by
  have hP : aspis_core.field.P = 2147483647#u32 := by
    unfold aspis_core.field.P; rfl
  rw [hP]
  have hne : ((2147483647#u32).val != 0) = true := by decide
  change UScalar.rem m 2147483647#u32 = ok m
  simp only [UScalar.rem, hne, ↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  change m.bv.toNat % (2147483647#u32).bv.toNat = m.bv.toNat
  exact Nat.mod_eq_of_lt hm

theorem wideExact_from_qm31_of_canon {q : aspis_core.field.QM31} (hq : PVQM31.CanonQM31 q) :
    aspis_core.field.wide_exact.WideExact.from_qm31 q = ok (wideExactOfQM31 q) := by
  unfold aspis_core.field.wide_exact.WideExact.from_qm31
    aspis_core.field.wide_exact.canonical_qm31
    aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
  simp only [u32_rem_P_of_lt hq.1.1, u32_rem_P_of_lt hq.1.2,
    u32_rem_P_of_lt hq.2.1, u32_rem_P_of_lt hq.2.2, bind_tc_ok, bind_ok]
  rfl

theorem wideExact_from_m31_of_canon {m : aspis_core.field.M31} (hm : m.val < 2147483647) :
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 m =
      ok (wideExactOfM31 m) := by
  unfold aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.CM31.from_m31
    aspis_core.field.QM31.from_cm31
  simp only [u32_rem_P_of_lt hm, bind_tc_ok, bind_ok]
  have hcanon : PVQM31.CanonQM31
      { c0 := { a := m, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO } := by
    refine ⟨⟨hm, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [PVQM31.CanonM31, aspis_core.field.M31.ZERO]
    · simp [PVQM31.CanonM31, aspis_core.field.CM31.ZERO]
    · simp [PVQM31.CanonM31, aspis_core.field.CM31.ZERO]
  exact wideExact_from_qm31_of_canon hcanon

theorem wideExactEqE5_of_m31 {m : aspis_core.field.M31} (hm : m.val < 2147483647) :
    wideExactEqE5 (wideExactOfM31 m) (m31ToE5 m) := by
  intro k
  fin_cases k
  · simp [wideExactOfM31, PTOP.R2L.Facts.wideExactLimb, m31ToE5, PVSim.Causal.f4, Nat.mod_eq_of_lt hm]
  · simp [wideExactOfM31, PTOP.R2L.Facts.wideExactLimb, m31ToE5, aspis_core.field.M31.ZERO]
  · simp [wideExactOfM31, PTOP.R2L.Facts.wideExactLimb, m31ToE5, aspis_core.field.CM31.ZERO]
  · simp [wideExactOfM31, PTOP.R2L.Facts.wideExactLimb, m31ToE5, aspis_core.field.CM31.ZERO]
  · simp [wideExactOfM31, PTOP.R2L.Facts.wideExactLimb, m31ToE5, aspis_core.field.QM31.ZERO]
  · simp [wideExactOfM31, PTOP.R2L.Facts.wideExactLimb, m31ToE5, aspis_core.field.QM31.ZERO]
  · simp [wideExactOfM31, PTOP.R2L.Facts.wideExactLimb, m31ToE5, aspis_core.field.QM31.ZERO]
  · simp [wideExactOfM31, PTOP.R2L.Facts.wideExactLimb, m31ToE5, aspis_core.field.QM31.ZERO]

theorem wideExactEqE5_of_qm31 {q : aspis_core.field.QM31} (hq : PVQM31.CanonQM31 q) :
    wideExactEqE5 (wideExactOfQM31 q) (qm31ToE5 q) := by
  intro k
  fin_cases k
  · simp [wideExactOfQM31, PTOP.R2L.Facts.wideExactLimb, qm31ToE5, PVSim.Causal.f4, Nat.mod_eq_of_lt hq.1.1]
  · simp [wideExactOfQM31, PTOP.R2L.Facts.wideExactLimb, qm31ToE5, PVSim.Causal.f4, Nat.mod_eq_of_lt hq.1.2]
  · simp [wideExactOfQM31, PTOP.R2L.Facts.wideExactLimb, qm31ToE5, PVSim.Causal.f4, Nat.mod_eq_of_lt hq.2.1]
  · simp [wideExactOfQM31, PTOP.R2L.Facts.wideExactLimb, qm31ToE5, PVSim.Causal.f4, Nat.mod_eq_of_lt hq.2.2]
  · simp [wideExactOfQM31, PTOP.R2L.Facts.wideExactLimb, qm31ToE5, aspis_core.field.QM31.ZERO]
  · simp [wideExactOfQM31, PTOP.R2L.Facts.wideExactLimb, qm31ToE5, aspis_core.field.QM31.ZERO]
  · simp [wideExactOfQM31, PTOP.R2L.Facts.wideExactLimb, qm31ToE5, aspis_core.field.QM31.ZERO]
  · simp [wideExactOfQM31, PTOP.R2L.Facts.wideExactLimb, qm31ToE5, aspis_core.field.QM31.ZERO]

private theorem list_eq_of_getElem!_eq {α : Type} [Inhabited α] {l1 l2 : List α}
    (hlen : l1.length = l2.length) (hget : ∀ i, i < l1.length → l1[i]! = l2[i]!) :
    l1 = l2 :=
  List.ext_getElem hlen fun i hi1 hi2 => by
    rw [← getElem!_pos l1 i hi1, ← getElem!_pos l2 i hi2]
    exact hget i hi1

private theorem array_set_val_s57 {α : Type} {n : Usize} (a : Aeneas.Std.Array α n) (i : Usize) (x : α) :
    (Aeneas.Std.Array.set a i x).val = a.val.set i.val x := by
  simp only [Aeneas.Std.Array.set, Array.from_val]

theorem write_base_eq (platform : I1.PlatformWord64)
    (out : WideLane) (v : Array aspis_core.field.M31 1024#usize)
    (hcanon : ∀ r, r < 1024 → (v.val[r]!).val < 2147483647) :
    prover.write_base out v = ok (wideLaneOfM31 v) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have hv_len : v.val.length = 1024 := by simpa [h1024] using v.property
  have hloop : ∀ (rem : Nat) (cur : WideLane) (row : Usize),
      row.val + rem = 1024 →
      (∀ r, r < row.val → cur.val[r]! = wideExactOfM31 (v.val[r]!)) →
      prover.write_base_loop cur v row = ok (wideLaneOfM31 v) := by
    intro rem
    induction rem with
    | zero =>
      intro cur row hrem hinv
      have hnot : ¬ (row < 1024#usize) := by
        intro h; change row.val < (1024#usize).val at h; omega
      have hbody : prover.write_base_loop.body v cur row = ok (.done cur) := by
        unfold prover.write_base_loop.body
        simp [hnot]
      unfold prover.write_base_loop
      rw [loop.eq_def]
      dsimp only
      rw [hbody, bind_ok]
      have hcl : cur.val.length = 1024 := by simpa [h1024] using cur.property
      have hwl : (wideLaneOfM31 v).val.length = 1024 := by
        simpa [h1024] using (wideLaneOfM31 v).property
      have hval : cur.val = (wideLaneOfM31 v).val :=
        list_eq_of_getElem!_eq (by omega) fun i hi => by
          have hi1024 : i < 1024 := by omega
          exact (hinv i (by omega)).trans (wideLaneOfM31_getElem! v hi1024).symm
      exact congrArg ok (Aeneas.Std.Array.ext cur (wideLaneOfM31 v) hval)
    | succ rem ih =>
      intro cur row hrem hinv
      have hlt : row < 1024#usize := by
        change row.val < (1024#usize).val; omega
      have hrow_lt : row.val < 1024 := by omega
      have hcur_len : cur.val.length = 1024 := by simpa [h1024] using cur.property
      have hget : Array.index_usize v row = ok (v.val[row.val]!) := by
        have hltv : row.val < v.val.length := by omega
        simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hltv,
          getElem!_pos v.val row.val hltv]
      have hwe : aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
          (v.val[row.val]!) = ok (wideExactOfM31 (v.val[row.val]!)) :=
        wideExact_from_m31_of_canon (hcanon row.val hrow_lt)
      have hupd : Array.update cur row (wideExactOfM31 (v.val[row.val]!)) =
          ok (Aeneas.Std.Array.set cur row (wideExactOfM31 (v.val[row.val]!))) := by
        have hltc : row.val < cur.val.length := by omega
        simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hltc]
        rfl
      have hadd : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
        usize_wrapping_add_one_x8 platform row (by omega)
      have hbody : prover.write_base_loop.body v cur row =
          ok (.cont (Aeneas.Std.Array.set cur row (wideExactOfM31 (v.val[row.val]!)),
            Usize.wrapping_add row 1#usize)) := by
        unfold prover.write_base_loop.body
        simp only [hlt, ↓reduceIte, hget, hwe, hupd, lift, bind_ok]
      unfold prover.write_base_loop
      rw [loop.eq_def]
      dsimp only
      rw [hbody, bind_ok]
      change prover.write_base_loop
        (Aeneas.Std.Array.set cur row (wideExactOfM31 (v.val[row.val]!))) v
        (Usize.wrapping_add row 1#usize) = ok (wideLaneOfM31 v)
      apply ih (Aeneas.Std.Array.set cur row (wideExactOfM31 (v.val[row.val]!)))
        (Usize.wrapping_add row 1#usize) (by omega)
      intro r hr
      rw [array_set_val_s57, getElem!_pos _ r (by rw [List.length_set, hcur_len]; omega)]
      by_cases heq : r = row.val
      · subst heq
        exact List.getElem_set_self (by rw [List.length_set, hcur_len]; omega)
      · rw [List.getElem_set_ne (by omega : row.val ≠ r)]
        have hprev := hinv r (by omega)
        rw [getElem!_pos cur.val r (by omega)] at hprev
        exact hprev
  unfold prover.write_base
  exact hloop 1024 out 0#usize (by rw [h0v]) (fun r hr => by rw [h0v] at hr; omega)

theorem write_extension_eq (platform : I1.PlatformWord64)
    (out : WideLane) (v : Array aspis_core.field.QM31 1024#usize)
    (hcanon : ∀ r, r < 1024 → PVQM31.CanonQM31 (v.val[r]!)) :
    prover.write_extension out v = ok (wideLaneOfQM31 v) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have hv_len : v.val.length = 1024 := by simpa [h1024] using v.property
  have hloop : ∀ (rem : Nat) (cur : WideLane) (row : Usize),
      row.val + rem = 1024 →
      (∀ r, r < row.val → cur.val[r]! = wideExactOfQM31 (v.val[r]!)) →
      prover.write_extension_loop cur v row = ok (wideLaneOfQM31 v) := by
    intro rem
    induction rem with
    | zero =>
      intro cur row hrem hinv
      have hnot : ¬ (row < 1024#usize) := by
        intro h; change row.val < (1024#usize).val at h; omega
      have hbody : prover.write_extension_loop.body v cur row = ok (.done cur) := by
        unfold prover.write_extension_loop.body
        simp [hnot]
      unfold prover.write_extension_loop
      rw [loop.eq_def]
      dsimp only
      rw [hbody, bind_ok]
      have hcl : cur.val.length = 1024 := by simpa [h1024] using cur.property
      have hwl : (wideLaneOfQM31 v).val.length = 1024 := by
        simpa [h1024] using (wideLaneOfQM31 v).property
      have hval : cur.val = (wideLaneOfQM31 v).val :=
        list_eq_of_getElem!_eq (by omega) fun i hi => by
          have hi1024 : i < 1024 := by omega
          exact (hinv i (by omega)).trans (wideLaneOfQM31_getElem! v hi1024).symm
      exact congrArg ok (Aeneas.Std.Array.ext cur (wideLaneOfQM31 v) hval)
    | succ rem ih =>
      intro cur row hrem hinv
      have hlt : row < 1024#usize := by
        change row.val < (1024#usize).val; omega
      have hrow_lt : row.val < 1024 := by omega
      have hcur_len : cur.val.length = 1024 := by simpa [h1024] using cur.property
      have hget : Array.index_usize v row = ok (v.val[row.val]!) := by
        have hltv : row.val < v.val.length := by omega
        simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hltv,
          getElem!_pos v.val row.val hltv]
      have hwe : aspis_core.field.wide_exact.WideExact.from_qm31 (v.val[row.val]!) =
          ok (wideExactOfQM31 (v.val[row.val]!)) :=
        wideExact_from_qm31_of_canon (hcanon row.val hrow_lt)
      have hupd : Array.update cur row (wideExactOfQM31 (v.val[row.val]!)) =
          ok (Aeneas.Std.Array.set cur row (wideExactOfQM31 (v.val[row.val]!))) := by
        have hltc : row.val < cur.val.length := by omega
        simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hltc]
        rfl
      have hadd : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
        usize_wrapping_add_one_x8 platform row (by omega)
      have hbody : prover.write_extension_loop.body v cur row =
          ok (.cont (Aeneas.Std.Array.set cur row (wideExactOfQM31 (v.val[row.val]!)),
            Usize.wrapping_add row 1#usize)) := by
        unfold prover.write_extension_loop.body
        simp only [hlt, ↓reduceIte, hget, hwe, hupd, lift, bind_ok]
      unfold prover.write_extension_loop
      rw [loop.eq_def]
      dsimp only
      rw [hbody, bind_ok]
      change prover.write_extension_loop
        (Aeneas.Std.Array.set cur row (wideExactOfQM31 (v.val[row.val]!))) v
        (Usize.wrapping_add row 1#usize) = ok (wideLaneOfQM31 v)
      apply ih (Aeneas.Std.Array.set cur row (wideExactOfQM31 (v.val[row.val]!)))
        (Usize.wrapping_add row 1#usize) (by omega)
      intro r hr
      rw [array_set_val_s57, getElem!_pos _ r (by rw [List.length_set, hcur_len]; omega)]
      by_cases heq : r = row.val
      · subst heq
        exact List.getElem_set_self (by rw [List.length_set, hcur_len]; omega)
      · rw [List.getElem_set_ne (by omega : row.val ≠ r)]
        have hprev := hinv r (by omega)
        rw [getElem!_pos cur.val r (by omega)] at hprev
        exact hprev
  unfold prover.write_extension
  exact hloop 1024 out 0#usize (by rw [h0v]) (fun r hr => by rw [h0v] at hr; omega)

/-! ## 4. Exact `prover.write_c1_columns` (Opaque-Step, Zero Exponential Unfolding) -/

private theorem slice_set_val_s57 {α : Type} (s : Slice α) (i : Usize) (x : α) :
    (Slice.set s i x).val = s.val.set i.val x := by
  simp [Slice.set, Slice.setAtNat]

private theorem slice_index_mut_usize_ok_s57 {α : Type} [Inhabited α]
    (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_mut_usize s i = ok (s.val[i.val]!, Slice.set s i) := by
  unfold Slice.index_mut_usize
  have hget : Slice.index_usize s i = ok (s.val[i.val]!) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem hi, getElem!_pos s.val i.val hi]
  rw [hget, bind_tc_ok]

private theorem slice_set_spec_29 (s : Slice WideLane) (u : Usize) (x : WideLane)
    (hs : s.val.length = 29) (hu : u.val < 29) :
    ∃ s' : Slice WideLane,
      s' = Slice.set s u x ∧
      s'.val.length = 29 ∧
      ∀ j, j < 29 → s'.val[j]! = if j = u.val then x else s.val[j]! := by
  refine ⟨Slice.set s u x, rfl, ?_, ?_⟩
  · rw [slice_set_val_s57, List.length_set, hs]
  · intro j hj
    rw [slice_set_val_s57, getElem!_pos _ j (by rw [List.length_set, hs]; exact hj)]
    by_cases heq : j = u.val
    · subst heq
      simp only [↓reduceIte]
      exact List.getElem_set_self (by rw [List.length_set, hs]; exact hu)
    · simp only [heq, ↓reduceIte]
      rw [List.getElem_set_ne (Ne.symm heq)]
      exact (getElem!_pos s.val j (by rw [hs]; exact hj)).symm

/-- Exact deterministic specification of `prover.write_c1_columns` on canonical C1 columns and `d`. -/
theorem write_c1_columns_total (platform : I1.PlatformWord64)
    (messages : Slice WideLane) (hmsgs : messages.val.length = 29)
    (cols : Array host_semantic.Column 27#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (hcols_base : ∀ i, i < 26 → ∃ a : Array aspis_core.field.M31 1024#usize,
      cols.val[i]! = host_semantic.Column.Base a ∧
      ∀ r, r < 1024 → (a.val[r]!).val < 2147483647)
    (hcol26 : cols.val[26]! = host_semantic.Column.Extension d)
    (hd_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 (d.val[r]!)) :
    ∃ messages1 : Slice WideLane,
      prover.write_c1_columns messages cols = ok messages1 ∧
      messages1.val.length = 29 ∧
      (∀ i (hi : i < 26) (a : Array aspis_core.field.M31 1024#usize),
        cols.val[i]! = host_semantic.Column.Base a →
        messages1.val[i]! = wideLaneOfM31 a) ∧
      messages1.val[26]! = messages.val[26]! ∧
      messages1.val[27]! = messages.val[27]! ∧
      messages1.val[28]! = wideLaneOfQM31 d := by
  have h27 : (27#usize).val = 27 := rfl
  have hclen : cols.val.length = 27 := by simpa [h27] using cols.property
  have hstep_b : ∀ (m : Slice WideLane) (n : Nat) (u : Usize) (hu : u.val = n) (hn : n < 26)
      (hm : m.val.length = 29)
      (hprev : ∀ i, i < n → ∀ a : Array aspis_core.field.M31 1024#usize,
        cols.val[i]! = host_semantic.Column.Base a → m.val[i]! = wideLaneOfM31 a)
      (h26 : m.val[26]! = messages.val[26]!) (h27_m : m.val[27]! = messages.val[27]!),
      ∃ (a : Array aspis_core.field.M31 1024#usize) (m' : Slice WideLane),
        cols.val[n]! = host_semantic.Column.Base a ∧
        m'.val.length = 29 ∧
        (∀ i, i < n + 1 → ∀ a' : Array aspis_core.field.M31 1024#usize,
          cols.val[i]! = host_semantic.Column.Base a' → m'.val[i]! = wideLaneOfM31 a') ∧
        m'.val[26]! = messages.val[26]! ∧
        m'.val[27]! = messages.val[27]! ∧
        Slice.index_mut_usize m u = ok (m.val[u.val]!, Slice.set m u) ∧
        Array.index_usize cols u = ok (host_semantic.Column.Base a) ∧
        prover.write_column (m.val[u.val]!) (host_semantic.Column.Base a) = ok (wideLaneOfM31 a) ∧
        Slice.set m u (wideLaneOfM31 a) = m' := by
    intro m n u hu hn hm hprev h26 h27_m
    obtain ⟨a, ha, ha_canon⟩ := hcols_base n hn
    obtain ⟨m', hm'_eq, hm'_len, hm'_get⟩ := slice_set_spec_29 m u (wideLaneOfM31 a) hm (by omega)
    refine ⟨a, m', ha, hm'_len, ?_, ?_, ?_, ?_, ?_, ?_, hm'_eq.symm⟩
    · intro i hi a' ha'
      rw [hm'_get i (by omega), hu]
      by_cases heq : i = n
      · subst heq
        simp only [↓reduceIte]
        have h' : a' = a := host_semantic.Column.Base.inj (ha'.symm.trans ha)
        rw [h']
      · simp only [heq, ↓reduceIte]
        exact hprev i (by omega) a' ha'
    · rw [hm'_get 26 (by omega), hu, ite_eq_right (by omega), h26]
    · rw [hm'_get 27 (by omega), hu, ite_eq_right (by omega), h27_m]
    · exact slice_index_mut_usize_ok_s57 m u (by omega)
    · have hlt : u.val < cols.val.length := by omega
      have hget : cols.val[u.val]! = host_semantic.Column.Base a := by rw [hu]; exact ha
      rw [← hget]
      simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
        getElem!_pos cols.val u.val hlt]
    · unfold prover.write_column
      exact write_base_eq platform (m.val[u.val]!) a ha_canon
  obtain ⟨_, m1, _, hl1, hp1, h26_1, h27_1, hm0, hc0, hw0, he0⟩ :=
    hstep_b messages 0 0#usize rfl (by omega) hmsgs (fun _ h => by omega) rfl rfl
  obtain ⟨_, m2, _, hl2, hp2, h26_2, h27_2, hm1, hc1, hw1, he1⟩ :=
    hstep_b m1 1 1#usize rfl (by omega) hl1 hp1 h26_1 h27_1
  obtain ⟨_, m3, _, hl3, hp3, h26_3, h27_3, hm2, hc2, hw2, he2⟩ :=
    hstep_b m2 2 2#usize rfl (by omega) hl2 hp2 h26_2 h27_2
  obtain ⟨_, m4, _, hl4, hp4, h26_4, h27_4, hm3, hc3, hw3, he3⟩ :=
    hstep_b m3 3 3#usize rfl (by omega) hl3 hp3 h26_3 h27_3
  obtain ⟨_, m5, _, hl5, hp5, h26_5, h27_5, hm4, hc4, hw4, he4⟩ :=
    hstep_b m4 4 4#usize rfl (by omega) hl4 hp4 h26_4 h27_4
  obtain ⟨_, m6, _, hl6, hp6, h26_6, h27_6, hm5, hc5, hw5, he5⟩ :=
    hstep_b m5 5 5#usize rfl (by omega) hl5 hp5 h26_5 h27_5
  obtain ⟨_, m7, _, hl7, hp7, h26_7, h27_7, hm6, hc6, hw6, he6⟩ :=
    hstep_b m6 6 6#usize rfl (by omega) hl6 hp6 h26_6 h27_6
  obtain ⟨_, m8, _, hl8, hp8, h26_8, h27_8, hm7, hc7, hw7, he7⟩ :=
    hstep_b m7 7 7#usize rfl (by omega) hl7 hp7 h26_7 h27_7
  obtain ⟨_, m9, _, hl9, hp9, h26_9, h27_9, hm8, hc8, hw8, he8⟩ :=
    hstep_b m8 8 8#usize rfl (by omega) hl8 hp8 h26_8 h27_8
  obtain ⟨_, m10, _, hl10, hp10, h26_10, h27_10, hm9, hc9, hw9, he9⟩ :=
    hstep_b m9 9 9#usize rfl (by omega) hl9 hp9 h26_9 h27_9
  obtain ⟨_, m11, _, hl11, hp11, h26_11, h27_11, hm10, hc10, hw10, he10⟩ :=
    hstep_b m10 10 10#usize rfl (by omega) hl10 hp10 h26_10 h27_10
  obtain ⟨_, m12, _, hl12, hp12, h26_12, h27_12, hm11, hc11, hw11, he11⟩ :=
    hstep_b m11 11 11#usize rfl (by omega) hl11 hp11 h26_11 h27_11
  obtain ⟨_, m13, _, hl13, hp13, h26_13, h27_13, hm12, hc12, hw12, he12⟩ :=
    hstep_b m12 12 12#usize rfl (by omega) hl12 hp12 h26_12 h27_12
  obtain ⟨_, m14, _, hl14, hp14, h26_14, h27_14, hm13, hc13, hw13, he13⟩ :=
    hstep_b m13 13 13#usize rfl (by omega) hl13 hp13 h26_13 h27_13
  obtain ⟨_, m15, _, hl15, hp15, h26_15, h27_15, hm14, hc14, hw14, he14⟩ :=
    hstep_b m14 14 14#usize rfl (by omega) hl14 hp14 h26_14 h27_14
  obtain ⟨_, m16, _, hl16, hp16, h26_16, h27_16, hm15, hc15, hw15, he15⟩ :=
    hstep_b m15 15 15#usize rfl (by omega) hl15 hp15 h26_15 h27_15
  obtain ⟨_, m17, _, hl17, hp17, h26_17, h27_17, hm16, hc16, hw16, he16⟩ :=
    hstep_b m16 16 16#usize rfl (by omega) hl16 hp16 h26_16 h27_16
  obtain ⟨_, m18, _, hl18, hp18, h26_18, h27_18, hm17, hc17, hw17, he17⟩ :=
    hstep_b m17 17 17#usize rfl (by omega) hl17 hp17 h26_17 h27_17
  obtain ⟨_, m19, _, hl19, hp19, h26_19, h27_19, hm18, hc18, hw18, he18⟩ :=
    hstep_b m18 18 18#usize rfl (by omega) hl18 hp18 h26_18 h27_18
  obtain ⟨_, m20, _, hl20, hp20, h26_20, h27_20, hm19, hc19, hw19, he19⟩ :=
    hstep_b m19 19 19#usize rfl (by omega) hl19 hp19 h26_19 h27_19
  obtain ⟨_, m21, _, hl21, hp21, h26_21, h27_21, hm20, hc20, hw20, he20⟩ :=
    hstep_b m20 20 20#usize rfl (by omega) hl20 hp20 h26_20 h27_20
  obtain ⟨_, m22, _, hl22, hp22, h26_22, h27_22, hm21, hc21, hw21, he21⟩ :=
    hstep_b m21 21 21#usize rfl (by omega) hl21 hp21 h26_21 h27_21
  obtain ⟨_, m23, _, hl23, hp23, h26_23, h27_23, hm22, hc22, hw22, he22⟩ :=
    hstep_b m22 22 22#usize rfl (by omega) hl22 hp22 h26_22 h27_22
  obtain ⟨_, m24, _, hl24, hp24, h26_24, h27_24, hm23, hc23, hw23, he23⟩ :=
    hstep_b m23 23 23#usize rfl (by omega) hl23 hp23 h26_23 h27_23
  obtain ⟨_, m25, _, hl25, hp25, h26_25, h27_25, hm24, hc24, hw24, he24⟩ :=
    hstep_b m24 24 24#usize rfl (by omega) hl24 hp24 h26_24 h27_24
  obtain ⟨_, m26, _, hl26, hp26, h26_26, h27_26, hm25, hc25, hw25, he25⟩ :=
    hstep_b m25 25 25#usize rfl (by omega) hl25 hp25 h26_25 h27_25
  have h28v : (28#usize).val = 28 := rfl
  have h26v : (26#usize).val = 26 := rfl
  obtain ⟨m27, hm27_eq, hl27, hm27_get⟩ :=
    slice_set_spec_29 m26 28#usize (wideLaneOfQM31 d) hl26 (by omega)
  have hm26 : Slice.index_mut_usize m26 28#usize = ok (m26.val[(28#usize).val]!, Slice.set m26 28#usize) :=
    slice_index_mut_usize_ok_s57 m26 28#usize (by omega)
  have hc26 : Array.index_usize cols 26#usize = ok (host_semantic.Column.Extension d) := by
    have hlt : (26#usize).val < cols.val.length := by omega
    have hget : cols.val[(26#usize).val]! = host_semantic.Column.Extension d := by rw [h26v]; exact hcol26
    rw [← hget]
    simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos cols.val (26#usize).val hlt]
  have hw26 : prover.write_column (m26.val[(28#usize).val]!) (host_semantic.Column.Extension d) =
      ok (wideLaneOfQM31 d) := by
    unfold prover.write_column
    exact write_extension_eq platform (m26.val[(28#usize).val]!) d hd_canon
  refine ⟨m27, ?_, hl27, ?_, ?_, ?_, ?_⟩
  · unfold prover.write_c1_columns
    rw [pair_bind_ok_s57 hm0, hc0, bind_ok, hw0, bind_ok, he0,
        pair_bind_ok_s57 hm1, hc1, bind_ok, hw1, bind_ok, he1,
        pair_bind_ok_s57 hm2, hc2, bind_ok, hw2, bind_ok, he2,
        pair_bind_ok_s57 hm3, hc3, bind_ok, hw3, bind_ok, he3,
        pair_bind_ok_s57 hm4, hc4, bind_ok, hw4, bind_ok, he4,
        pair_bind_ok_s57 hm5, hc5, bind_ok, hw5, bind_ok, he5,
        pair_bind_ok_s57 hm6, hc6, bind_ok, hw6, bind_ok, he6,
        pair_bind_ok_s57 hm7, hc7, bind_ok, hw7, bind_ok, he7,
        pair_bind_ok_s57 hm8, hc8, bind_ok, hw8, bind_ok, he8,
        pair_bind_ok_s57 hm9, hc9, bind_ok, hw9, bind_ok, he9,
        pair_bind_ok_s57 hm10, hc10, bind_ok, hw10, bind_ok, he10,
        pair_bind_ok_s57 hm11, hc11, bind_ok, hw11, bind_ok, he11,
        pair_bind_ok_s57 hm12, hc12, bind_ok, hw12, bind_ok, he12,
        pair_bind_ok_s57 hm13, hc13, bind_ok, hw13, bind_ok, he13,
        pair_bind_ok_s57 hm14, hc14, bind_ok, hw14, bind_ok, he14,
        pair_bind_ok_s57 hm15, hc15, bind_ok, hw15, bind_ok, he15,
        pair_bind_ok_s57 hm16, hc16, bind_ok, hw16, bind_ok, he16,
        pair_bind_ok_s57 hm17, hc17, bind_ok, hw17, bind_ok, he17,
        pair_bind_ok_s57 hm18, hc18, bind_ok, hw18, bind_ok, he18,
        pair_bind_ok_s57 hm19, hc19, bind_ok, hw19, bind_ok, he19,
        pair_bind_ok_s57 hm20, hc20, bind_ok, hw20, bind_ok, he20,
        pair_bind_ok_s57 hm21, hc21, bind_ok, hw21, bind_ok, he21,
        pair_bind_ok_s57 hm22, hc22, bind_ok, hw22, bind_ok, he22,
        pair_bind_ok_s57 hm23, hc23, bind_ok, hw23, bind_ok, he23,
        pair_bind_ok_s57 hm24, hc24, bind_ok, hw24, bind_ok, he24,
        pair_bind_ok_s57 hm25, hc25, bind_ok, hw25, bind_ok, he25,
        pair_bind_ok_s57 hm26, hc26, bind_ok, hw26, bind_ok, ← hm27_eq]
  · intro i hi a ha
    rw [hm27_get i (by omega), h28v, ite_eq_right (by omega)]
    exact hp26 i hi a ha
  · rw [hm27_get 26 (by omega), h28v, ite_eq_right (by omega), h26_26]
  · rw [hm27_get 27 (by omega), h28v, ite_eq_right (by omega), h27_26]
  · rw [hm27_get 28 (by omega), h28v, if_pos rfl]

#print axioms encode_lanes_c2_eq_of_lane_agree
#print axioms as_rows_eq
#print axioms first_columns_eq
#print axioms write_base_eq
#print axioms write_extension_eq
#print axioms write_c1_columns_total

end PTOP.R2L.S57
end
