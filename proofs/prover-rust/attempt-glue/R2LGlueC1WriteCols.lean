import R2LGlueC1Write

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.R2L.S57 PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

local instance : Inhabited host_semantic.Column :=
  ⟨.Base (Array.repeat 1024#usize aspis_core.field.M31.ZERO)⟩

private theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by simp [bind_ok]

theorem write_c1_columns_eq (platform : I1.PlatformWord64)
    (msgs0 : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hmsgs0_len : msgs0.val.length = 29)
    (first : Array host_semantic.Column 27#usize)
    (c1_arrs : Fin 26 → Array aspis_core.field.M31 1024#usize)
    (hfirst_base : ∀ l : Fin 26, first.val[l.val]! = .Base (c1_arrs l))
    (hc1_can : ∀ l : Fin 26, ∀ r, r < 1024 → CanonM31 (c1_arrs l).val[r]!)
    (d_arr : Array aspis_core.field.QM31 1024#usize)
    (hfirst_ext : first.val[26]! = .Extension d_arr)
    (hd_can : ∀ r, r < 1024 → PVQM31.CanonQM31 d_arr.val[r]!)
    (s1 : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hw : prover.write_c1_columns msgs0 first = ok s1) :
    s1.val.length = 29 ∧
    (∀ l : Fin 26, ∀ r, r < 1024 → ((s1.val[l.val]!).val[r]!).c0.c0.a = (c1_arrs l).val[r]!) ∧
    (∀ r, r < 1024 → ((s1.val[28]!).val[r]!).c0 = d_arr.val[r]!) := by
  have h27v : (27#usize).val = 27 := rfl
  have hflen : first.val.length = 27 := by simp [h27v]
  have hbase_eq : ∀ (msgs : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (k : Usize) (kn : Nat) (hkv : k.val = kn) (hk : kn < 26) (hm_len : msgs.val.length = 29),
      ∃ (a0 : Array aspis_core.field.wide_exact.WideExact 1024#usize)
        (back : Array aspis_core.field.wide_exact.WideExact 1024#usize →
          Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
        (a1 : Array aspis_core.field.wide_exact.WideExact 1024#usize),
        Slice.index_mut_usize msgs k = ok (a0, back) ∧
        Array.index_usize first k = ok (.Base (c1_arrs ⟨kn, hk⟩)) ∧
        prover.write_column a0 (.Base (c1_arrs ⟨kn, hk⟩)) = ok a1 ∧
        (back a1).val.length = 29 ∧
        (∀ r, r < 1024 → (((back a1).val[kn]!).val[r]!).c0.c0.a = (c1_arrs ⟨kn, hk⟩).val[r]!) ∧
        (∀ j, j < 29 → j ≠ kn → (back a1).val[j]! = msgs.val[j]!) := by
    intro msgs k kn hkv hk hm_len
    obtain ⟨⟨a0, back⟩, hmut, _, hback⟩ := I2.spec_to_ok29
      (Slice.index_mut_usize_spec msgs k (by change k.val < msgs.val.length; omega))
    obtain ⟨c, hidx, hcv⟩ := I2.spec_to_ok29
      (Array.index_usize_spec first k (by change k.val < first.val.length; omega))
    have hc_eq : c = .Base (c1_arrs ⟨kn, hk⟩) := by
      rw [hcv, ← getElem!_pos first.val k.val (by omega), hkv, hfirst_base ⟨kn, hk⟩]
    rw [hc_eq] at hidx
    obtain ⟨a1, hwb, hwb_v⟩ := write_base_ok platform a0 (c1_arrs ⟨kn, hk⟩) (hc1_can ⟨kn, hk⟩)
    have hval : (back a1).val = msgs.val.set kn a1 := by rw [hback, Slice.set_val_eq, hkv]
    refine ⟨a0, back, a1, hmut, hidx, hwb, by rw [hval, List.length_set, hm_len], fun r hr => ?_, fun j hj hne => ?_⟩
    · rw [hval, getElem!_pos (msgs.val.set kn a1) kn (by rw [List.length_set]; omega), List.getElem_set_self]
      exact hwb_v r hr
    · rw [hval, getElem!_pos (msgs.val.set kn a1) j (by rw [List.length_set]; omega),
          List.getElem_set_ne (Ne.symm hne), ← getElem!_pos msgs.val j (by omega)]
  unfold prover.write_c1_columns at hw
  dsimp only [letFun] at hw
  obtain ⟨_, b0, x0, e1, e2, e3, hm1l, hm1v, hm1p⟩ := hbase_eq msgs0 0#usize 0 rfl (by omega) hmsgs0_len
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m1 := b0 x0
  obtain ⟨_, b1, x1, e1, e2, e3, hm2l, hm2v, hm2p⟩ := hbase_eq m1 1#usize 1 rfl (by omega) hm1l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m2 := b1 x1
  obtain ⟨_, b2, x2, e1, e2, e3, hm3l, hm3v, hm3p⟩ := hbase_eq m2 2#usize 2 rfl (by omega) hm2l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m3 := b2 x2
  obtain ⟨_, b3, x3, e1, e2, e3, hm4l, hm4v, hm4p⟩ := hbase_eq m3 3#usize 3 rfl (by omega) hm3l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m4 := b3 x3
  obtain ⟨_, b4, x4, e1, e2, e3, hm5l, hm5v, hm5p⟩ := hbase_eq m4 4#usize 4 rfl (by omega) hm4l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m5 := b4 x4
  obtain ⟨_, b5, x5, e1, e2, e3, hm6l, hm6v, hm6p⟩ := hbase_eq m5 5#usize 5 rfl (by omega) hm5l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m6 := b5 x5
  obtain ⟨_, b6, x6, e1, e2, e3, hm7l, hm7v, hm7p⟩ := hbase_eq m6 6#usize 6 rfl (by omega) hm6l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m7 := b6 x6
  obtain ⟨_, b7, x7, e1, e2, e3, hm8l, hm8v, hm8p⟩ := hbase_eq m7 7#usize 7 rfl (by omega) hm7l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m8 := b7 x7
  obtain ⟨_, b8, x8, e1, e2, e3, hm9l, hm9v, hm9p⟩ := hbase_eq m8 8#usize 8 rfl (by omega) hm8l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m9 := b8 x8
  obtain ⟨_, b9, x9, e1, e2, e3, hm10l, hm10v, hm10p⟩ := hbase_eq m9 9#usize 9 rfl (by omega) hm9l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m10 := b9 x9
  obtain ⟨_, b10, x10, e1, e2, e3, hm11l, hm11v, hm11p⟩ := hbase_eq m10 10#usize 10 rfl (by omega) hm10l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m11 := b10 x10
  obtain ⟨_, b11, x11, e1, e2, e3, hm12l, hm12v, hm12p⟩ := hbase_eq m11 11#usize 11 rfl (by omega) hm11l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m12 := b11 x11
  obtain ⟨_, b12, x12, e1, e2, e3, hm13l, hm13v, hm13p⟩ := hbase_eq m12 12#usize 12 rfl (by omega) hm12l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m13 := b12 x12
  obtain ⟨_, b13, x13, e1, e2, e3, hm14l, hm14v, hm14p⟩ := hbase_eq m13 13#usize 13 rfl (by omega) hm13l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m14 := b13 x13
  obtain ⟨_, b14, x14, e1, e2, e3, hm15l, hm15v, hm15p⟩ := hbase_eq m14 14#usize 14 rfl (by omega) hm14l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m15 := b14 x14
  obtain ⟨_, b15, x15, e1, e2, e3, hm16l, hm16v, hm16p⟩ := hbase_eq m15 15#usize 15 rfl (by omega) hm15l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m16 := b15 x15
  obtain ⟨_, b16, x16, e1, e2, e3, hm17l, hm17v, hm17p⟩ := hbase_eq m16 16#usize 16 rfl (by omega) hm16l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m17 := b16 x16
  obtain ⟨_, b17, x17, e1, e2, e3, hm18l, hm18v, hm18p⟩ := hbase_eq m17 17#usize 17 rfl (by omega) hm17l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m18 := b17 x17
  obtain ⟨_, b18, x18, e1, e2, e3, hm19l, hm19v, hm19p⟩ := hbase_eq m18 18#usize 18 rfl (by omega) hm18l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m19 := b18 x18
  obtain ⟨_, b19, x19, e1, e2, e3, hm20l, hm20v, hm20p⟩ := hbase_eq m19 19#usize 19 rfl (by omega) hm19l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m20 := b19 x19
  obtain ⟨_, b20, x20, e1, e2, e3, hm21l, hm21v, hm21p⟩ := hbase_eq m20 20#usize 20 rfl (by omega) hm20l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m21 := b20 x20
  obtain ⟨_, b21, x21, e1, e2, e3, hm22l, hm22v, hm22p⟩ := hbase_eq m21 21#usize 21 rfl (by omega) hm21l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m22 := b21 x21
  obtain ⟨_, b22, x22, e1, e2, e3, hm23l, hm23v, hm23p⟩ := hbase_eq m22 22#usize 22 rfl (by omega) hm22l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m23 := b22 x22
  obtain ⟨_, b23, x23, e1, e2, e3, hm24l, hm24v, hm24p⟩ := hbase_eq m23 23#usize 23 rfl (by omega) hm23l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m24 := b23 x23
  obtain ⟨_, b24, x24, e1, e2, e3, hm25l, hm25v, hm25p⟩ := hbase_eq m24 24#usize 24 rfl (by omega) hm24l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m25 := b24 x24
  obtain ⟨_, b25, x25, e1, e2, e3, hm26l, hm26v, hm26p⟩ := hbase_eq m25 25#usize 25 rfl (by omega) hm25l
  rw [e1, bind_ok_pair, e2, bind_ok, e3, bind_ok] at hw; set m26 := b25 x25
  -- Final step: lane 28 ← first[26] = .Extension d_arr
  have h28v : (28#usize).val = 28 := rfl
  have h26v : (26#usize).val = 26 := rfl
  obtain ⟨⟨a52, back26⟩, hmut26, _, hback26⟩ := I2.spec_to_ok29
    (Slice.index_mut_usize_spec m26 28#usize (by change (28#usize).val < m26.val.length; omega))
  obtain ⟨c26, hidx26, hc26v⟩ := I2.spec_to_ok29
    (Array.index_usize_spec first 26#usize (by change (26#usize).val < first.val.length; omega))
  have hc26_eq : c26 = .Extension d_arr := by
    rw [hc26v, ← getElem!_pos first.val (26#usize).val (by omega), h26v, hfirst_ext]
  obtain ⟨a53, hwe26, hwe26_v⟩ := write_extension_ok platform a52 d_arr hd_can
  rw [hmut26, bind_ok_pair, hidx26, bind_ok, hc26_eq, prover.write_column, hwe26, bind_ok] at hw
  have hs1_eq : back26 a53 = s1 := Result.ok_injective hw
  have hs1_val : s1.val = m26.val.set 28 a53 := by
    rw [← hs1_eq, hback26, Slice.set_val_eq, h28v]
  have hs1_len : s1.val.length = 29 := by rw [hs1_val, List.length_set, hm26l]
  have hs1_pre : ∀ j, j < 26 → s1.val[j]! = m26.val[j]! := fun j hj => by
    rw [hs1_val, getElem!_pos (m26.val.set 28 a53) j (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos m26.val j (by omega)]
  refine ⟨hs1_len, fun l r hr => ?_, fun r hr => ?_⟩
  · rcases l with ⟨lv, hlv⟩
    rw [hs1_pre lv hlv]
    match lv, hlv with
    | 0, _ => rw [hm26p 0 (by omega) (by omega), hm25p 0 (by omega) (by omega), hm24p 0 (by omega) (by omega),
        hm23p 0 (by omega) (by omega), hm22p 0 (by omega) (by omega), hm21p 0 (by omega) (by omega),
        hm20p 0 (by omega) (by omega), hm19p 0 (by omega) (by omega), hm18p 0 (by omega) (by omega),
        hm17p 0 (by omega) (by omega), hm16p 0 (by omega) (by omega), hm15p 0 (by omega) (by omega),
        hm14p 0 (by omega) (by omega), hm13p 0 (by omega) (by omega), hm12p 0 (by omega) (by omega),
        hm11p 0 (by omega) (by omega), hm10p 0 (by omega) (by omega), hm9p 0 (by omega) (by omega),
        hm8p 0 (by omega) (by omega), hm7p 0 (by omega) (by omega), hm6p 0 (by omega) (by omega),
        hm5p 0 (by omega) (by omega), hm4p 0 (by omega) (by omega), hm3p 0 (by omega) (by omega),
        hm2p 0 (by omega) (by omega)]; exact hm1v r hr
    | 1, _ => rw [hm26p 1 (by omega) (by omega), hm25p 1 (by omega) (by omega), hm24p 1 (by omega) (by omega),
        hm23p 1 (by omega) (by omega), hm22p 1 (by omega) (by omega), hm21p 1 (by omega) (by omega),
        hm20p 1 (by omega) (by omega), hm19p 1 (by omega) (by omega), hm18p 1 (by omega) (by omega),
        hm17p 1 (by omega) (by omega), hm16p 1 (by omega) (by omega), hm15p 1 (by omega) (by omega),
        hm14p 1 (by omega) (by omega), hm13p 1 (by omega) (by omega), hm12p 1 (by omega) (by omega),
        hm11p 1 (by omega) (by omega), hm10p 1 (by omega) (by omega), hm9p 1 (by omega) (by omega),
        hm8p 1 (by omega) (by omega), hm7p 1 (by omega) (by omega), hm6p 1 (by omega) (by omega),
        hm5p 1 (by omega) (by omega), hm4p 1 (by omega) (by omega), hm3p 1 (by omega) (by omega)]; exact hm2v r hr
    | 2, _ => rw [hm26p 2 (by omega) (by omega), hm25p 2 (by omega) (by omega), hm24p 2 (by omega) (by omega),
        hm23p 2 (by omega) (by omega), hm22p 2 (by omega) (by omega), hm21p 2 (by omega) (by omega),
        hm20p 2 (by omega) (by omega), hm19p 2 (by omega) (by omega), hm18p 2 (by omega) (by omega),
        hm17p 2 (by omega) (by omega), hm16p 2 (by omega) (by omega), hm15p 2 (by omega) (by omega),
        hm14p 2 (by omega) (by omega), hm13p 2 (by omega) (by omega), hm12p 2 (by omega) (by omega),
        hm11p 2 (by omega) (by omega), hm10p 2 (by omega) (by omega), hm9p 2 (by omega) (by omega),
        hm8p 2 (by omega) (by omega), hm7p 2 (by omega) (by omega), hm6p 2 (by omega) (by omega),
        hm5p 2 (by omega) (by omega), hm4p 2 (by omega) (by omega)]; exact hm3v r hr
    | 3, _ => rw [hm26p 3 (by omega) (by omega), hm25p 3 (by omega) (by omega), hm24p 3 (by omega) (by omega),
        hm23p 3 (by omega) (by omega), hm22p 3 (by omega) (by omega), hm21p 3 (by omega) (by omega),
        hm20p 3 (by omega) (by omega), hm19p 3 (by omega) (by omega), hm18p 3 (by omega) (by omega),
        hm17p 3 (by omega) (by omega), hm16p 3 (by omega) (by omega), hm15p 3 (by omega) (by omega),
        hm14p 3 (by omega) (by omega), hm13p 3 (by omega) (by omega), hm12p 3 (by omega) (by omega),
        hm11p 3 (by omega) (by omega), hm10p 3 (by omega) (by omega), hm9p 3 (by omega) (by omega),
        hm8p 3 (by omega) (by omega), hm7p 3 (by omega) (by omega), hm6p 3 (by omega) (by omega),
        hm5p 3 (by omega) (by omega)]; exact hm4v r hr
    | 4, _ => rw [hm26p 4 (by omega) (by omega), hm25p 4 (by omega) (by omega), hm24p 4 (by omega) (by omega),
        hm23p 4 (by omega) (by omega), hm22p 4 (by omega) (by omega), hm21p 4 (by omega) (by omega),
        hm20p 4 (by omega) (by omega), hm19p 4 (by omega) (by omega), hm18p 4 (by omega) (by omega),
        hm17p 4 (by omega) (by omega), hm16p 4 (by omega) (by omega), hm15p 4 (by omega) (by omega),
        hm14p 4 (by omega) (by omega), hm13p 4 (by omega) (by omega), hm12p 4 (by omega) (by omega),
        hm11p 4 (by omega) (by omega), hm10p 4 (by omega) (by omega), hm9p 4 (by omega) (by omega),
        hm8p 4 (by omega) (by omega), hm7p 4 (by omega) (by omega), hm6p 4 (by omega) (by omega)]; exact hm5v r hr
    | 5, _ => rw [hm26p 5 (by omega) (by omega), hm25p 5 (by omega) (by omega), hm24p 5 (by omega) (by omega),
        hm23p 5 (by omega) (by omega), hm22p 5 (by omega) (by omega), hm21p 5 (by omega) (by omega),
        hm20p 5 (by omega) (by omega), hm19p 5 (by omega) (by omega), hm18p 5 (by omega) (by omega),
        hm17p 5 (by omega) (by omega), hm16p 5 (by omega) (by omega), hm15p 5 (by omega) (by omega),
        hm14p 5 (by omega) (by omega), hm13p 5 (by omega) (by omega), hm12p 5 (by omega) (by omega),
        hm11p 5 (by omega) (by omega), hm10p 5 (by omega) (by omega), hm9p 5 (by omega) (by omega),
        hm8p 5 (by omega) (by omega), hm7p 5 (by omega) (by omega)]; exact hm6v r hr
    | 6, _ => rw [hm26p 6 (by omega) (by omega), hm25p 6 (by omega) (by omega), hm24p 6 (by omega) (by omega),
        hm23p 6 (by omega) (by omega), hm22p 6 (by omega) (by omega), hm21p 6 (by omega) (by omega),
        hm20p 6 (by omega) (by omega), hm19p 6 (by omega) (by omega), hm18p 6 (by omega) (by omega),
        hm17p 6 (by omega) (by omega), hm16p 6 (by omega) (by omega), hm15p 6 (by omega) (by omega),
        hm14p 6 (by omega) (by omega), hm13p 6 (by omega) (by omega), hm12p 6 (by omega) (by omega),
        hm11p 6 (by omega) (by omega), hm10p 6 (by omega) (by omega), hm9p 6 (by omega) (by omega),
        hm8p 6 (by omega) (by omega)]; exact hm7v r hr
    | 7, _ => rw [hm26p 7 (by omega) (by omega), hm25p 7 (by omega) (by omega), hm24p 7 (by omega) (by omega),
        hm23p 7 (by omega) (by omega), hm22p 7 (by omega) (by omega), hm21p 7 (by omega) (by omega),
        hm20p 7 (by omega) (by omega), hm19p 7 (by omega) (by omega), hm18p 7 (by omega) (by omega),
        hm17p 7 (by omega) (by omega), hm16p 7 (by omega) (by omega), hm15p 7 (by omega) (by omega),
        hm14p 7 (by omega) (by omega), hm13p 7 (by omega) (by omega), hm12p 7 (by omega) (by omega),
        hm11p 7 (by omega) (by omega), hm10p 7 (by omega) (by omega), hm9p 7 (by omega) (by omega)]; exact hm8v r hr
    | 8, _ => rw [hm26p 8 (by omega) (by omega), hm25p 8 (by omega) (by omega), hm24p 8 (by omega) (by omega),
        hm23p 8 (by omega) (by omega), hm22p 8 (by omega) (by omega), hm21p 8 (by omega) (by omega),
        hm20p 8 (by omega) (by omega), hm19p 8 (by omega) (by omega), hm18p 8 (by omega) (by omega),
        hm17p 8 (by omega) (by omega), hm16p 8 (by omega) (by omega), hm15p 8 (by omega) (by omega),
        hm14p 8 (by omega) (by omega), hm13p 8 (by omega) (by omega), hm12p 8 (by omega) (by omega),
        hm11p 8 (by omega) (by omega), hm10p 8 (by omega) (by omega)]; exact hm9v r hr
    | 9, _ => rw [hm26p 9 (by omega) (by omega), hm25p 9 (by omega) (by omega), hm24p 9 (by omega) (by omega),
        hm23p 9 (by omega) (by omega), hm22p 9 (by omega) (by omega), hm21p 9 (by omega) (by omega),
        hm20p 9 (by omega) (by omega), hm19p 9 (by omega) (by omega), hm18p 9 (by omega) (by omega),
        hm17p 9 (by omega) (by omega), hm16p 9 (by omega) (by omega), hm15p 9 (by omega) (by omega),
        hm14p 9 (by omega) (by omega), hm13p 9 (by omega) (by omega), hm12p 9 (by omega) (by omega),
        hm11p 9 (by omega) (by omega)]; exact hm10v r hr
    | 10, _ => rw [hm26p 10 (by omega) (by omega), hm25p 10 (by omega) (by omega), hm24p 10 (by omega) (by omega),
        hm23p 10 (by omega) (by omega), hm22p 10 (by omega) (by omega), hm21p 10 (by omega) (by omega),
        hm20p 10 (by omega) (by omega), hm19p 10 (by omega) (by omega), hm18p 10 (by omega) (by omega),
        hm17p 10 (by omega) (by omega), hm16p 10 (by omega) (by omega), hm15p 10 (by omega) (by omega),
        hm14p 10 (by omega) (by omega), hm13p 10 (by omega) (by omega), hm12p 10 (by omega) (by omega)]; exact hm11v r hr
    | 11, _ => rw [hm26p 11 (by omega) (by omega), hm25p 11 (by omega) (by omega), hm24p 11 (by omega) (by omega),
        hm23p 11 (by omega) (by omega), hm22p 11 (by omega) (by omega), hm21p 11 (by omega) (by omega),
        hm20p 11 (by omega) (by omega), hm19p 11 (by omega) (by omega), hm18p 11 (by omega) (by omega),
        hm17p 11 (by omega) (by omega), hm16p 11 (by omega) (by omega), hm15p 11 (by omega) (by omega),
        hm14p 11 (by omega) (by omega), hm13p 11 (by omega) (by omega)]; exact hm12v r hr
    | 12, _ => rw [hm26p 12 (by omega) (by omega), hm25p 12 (by omega) (by omega), hm24p 12 (by omega) (by omega),
        hm23p 12 (by omega) (by omega), hm22p 12 (by omega) (by omega), hm21p 12 (by omega) (by omega),
        hm20p 12 (by omega) (by omega), hm19p 12 (by omega) (by omega), hm18p 12 (by omega) (by omega),
        hm17p 12 (by omega) (by omega), hm16p 12 (by omega) (by omega), hm15p 12 (by omega) (by omega),
        hm14p 12 (by omega) (by omega)]; exact hm13v r hr
    | 13, _ => rw [hm26p 13 (by omega) (by omega), hm25p 13 (by omega) (by omega), hm24p 13 (by omega) (by omega),
        hm23p 13 (by omega) (by omega), hm22p 13 (by omega) (by omega), hm21p 13 (by omega) (by omega),
        hm20p 13 (by omega) (by omega), hm19p 13 (by omega) (by omega), hm18p 13 (by omega) (by omega),
        hm17p 13 (by omega) (by omega), hm16p 13 (by omega) (by omega), hm15p 13 (by omega) (by omega)]; exact hm14v r hr
    | 14, _ => rw [hm26p 14 (by omega) (by omega), hm25p 14 (by omega) (by omega), hm24p 14 (by omega) (by omega),
        hm23p 14 (by omega) (by omega), hm22p 14 (by omega) (by omega), hm21p 14 (by omega) (by omega),
        hm20p 14 (by omega) (by omega), hm19p 14 (by omega) (by omega), hm18p 14 (by omega) (by omega),
        hm17p 14 (by omega) (by omega), hm16p 14 (by omega) (by omega)]; exact hm15v r hr
    | 15, _ => rw [hm26p 15 (by omega) (by omega), hm25p 15 (by omega) (by omega), hm24p 15 (by omega) (by omega),
        hm23p 15 (by omega) (by omega), hm22p 15 (by omega) (by omega), hm21p 15 (by omega) (by omega),
        hm20p 15 (by omega) (by omega), hm19p 15 (by omega) (by omega), hm18p 15 (by omega) (by omega),
        hm17p 15 (by omega) (by omega)]; exact hm16v r hr
    | 16, _ => rw [hm26p 16 (by omega) (by omega), hm25p 16 (by omega) (by omega), hm24p 16 (by omega) (by omega),
        hm23p 16 (by omega) (by omega), hm22p 16 (by omega) (by omega), hm21p 16 (by omega) (by omega),
        hm20p 16 (by omega) (by omega), hm19p 16 (by omega) (by omega), hm18p 16 (by omega) (by omega)]; exact hm17v r hr
    | 17, _ => rw [hm26p 17 (by omega) (by omega), hm25p 17 (by omega) (by omega), hm24p 17 (by omega) (by omega),
        hm23p 17 (by omega) (by omega), hm22p 17 (by omega) (by omega), hm21p 17 (by omega) (by omega),
        hm20p 17 (by omega) (by omega), hm19p 17 (by omega) (by omega)]; exact hm18v r hr
    | 18, _ => rw [hm26p 18 (by omega) (by omega), hm25p 18 (by omega) (by omega), hm24p 18 (by omega) (by omega),
        hm23p 18 (by omega) (by omega), hm22p 18 (by omega) (by omega), hm21p 18 (by omega) (by omega),
        hm20p 18 (by omega) (by omega)]; exact hm19v r hr
    | 19, _ => rw [hm26p 19 (by omega) (by omega), hm25p 19 (by omega) (by omega), hm24p 19 (by omega) (by omega),
        hm23p 19 (by omega) (by omega), hm22p 19 (by omega) (by omega), hm21p 19 (by omega) (by omega)]; exact hm20v r hr
    | 20, _ => rw [hm26p 20 (by omega) (by omega), hm25p 20 (by omega) (by omega), hm24p 20 (by omega) (by omega),
        hm23p 20 (by omega) (by omega), hm22p 20 (by omega) (by omega)]; exact hm21v r hr
    | 21, _ => rw [hm26p 21 (by omega) (by omega), hm25p 21 (by omega) (by omega), hm24p 21 (by omega) (by omega),
        hm23p 21 (by omega) (by omega)]; exact hm22v r hr
    | 22, _ => rw [hm26p 22 (by omega) (by omega), hm25p 22 (by omega) (by omega), hm24p 22 (by omega) (by omega)]; exact hm23v r hr
    | 23, _ => rw [hm26p 23 (by omega) (by omega), hm25p 23 (by omega) (by omega)]; exact hm24v r hr
    | 24, _ => rw [hm26p 24 (by omega) (by omega)]; exact hm25v r hr
    | 25, _ => exact hm26v r hr
    | _ + 26, hlv => omega
  · rw [hs1_val, getElem!_pos (m26.val.set 28 a53) 28 (by rw [List.length_set]; omega), List.getElem_set_self]
    exact hwe26_v r hr

end PTOP.R2L.Glue
