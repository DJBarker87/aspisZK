import R2LGlueEvalRec
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords PTOP.ComposeArithmetic24P

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited (aspis_core.r0.domain.Point aspis_core.field.M31) :=
  ⟨{ x := aspis_core.field.M31.ZERO, y := aspis_core.field.M31.ZERO }⟩

/-! ## 1. `WORD_LEN = 2^20` and `phi_inverse` -/

theorem word_len_eq (_platform : I1.PlatformWord64) :
    aspis_core.r0.WORD_LEN = ok 1048576#usize := by
  unfold aspis_core.r0.WORD_LEN
  exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 20#i32
    (by decide) (by decide) (by decide) 1048576#usize (by decide)

private theorem usize_mul4_ew (_platform : I1.PlatformWord64) (a : Usize) (ha : 4 * a.val < 2 ^ 32) :
    (Usize.wrapping_mul 4#usize a).val = 4 * a.val := by
  have h4 : (4#usize).val = 4 := rfl
  simpa [h4] using PlatformWord.usize_wrapping_mul_val 4#usize a (by rw [h4]; omega)

private theorem usize_add_ew (_platform : I1.PlatformWord64) (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b h

theorem phi_inverse_val {T : Type} [Inhabited T]
    {inst : aspis_core.r0.scalar.CodeField T} {canon : T → Prop} {abs : T → FieldInstance54.QM31}
    (hrel : CodeFieldRel inst canon abs) (_platform : I1.PlatformWord64)
    (x y : T) (hx : canon x) (hy : canon y)
    (h0 h1 h2 h3 : T) (hc0 : canon h0) (hc1 : canon h1) (hc2 : canon h2) (hc3 : canon h3) :
    ∃ out : Array T 4#usize,
      aspis_core.r0.fold.phi_inverse inst x y (Array.make 4#usize [h0, h1, h2, h3]) = ok out ∧
      (∀ s : Fin 4, canon out.val[s.val]! ∧
        abs out.val[s.val]! = phiInverse (abs x) (abs y) ![abs h0, abs h1, abs h2, abs h3] s) := by
  have h4v : (4#usize).val = 4 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  obtain ⟨a, ha_eq, ha_c, ha_v⟩ := hrel.mul y h1 hy hc1
  obtain ⟨b, hb_eq, hb_c, hb_v⟩ := hrel.mul x h2 hx hc2
  obtain ⟨t, ht_eq, ht_c, ht_v⟩ := hrel.mul x y hx hy
  obtain ⟨c, hc_eq, hc_c, hc_v⟩ := hrel.mul t h3 ht_c hc3
  obtain ⟨t1, ht1_eq, ht1_c, ht1_v⟩ := hrel.add h0 a hc0 ha_c
  obtain ⟨t2, ht2_eq, ht2_c, ht2_v⟩ := hrel.add t1 b ht1_c hb_c
  obtain ⟨t3, ht3_eq, ht3_c, ht3_v⟩ := hrel.add t2 c ht2_c hc_c
  obtain ⟨t4, ht4_eq, ht4_c, ht4_v⟩ := hrel.sub h0 a hc0 ha_c
  obtain ⟨t5, ht5_eq, ht5_c, ht5_v⟩ := hrel.add t4 b ht4_c hb_c
  obtain ⟨t6, ht6_eq, ht6_c, ht6_v⟩ := hrel.sub t5 c ht5_c hc_c
  obtain ⟨t7, ht7_eq, ht7_c, ht7_v⟩ := hrel.sub t4 b ht4_c hb_c
  obtain ⟨t8, ht8_eq, ht8_c, ht8_v⟩ := hrel.add t7 c ht7_c hc_c
  obtain ⟨t9, ht9_eq, ht9_c, ht9_v⟩ := hrel.sub t1 b ht1_c hb_c
  obtain ⟨t10, ht10_eq, ht10_c, ht10_v⟩ := hrel.sub t9 c ht9_c hc_c
  have hi0 : Array.index_usize (Array.make 4#usize [h0, h1, h2, h3]) 0#usize = ok h0 := by
    unfold Array.index_usize; simp [h0v]
  have hi1 : Array.index_usize (Array.make 4#usize [h0, h1, h2, h3]) 1#usize = ok h1 := by
    unfold Array.index_usize; simp [h1v]
  have hi2 : Array.index_usize (Array.make 4#usize [h0, h1, h2, h3]) 2#usize = ok h2 := by
    unfold Array.index_usize; simp [h2v]
  have hi3 : Array.index_usize (Array.make 4#usize [h0, h1, h2, h3]) 3#usize = ok h3 := by
    unfold Array.index_usize; simp [h3v]
  refine ⟨Array.make 4#usize [t3, t6, t8, t10], ?_, ?_⟩
  · unfold aspis_core.r0.fold.phi_inverse
    rw [hi0]; simp only [bind_ok]
    rw [hi1]; simp only [bind_ok]
    rw [hi2]; simp only [bind_ok]
    rw [hi3]; simp only [bind_ok]
    rw [ha_eq]; simp only [bind_ok]
    rw [hb_eq]; simp only [bind_ok]
    rw [ht_eq]; simp only [bind_ok]
    rw [hc_eq]; simp only [bind_ok]
    rw [ht1_eq]; simp only [bind_ok]
    rw [ht2_eq]; simp only [bind_ok]
    rw [ht3_eq]; simp only [bind_ok]
    rw [ht4_eq]; simp only [bind_ok]
    rw [ht5_eq]; simp only [bind_ok]
    rw [ht6_eq]; simp only [bind_ok]
    rw [ht7_eq]; simp only [bind_ok]
    rw [ht8_eq]; simp only [bind_ok]
    rw [ht9_eq]; simp only [bind_ok]
    rw [ht10_eq]; simp only [bind_ok]
  · intro s
    fin_cases s
    · refine ⟨ht3_c, ?_⟩
      change abs t3 = _; rw [ht3_v, ht2_v, ht1_v, ha_v, hb_v, hc_v, ht_v]
      simp [phiInverse]
    · refine ⟨ht6_c, ?_⟩
      change abs t6 = _; rw [ht6_v, ht5_v, ht4_v, ha_v, hb_v, hc_v, ht_v]
      simp [phiInverse]
    · refine ⟨ht8_c, ?_⟩
      change abs t8 = _; rw [ht8_v, ht7_v, ht4_v, ha_v, hb_v, hc_v, ht_v]
      simp [phiInverse]
    · refine ⟨ht10_c, ?_⟩
      change abs t10 = _; rw [ht10_v, ht9_v, ht1_v, ha_v, hb_v, hc_v, ht_v]
      simp [phiInverse]

/-! ## 2. `channel_coefficients` -/

private theorem channel_coefficients_loop_ok {T : Type} [Inhabited T]
    (platform : I1.PlatformWord64)
    (msg : Array T 1024#usize) (s : Usize) (hs : s.val < 4) :
    ∀ (k : Nat) (coeff : Array T 256#usize) (d : Usize),
      d.val + k = 256 →
      (∀ i, i < d.val → coeff.val[i]! = msg.val[4 * i + s.val]!) →
      ∃ out, host_commitment.channel_coefficients_loop msg s coeff d = ok out ∧
        ∀ i, i < 256 → out.val[i]! = msg.val[4 * i + s.val]! := by
  intro k
  have h256v : (256#usize).val = 256 := rfl
  have h1024v : (1024#usize).val = 1024 := rfl
  induction k with
  | zero =>
    intro coeff d hd hpre
    have hnot : ¬ (d < 256#usize) := by change ¬ (d.val < (256#usize).val); omega
    refine ⟨coeff, ?_, fun i hi => hpre i (by omega)⟩
    unfold host_commitment.channel_coefficients_loop; rw [loop]
    unfold host_commitment.channel_coefficients_loop.body
    simp [hnot, bind_ok]
  | succ m ih =>
    intro coeff d hd hpre
    have hlt : d < 256#usize := by change d.val < (256#usize).val; omega
    have h4d : (Usize.wrapping_mul 4#usize d).val = 4 * d.val := usize_mul4_ew platform d (by omega)
    have h4ds : (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s).val = 4 * d.val + s.val := by
      rw [usize_add_ew platform _ s (by rw [h4d]; omega), h4d]
    have hmsg_len : msg.val.length = 1024 := by simpa [h1024v] using msg.property
    have hidx : Array.index_usize msg (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s) =
        ok msg.val[4 * d.val + s.val]! := by
      obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec msg
        (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s) (by rw [h4ds]; change 4 * d.val + s.val < msg.val.length; omega))
      rw [hx, hxv]; congr 1
      rw [← getElem!_pos msg.val _ (by omega), h4ds]
    have hcoeff_len : coeff.val.length = 256 := by simpa [h256v] using coeff.property
    obtain ⟨c1, hc1_eq, hc1_val⟩ := I2.spec_to_ok29 (Array.update_spec coeff d msg.val[4 * d.val + s.val]!
      (by change d.val < coeff.val.length; omega))
    have hc1_list : c1.val = coeff.val.set d.val msg.val[4 * d.val + s.val]! := by
      rw [hc1_val, Array.set_val_eq]
    have hd1 : (Usize.wrapping_add d 1#usize).val = d.val + 1 := usize_add1_eval platform d (by omega)
    obtain ⟨out, hloop, hout_val⟩ := ih c1 (Usize.wrapping_add d 1#usize) (by rw [hd1]; omega) (fun i hi => by
      rw [hc1_list]
      by_cases hid : i = d.val
      · subst hid
        rw [getElem!_pos (coeff.val.set d.val msg.val[4 * d.val + s.val]!) d.val (by rw [List.length_set]; omega),
            List.getElem_set_self]
      · rw [getElem!_pos (coeff.val.set d.val msg.val[4 * d.val + s.val]!) i (by rw [List.length_set]; omega),
            List.getElem_set_ne (Ne.symm hid), ← getElem!_pos coeff.val i (by omega)]
        exact hpre i (by rw [hd1] at hi; omega))
    refine ⟨out, ?_, hout_val⟩
    unfold host_commitment.channel_coefficients_loop; rw [loop]
    have hbody : host_commitment.channel_coefficients_loop.body msg s coeff d =
        ok (ControlFlow.cont (c1, Usize.wrapping_add d 1#usize)) := by
      unfold host_commitment.channel_coefficients_loop.body
      simp only [ite_eq_left hlt, lift, bind_ok, hidx, hc1_eq]
    simp only [hbody, bind_ok]; exact hloop

theorem channel_coefficients_val {T : Type} [Inhabited T]
    {inst : aspis_core.r0.scalar.CodeField T} {canon : T → Prop} {abs : T → FieldInstance54.QM31}
    (hrel : CodeFieldRel inst canon abs) (platform : I1.PlatformWord64)
    (msg : Array T 1024#usize) (s : Usize) (hs : s.val < 4) :
    ∃ out, host_commitment.channel_coefficients inst msg s = ok out ∧
      ∀ i, i < 256 → out.val[i]! = msg.val[4 * i + s.val]! := by
  obtain ⟨z, hz_eq, _, _⟩ := hrel.zero
  obtain ⟨out, hloop, hout_val⟩ := channel_coefficients_loop_ok platform msg s hs 256
    (Array.repeat 256#usize z) 0#usize (by simp) (fun i hi => by simp at hi)
  refine ⟨out, ?_, hout_val⟩
  unfold host_commitment.channel_coefficients
  simp only [hz_eq, bind_ok]; exact hloop

/-! ## 3. `encode_fibres` and `EncodingDomain.encode` -/

private theorem encode_fibres_loop_ok {T : Type} [Inhabited T]
    {inst : aspis_core.r0.scalar.CodeField T} {canon : T → Prop} {abs : T → FieldInstance54.QM31}
    (hrel : CodeFieldRel inst canon abs) (platform : I1.PlatformWord64)
    (xy : Slice (aspis_core.r0.domain.Point aspis_core.field.M31)) (hxy_len : xy.val.length = 2 ^ 18)
    (hxy_c : ∀ u, u < 2 ^ 18 → CanonM31 xy.val[u]!.x ∧ CanonM31 xy.val[u]!.y)
    (channels : Slice (alloc.vec.Vec T)) (hch_len : channels.val.length = 4)
    (hch_vlen : ∀ c, c < 4 → (channels.val[c]!).val.length = 2 ^ 18)
    (hch_c : ∀ c, c < 4 → ∀ u, u < 2 ^ 18 → canon (channels.val[c]!).val[u]!) :
    ∀ (k : Nat) (word : Slice T) (u : Usize),
      word.val.length = 2 ^ 20 → u.val + k = 2 ^ 18 →
      (∀ u0, u0 < u.val → ∀ s : Fin 4, canon word.val[4 * u0 + s.val]! ∧
        abs word.val[4 * u0 + s.val]! =
          phiInverse (FieldInstanceVb.embed (PVQM31.absM31 xy.val[u0]!.x))
            (FieldInstanceVb.embed (PVQM31.absM31 xy.val[u0]!.y))
            ![abs (channels.val[0]!).val[u0]!, abs (channels.val[1]!).val[u0]!,
              abs (channels.val[2]!).val[u0]!, abs (channels.val[3]!).val[u0]!] s) →
      ∃ out, host_commitment.encode_fibres_loop inst xy channels word u = ok out ∧
        out.val.length = 2 ^ 20 ∧
        ∀ u0, u0 < 2 ^ 18 → ∀ s : Fin 4, canon out.val[4 * u0 + s.val]! ∧
          abs out.val[4 * u0 + s.val]! =
            phiInverse (FieldInstanceVb.embed (PVQM31.absM31 xy.val[u0]!.x))
              (FieldInstanceVb.embed (PVQM31.absM31 xy.val[u0]!.y))
              ![abs (channels.val[0]!).val[u0]!, abs (channels.val[1]!).val[u0]!,
                abs (channels.val[2]!).val[u0]!, abs (channels.val[3]!).val[u0]!] s := by
  intro k
  have h4v : (4#usize).val = 4 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  induction k with
  | zero =>
    intro word u hw hu hpre
    have hnot : ¬ (u < Slice.len xy) := by change ¬ (u.val < xy.val.length); omega
    refine ⟨word, ?_, hw, fun u0 hu0 => hpre u0 (by omega)⟩
    unfold host_commitment.encode_fibres_loop; rw [loop]
    unfold host_commitment.encode_fibres_loop.body
    simp [hnot, bind_ok]
  | succ m ih =>
    intro word u hw hu hpre
    have hlt : u < Slice.len xy := by change u.val < xy.val.length; omega
    have hidx_xy : Slice.index_usize xy u = ok xy.val[u.val]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega), getElem!_pos xy.val u.val (by omega)]
    obtain ⟨tx, htx_eq, htx_c, htx_v⟩ := hrel.from_m31 xy.val[u.val]!.x (hxy_c u.val (by omega)).1
    obtain ⟨ty, hty_eq, hty_c, hty_v⟩ := hrel.from_m31 xy.val[u.val]!.y (hxy_c u.val (by omega)).2
    have hch_idx : ∀ (c : Usize), c.val < 4 →
        Slice.index_usize channels c = ok channels.val[c.val]! := by
      intro c hc
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega), getElem!_pos channels.val c.val (by omega)]
    have hvec_idx : ∀ (c : Nat), c < 4 →
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) channels.val[c]! u =
          ok (channels.val[c]!).val[u.val]! := by
      intro c hc
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, alloc.vec.Vec.deref]
      obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Slice.index_usize_spec (channels.val[c]!).slice u
        (by change u.val < (channels.val[c]!).val.length; rw [hch_vlen c hc]; omega))
      rw [hx, hxv, getElem!_pos (channels.val[c]!).val u.val (by rw [hch_vlen c hc]; omega)]; rfl
    obtain ⟨vals, hphi_eq, hphi_val⟩ := phi_inverse_val hrel platform tx ty htx_c hty_c
      (channels.val[0]!).val[u.val]! (channels.val[1]!).val[u.val]!
      (channels.val[2]!).val[u.val]! (channels.val[3]!).val[u.val]!
      (hch_c 0 (by omega) u.val (by omega)) (hch_c 1 (by omega) u.val (by omega))
      (hch_c 2 (by omega) u.val (by omega)) (hch_c 3 (by omega) u.val (by omega))
    let lo := Usize.wrapping_mul 4#usize u
    let hi := Usize.wrapping_add lo 4#usize
    have hlo : lo.val = 4 * u.val := usize_mul4_ew platform u (by omega)
    have hhi : hi.val = 4 * u.val + 4 := by
      change (Usize.wrapping_add lo 4#usize).val = 4 * u.val + 4
      rw [usize_add_ew platform lo 4#usize (by rw [hlo, h4v]; omega), hlo, h4v]
    have hord : lo ≤ hi := by change lo.val ≤ hi.val; omega
    have hbd : hi.val ≤ word.val.length := by omega
    obtain ⟨⟨sl, back⟩, hrmut, hlen_sl, hwb⟩ :
        ∃ p : Slice T × (Slice T → Slice T),
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) word
            { start := lo, «end» := hi } = ok p ∧
          p.1.val.length = hi.val - lo.val ∧
          ∀ s' : Slice T, (p.2 s').val = word.val.setSlice! lo.val s'.val := by
      have hcond : lo.val ≤ hi.val ∧ hi.val ≤ word.length := ⟨by omega, by simpa [Slice.length] using hbd⟩
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice,
        core.slice.index.SliceIndexRangeUsizeSlice.index_mut, UScalar.le_equiv, hcond, and_self, ↓reduceIte]
      refine ⟨⟨_, _⟩, rfl, ?_, fun s' => ?_⟩
      · simp [Slice.slice, List.slice, List.length_drop, List.length_take]; omega
      · simp [Slice.setSlice!_val]
    have hvals_len : vals.to_slice.val.length = 4 := by
      simpa [Array.to_slice, h4v] using vals.property
    have hsl_len : sl.len = vals.to_slice.len := by
      apply UScalar.eq_of_val_eq
      have h1 : sl.len.val = hi.val - lo.val := by simpa [Slice.len, Slice.length] using hlen_sl
      have h2 : vals.to_slice.len.val = 4 := by simpa [Slice.len, Slice.length] using hvals_len
      omega
    have hcopy : core.slice.Slice.copy_from_slice inst.coremarkerCopyInst sl vals.to_slice = ok vals.to_slice := by
      simp only [core.slice.Slice.copy_from_slice, hsl_len, ite_true]
    set word1 := back vals.to_slice
    have hw1_list : word1.val = word.val.setSlice! (4 * u.val) vals.val := by
      have h1 := hwb vals.to_slice
      simpa [word1, hlo, Array.to_slice] using h1
    have hw1_len : word1.val.length = 2 ^ 20 := by
      rw [hw1_list, List.length_setSlice!, hw]
    have hu1 : (Usize.wrapping_add u 1#usize).val = u.val + 1 := usize_add1_eval platform u (by omega)
    have hvl : vals.val.length = 4 := by simpa [h4v] using vals.property
    obtain ⟨out, hloop, hout_len, hout_val⟩ := ih word1 (Usize.wrapping_add u 1#usize)
      hw1_len (by rw [hu1]; omega) (fun u0 hu0 s => by
        rw [hw1_list]
        by_cases h0 : u0 = u.val
        · subst h0
          have hget : (word.val.setSlice! (4 * u.val) vals.val)[4 * u.val + s.val]! = vals.val[s.val]! := by
            have hlt1 : 4 * u.val + s.val < (word.val.setSlice! (4 * u.val) vals.val).length := by
              rw [List.length_setSlice!, hw]; omega
            rw [getElem!_pos (word.val.setSlice! (4 * u.val) vals.val) (4 * u.val + s.val) hlt1]
            simp only [List.setSlice!, List.append_assoc]
            have htlen : (word.val.take (4 * u.val)).length = 4 * u.val := by rw [List.length_take]; omega
            have hmin : min vals.val.length (word.val.length - 4 * u.val) = vals.val.length := by omega
            have htake : List.take (min vals.val.length (word.val.length - 4 * u.val)) vals.val = vals.val := by
              rw [hmin, List.take_length]
            rw [List.getElem_append_right (by omega)]
            simp only [htlen, htake, Nat.add_sub_cancel_left,
              List.getElem_append_left (by rw [hvl]; exact s.isLt),
              ← getElem!_pos vals.val s.val (by rw [hvl]; exact s.isLt)]
          rw [hget]
          obtain ⟨hc_s, hv_s⟩ := hphi_val s
          rw [htx_v, hty_v] at hv_s
          exact ⟨hc_s, hv_s⟩
        · have hu0_lt : u0 < u.val := by rw [hu1] at hu0; omega
          have hget : (word.val.setSlice! (4 * u.val) vals.val)[4 * u0 + s.val]! = word.val[4 * u0 + s.val]! := by
            have hlt1 : 4 * u0 + s.val < (word.val.setSlice! (4 * u.val) vals.val).length := by
              rw [List.length_setSlice!, hw]; omega
            rw [getElem!_pos (word.val.setSlice! (4 * u.val) vals.val) (4 * u0 + s.val) hlt1]
            simp only [List.setSlice!, List.append_assoc]
            have htlen : (word.val.take (4 * u.val)).length = 4 * u.val := by rw [List.length_take]; omega
            rw [List.getElem_append_left (by omega), List.getElem_take,
                ← getElem!_pos word.val (4 * u0 + s.val) (by omega)]
          rw [hget]; exact hpre u0 hu0_lt s)
    refine ⟨out, ?_, hout_len, hout_val⟩
    unfold host_commitment.encode_fibres_loop; rw [loop]
    have hbody : host_commitment.encode_fibres_loop.body inst xy channels word u =
        ok (ControlFlow.cont (word1, Usize.wrapping_add u 1#usize)) := by
      unfold host_commitment.encode_fibres_loop.body
      simp only [ite_eq_left hlt, hidx_xy, htx_eq, hty_eq,
        hch_idx 0#usize (by decide), hch_idx 1#usize (by rw [h1v]; omega),
        hch_idx 2#usize (by rw [h2v]; omega), hch_idx 3#usize (by rw [h3v]; omega),
        show (0#usize).val = 0 from rfl, h1v, h2v, h3v,
        hvec_idx 0 (by omega), hvec_idx 1 (by omega), hvec_idx 2 (by omega), hvec_idx 3 (by omega),
        hphi_eq, lift, bind_ok]
      change (do
        let (s, back') ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice T) word { start := lo, «end» := hi }
        let s2 ← core.slice.Slice.copy_from_slice inst.coremarkerCopyInst s vals.to_slice
        ok (ControlFlow.cont (back' s2, Usize.wrapping_add u 1#usize))) = _
      rw [hrmut]; simp only [Bind.bind, bind_ok, hcopy]; rfl
    simp only [hbody, bind_ok]; exact hloop

/-- **Main Word Encoding Theorem**: `host_commitment.EncodingDomain.encode` evaluates the
circle polynomial of `msg` on `PTOP.Satisfier.Native.domain (4 * u + s)`. -/
theorem domain_encode_val {T : Type} [Inhabited T]
    {inst : aspis_core.r0.scalar.CodeField T} {canon : T → Prop} {abs : T → FieldInstance54.QM31}
    (hrel : CodeFieldRel inst canon abs)
    (platform : I1.PlatformWord64)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (dom : host_commitment.EncodingDomain) (hdom : DomainValuesOk dom)
    (msg : Array T 1024#usize) (hmsg_c : ∀ i, i < 1024 → canon msg.val[i]!)
    (word : alloc.vec.Vec T)
    (henc : host_commitment.EncodingDomain.encode inst dom msg = ok (.Ok word)) :
    word.val.length = 2 ^ 20 ∧
    ∀ u, u < 2 ^ 18 → ∀ s : Fin 4, canon word.val[4 * u + s.val]! ∧
      abs word.val[4 * u + s.val]! =
        circleEval (fun i : Fin (4 * 256) => abs msg.val[i.val]!)
          (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2 := by
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have h256v : (256#usize).val = 256 := rfl
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  unfold host_commitment.EncodingDomain.encode at henc
  obtain ⟨⟨r, ch0⟩, htr, henc⟩ := I1.bind_returns _ _ _ henc
  obtain ⟨r1, hmap, henc⟩ := I1.bind_returns _ _ _ henc
  cases r1 with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at henc
  | Ok _ =>
    have hch0_empty : ch0.val = [] := by
      cases r with
      | Ok _ => simpa [alloc.vec.Vec.new] using contents _ _ _ _ _ htr
      | Err _ =>
        simp [core.result.Result.map_err,
          host_commitment.EncodingDomain.encode.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once] at hmap
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at henc
    -- Channel 0
    obtain ⟨a0, ha0, ha0_v⟩ := channel_coefficients_val hrel platform msg 0#usize (by decide)
    rw [ha0] at henc; simp only [lift, bind_ok] at henc
    obtain ⟨r2, hev0, henc⟩ := I1.bind_returns _ _ _ henc
    cases r2 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at henc
    | Ok v0 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at henc
      obtain ⟨hv0_len, hv0_val⟩ := evaluate_val hrel platform contents dom hdom 8 0#usize a0.to_slice v0
        (by simp) (by simpa [Array.to_slice, h256v] using a0.property)
        (fun i hi => by
          have : a0.to_slice.val[i]! = msg.val[4 * i + 0]! := by simpa [Array.to_slice] using ha0_v i hi
          rw [this]; exact hmsg_c (4 * i + 0) (by omega))
        hev0
      obtain ⟨ch1, hpush1, hch1_v⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec ch0 v0 (by rw [hch0_empty]; simp; omega))
      rw [hpush1] at henc; simp only [bind_ok] at henc
      -- Channel 1
      obtain ⟨a1, ha1, ha1_v⟩ := channel_coefficients_val hrel platform msg 1#usize (by rw [h1v]; omega)
      rw [ha1] at henc; simp only [lift, bind_ok] at henc
      obtain ⟨r3, hev1, henc⟩ := I1.bind_returns _ _ _ henc
      cases r3 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at henc
      | Ok v1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at henc
        obtain ⟨hv1_len, hv1_val⟩ := evaluate_val hrel platform contents dom hdom 8 0#usize a1.to_slice v1
          (by simp) (by simpa [Array.to_slice, h256v] using a1.property)
          (fun i hi => by
            have : a1.to_slice.val[i]! = msg.val[4 * i + 1]! := by simpa [Array.to_slice, h1v] using ha1_v i hi
            rw [this]; exact hmsg_c (4 * i + 1) (by omega))
          hev1
        obtain ⟨ch2, hpush2, hch2_v⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec ch1 v1
          (by rw [hch1_v, hch0_empty]; simp; omega))
        rw [hpush2] at henc; simp only [bind_ok] at henc
        -- Channel 2
        obtain ⟨a2, ha2, ha2_v⟩ := channel_coefficients_val hrel platform msg 2#usize (by rw [h2v]; omega)
        rw [ha2] at henc; simp only [lift, bind_ok] at henc
        obtain ⟨r4, hev2, henc⟩ := I1.bind_returns _ _ _ henc
        cases r4 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at henc
        | Ok v2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at henc
          obtain ⟨hv2_len, hv2_val⟩ := evaluate_val hrel platform contents dom hdom 8 0#usize a2.to_slice v2
            (by simp) (by simpa [Array.to_slice, h256v] using a2.property)
            (fun i hi => by
              have : a2.to_slice.val[i]! = msg.val[4 * i + 2]! := by simpa [Array.to_slice, h2v] using ha2_v i hi
              rw [this]; exact hmsg_c (4 * i + 2) (by omega))
            hev2
          obtain ⟨ch3, hpush3, hch3_v⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec ch2 v2
            (by rw [hch2_v, hch1_v, hch0_empty]; simp; omega))
          rw [hpush3] at henc; simp only [bind_ok] at henc
          -- Channel 3
          obtain ⟨a3, ha3, ha3_v⟩ := channel_coefficients_val hrel platform msg 3#usize (by rw [h3v]; omega)
          rw [ha3] at henc; simp only [lift, bind_ok] at henc
          obtain ⟨r5, hev3, henc⟩ := I1.bind_returns _ _ _ henc
          cases r5 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at henc
          | Ok v3 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at henc
            obtain ⟨hv3_len, hv3_val⟩ := evaluate_val hrel platform contents dom hdom 8 0#usize a3.to_slice v3
              (by simp) (by simpa [Array.to_slice, h256v] using a3.property)
              (fun i hi => by
                have : a3.to_slice.val[i]! = msg.val[4 * i + 3]! := by simpa [Array.to_slice, h3v] using ha3_v i hi
                rw [this]; exact hmsg_c (4 * i + 3) (by omega))
              hev3
            obtain ⟨ch4, hpush4, hch4_v⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec ch3 v3
              (by rw [hch3_v, hch2_v, hch1_v, hch0_empty]; simp; omega))
            rw [hpush4, word_len_eq platform] at henc; simp only [bind_ok] at henc
            obtain ⟨z, hz_eq, _, _⟩ := hrel.zero
            rw [hz_eq] at henc; simp only [bind_ok] at henc
            obtain ⟨r6, hfill, henc⟩ := I1.bind_returns _ _ _ henc
            cases r6 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at henc
            | Ok initw =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at henc
              have hch4_list : (alloc.vec.Vec.deref ch4).val = [v0, v1, v2, v3] := by
                simp only [alloc.vec.Vec.deref, Slice.from_val, hch4_v, hch3_v, hch2_v, hch1_v, hch0_empty]
                rfl
              have hxy_deref : (alloc.vec.Vec.deref dom.xy).val = dom.xy.val := by
                simp only [alloc.vec.Vec.deref, Slice.from_val]
              have hinitw_len : initw.val.length = 2 ^ 20 := by
                have h1 := heap_filled_ok_len _ _ _ (hrel.clone_id z) _ hfill
                have h104 : (1048576#usize).val = 2 ^ 20 := rfl
                rw [h1, h104]
              obtain ⟨s7, hfib, hs7_len, hs7_val⟩ := encode_fibres_loop_ok hrel platform
                (alloc.vec.Vec.deref dom.xy) (by rw [hxy_deref]; exact hdom.xy_len)
                (fun u hu => by rw [hxy_deref]; exact ⟨(hdom.xy_val u hu).1, (hdom.xy_val u hu).2.1⟩)
                (alloc.vec.Vec.deref ch4) (by rw [hch4_list]; rfl)
                (fun c hc => by
                  rw [hch4_list]
                  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
                  rcases this with rfl | rfl | rfl | rfl
                  · exact hv0_len
                  · exact hv1_len
                  · exact hv2_len
                  · exact hv3_len)
                (fun c hc u hu => by
                  rw [hch4_list]
                  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
                  rcases this with rfl | rfl | rfl | rfl
                  · exact (hv0_val u hu).1
                  · exact (hv1_val u hu).1
                  · exact (hv2_val u hu).1
                  · exact (hv3_val u hu).1)
                (2 ^ 18) initw.slice 0#usize hinitw_len (by simp) (fun u0 hu0 => by simp at hu0)
              unfold host_commitment.encode_fibres at henc
              obtain ⟨s7', hfb, henc⟩ := I1.bind_returns _ _ _ henc
              have hs7_eq : s7' = s7 := Result.ok_injective (hfb.symm.trans hfib)
              subst hs7_eq
              have hword_eq : (alloc.vec.Vec.deref_mut initw).2 s7' = word := by
                have h1 : core.result.Result.Ok ((alloc.vec.Vec.deref_mut initw).2 s7') =
                    core.result.Result.Ok word := Result.ok_injective henc
                cases h1; rfl
              have hword_val : word.val = s7'.val := by
                rw [← hword_eq]; simp only [alloc.vec.Vec.deref_mut]; rfl
              rw [hword_val]
              refine ⟨hs7_len, fun u hu s => ?_⟩
              obtain ⟨hc_s, hv_s⟩ := hs7_val u hu s
              refine ⟨hc_s, ?_⟩
              rw [hv_s, hxy_deref, hch4_list]
              have hpt := (hdom.xy_val u hu).2.2
              have hptx : FieldInstanceVb.embed (PVQM31.absM31 dom.xy.val[u]!.x) = (Native.queryPoint u).1 :=
                congrArg Prod.fst hpt
              have hpty : FieldInstanceVb.embed (PVQM31.absM31 dom.xy.val[u]!.y) = (Native.queryPoint u).2 :=
                congrArg Prod.snd hpt
              rw [hptx, hpty]
              have hl0 := hdom.level0_val u hu
              set q : Fin (4 * 256) → FieldInstance54.QM31 := fun i => abs msg.val[i.val]!
              have hch_eq : ![abs v0.val[u]!, abs v1.val[u]!, abs v2.val[u]!, abs v3.val[u]!] =
                  circleChannels q (Native.queryPoint u).1 := by
                funext c
                fin_cases c
                · change abs v0.val[u]! = _
                  rw [(hv0_val u hu).2, show (0#usize).val = 0 from rfl, hl0]
                  unfold circleChannels lineEval
                  refine Finset.sum_congr rfl fun d _ => ?_
                  dsimp only
                  have : a0.to_slice.val[d.val]! = msg.val[4 * d.val + 0]! := by
                    simpa [Array.to_slice] using ha0_v d.val d.isLt
                  rw [this]; rfl
                · change abs v1.val[u]! = _
                  rw [(hv1_val u hu).2, show (0#usize).val = 0 from rfl, hl0]
                  unfold circleChannels lineEval
                  refine Finset.sum_congr rfl fun d _ => ?_
                  dsimp only
                  have : a1.to_slice.val[d.val]! = msg.val[4 * d.val + 1]! := by
                    simpa [Array.to_slice, h1v] using ha1_v d.val d.isLt
                  rw [this]; rfl
                · change abs v2.val[u]! = _
                  rw [(hv2_val u hu).2, show (0#usize).val = 0 from rfl, hl0]
                  unfold circleChannels lineEval
                  refine Finset.sum_congr rfl fun d _ => ?_
                  dsimp only
                  have : a2.to_slice.val[d.val]! = msg.val[4 * d.val + 2]! := by
                    simpa [Array.to_slice, h2v] using ha2_v d.val d.isLt
                  rw [this]; rfl
                · change abs v3.val[u]! = _
                  rw [(hv3_val u hu).2, show (0#usize).val = 0 from rfl, hl0]
                  unfold circleChannels lineEval
                  refine Finset.sum_congr rfl fun d _ => ?_
                  dsimp only
                  have : a3.to_slice.val[d.val]! = msg.val[4 * d.val + 3]! := by
                    simpa [Array.to_slice, h3v] using ha3_v d.val d.isLt
                  rw [this]; rfl
              change phiInverse (Native.queryPoint u).1 (Native.queryPoint u).2
                ![abs v0.val[u]!, abs v1.val[u]!, abs v2.val[u]!, abs v3.val[u]!] s = _
              rw [hch_eq]
              change circleFibre q (Native.queryPoint u).1 (Native.queryPoint u).2 s = _
              rw [← circle_fibre24 q (Native.queryPoint u).1 (Native.queryPoint u).2 s]
              have hchart : Native.domain (4 * u + s.val) =
                  fibrePoint24 (Native.queryPoint u).1 (Native.queryPoint u).2 s :=
                Native.chart u (by omega) s
              rw [hchart]

end PTOP.R2L.Glue
