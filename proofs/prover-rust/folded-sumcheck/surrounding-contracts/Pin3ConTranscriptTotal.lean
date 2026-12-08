import Pin3ConWireTotal
import CompilerRowWire27cc

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Con
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact := ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private lemma list_clone_u8 (l : List U8) :
    ∃ r, List.clone core.clone.CloneU8.clone l = ok r ∧ r.val = l := by
  induction l with
  | nil =>
    exact ⟨⟨[], rfl⟩, rfl, rfl⟩
  | cons a tl ih =>
    obtain ⟨r, hr, hr_val⟩ := ih
    refine ⟨⟨a :: r.val, by simp [r.property]⟩, ?_, by simp [hr_val]⟩
    unfold List.clone at hr ⊢
    simp only [List.mapM_with_length, liftFun1, core.clone.CloneU8, core.clone.impls.CloneU8.clone,
      bind_tc_eq, bind_ok] at hr ⊢
    rw [hr, bind_ok]
    rfl

theorem vec_extend_u8_total (v : alloc.vec.Vec U8) (s : Slice U8)
    (hfit : v.val.length + s.val.length ≤ Usize.max) :
    ∃ v', alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v' ∧
      v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice
  have hfit' : v.length + s.length ≤ Usize.max := hfit
  simp only [hfit', ↓reduceDIte, bind_tc_eq]
  obtain ⟨r, hr, hr_val⟩ := list_clone_u8 s.val
  rw [hr, bind_ok]
  exact ⟨_, rfl, by simp [hr_val]⟩

private lemma usize_max_ge : 4294967295 ≤ Usize.max := by
  have hs := usize_size_ge
  have hm : Usize.max = UScalar.size .Usize - 1 := by
    simp [Usize.max, UScalar.max, UScalar.size_def, Usize.numBits, UScalarTy.numBits]
  omega

private lemma vec_push_u8_total (v : alloc.vec.Vec U8) (b : U8)
    (hfit : v.val.length + 1 ≤ Usize.max) :
    ∃ v', alloc.vec.Vec.push v b = ok v' ∧ v'.val = v.val ++ [b] := by
  unfold alloc.vec.Vec.push
  have hlt : v.length < Usize.max := by change v.val.length < Usize.max; omega
  have hle : v.val.length + 1 ≤ Usize.max := hfit
  simp [hlt, hle]

private lemma array_index_total {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) : ∃ x, Array.index_usize a i = ok x := by
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val]'hl, by simp [Array.index_usize, List.getElem?_eq_getElem hl]⟩

private lemma array_update_total {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) : ∃ a', Array.update a i v = ok a' := by
  simp [Array.update, hi]

private lemma toChunksExact_append_32 (c rest : List U8) (hc : c.length = 32) :
    (List.toChunksExact 32 (by decide) (c ++ rest)).1 =
      c :: (List.toChunksExact 32 (by decide) rest).1 := by
  rw [List.toChunksExact]
  have hnotlt : ¬ (c ++ rest).length < 32 := by simp [hc]
  simp only [hnotlt, ↓reduceDIte]
  have htake : (c ++ rest).take 32 = c := by
    rw [List.take_append_of_le_length (by omega), ← hc, List.take_length]
  have hdrop : (c ++ rest).drop 32 = rest := by
    rw [List.drop_append_of_le_length (by omega), ← hc, List.drop_length, List.nil_append]
  rw [htake, hdrop]

private lemma toChunksExact_nil_32 :
    (List.toChunksExact 32 (by decide) ([] : List U8)).1 = [] := by
  unfold List.toChunksExact
  simp

/-- Predicate that a byte list is a concatenation of `n` canonical-QM31 `WideExact` 32-byte chunks
    (each with `c1 = ZERO`). -/
private def ValidChunks : Nat → List U8 → Prop
  | 0, l => l = []
  | n + 1, l =>
      ∃ (c rest : List U8) (q : aspis_core.field.QM31) (hc : c.length = 32),
        l = c ++ rest ∧
        aspis_core.field.wide_exact.WideExact.from_le_bytes (Slice.from c (by
          have := usize_max_ge; omega)) =
          ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO }) ∧
        ValidChunks n rest

private lemma validChunks_length : ∀ {n : Nat} {l : List U8}, ValidChunks n l → l.length = 32 * n
  | 0, _, rfl => rfl
  | n + 1, _, ⟨c, rest, _, hc, rfl, _, hrest⟩ => by
      have hr := validChunks_length hrest
      simp [hc, hr]; omega

private lemma validChunks_append {m n : Nat} {l1 l2 : List U8}
    (h1 : ValidChunks m l1) (h2 : ValidChunks n l2) : ValidChunks (m + n) (l1 ++ l2) := by
  induction m generalizing l1 with
  | zero =>
    subst h1
    simpa using h2
  | succ k ih =>
    obtain ⟨c, rest, q, hc, rfl, hdec, hrest⟩ := h1
    rw [Nat.succ_add]
    exact ⟨c, rest ++ l2, q, hc, by simp [List.append_assoc], hdec, ih hrest⟩

private lemma validChunks_toChunksExact : ∀ {n : Nat} {l : List U8}, ValidChunks n l →
    ∀ chunk ∈ (List.toChunksExact 32 (by decide) l).1,
      ∃ (hc : chunk.length = 32) (q : aspis_core.field.QM31),
        aspis_core.field.wide_exact.WideExact.from_le_bytes (Slice.from chunk (by
          have := usize_max_ge; omega)) =
          ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO })
  | 0, _, rfl => by
      rw [toChunksExact_nil_32]; simp
  | n + 1, _, ⟨c, rest, q, hc, rfl, hdec, hrest⟩ => by
      rw [toChunksExact_append_32 c rest hc]
      intro ch hch
      simp only [List.mem_cons] at hch
      rcases hch with rfl | hch
      · exact ⟨hc, q, hdec⟩
      · exact validChunks_toChunksExact hrest ch hch

private lemma validate_record_fields_loop_ok (row : U8) :
    ∀ (chunks : List (Slice U8)) (rem : Slice U8) (cnt : Usize),
      cnt.val + chunks.length ≤ Usize.max →
      (∀ s ∈ chunks, ∃ q,
        aspis_core.field.wide_exact.WideExact.from_le_bytes s =
          ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO })) →
      r1_wire.validate_record_fields_loop
        { iter := { chunks := chunks, remainder := rem }, count := cnt } row = ok (.Ok ()) := by
  intro chunks
  induction chunks with
  | nil =>
    intro rem cnt _ _
    unfold r1_wire.validate_record_fields_loop
    apply loop_done_step
    unfold r1_wire.validate_record_fields_loop.body
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorChunksExact,
      core.slice.iter.IteratorChunksExact.next]
  | cons ch rest ih =>
    intro rem cnt hfit hchunks
    have hch := hchunks ch (List.mem_cons_self ..)
    obtain ⟨q, hdec⟩ := hch
    have hcnt_add : ∃ cnt', cnt + 1#usize = ok cnt' ∧ cnt'.val = cnt.val + 1 := by
      have h1 : (1#usize).val = 1 := rfl
      have hle : cnt.val + (1#usize).val ≤ Usize.max := by rw [h1]; simp at hfit; omega
      have hlt : cnt.val + 1 < 2 ^ System.Platform.numBits := by
        have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by
          simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits]
        omega
      refine ⟨UScalar.ofNatCore (cnt.val + 1) hlt, ?_, rfl⟩
      simp [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, hlt, h1]
    obtain ⟨cnt', hcnt', hcnt'_val⟩ := hcnt_add
    have hne_zero : core.cmp.PartialEq.ne.trait_default
        aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31
        aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = ok false := by
      unfold core.cmp.PartialEq.ne.trait_default
      change (do let b ← aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO; ok !b) = ok false
      rw [qm31_eq_canon_spec _ _ qm31_zero_canon qm31_zero_canon]
      simp
    unfold r1_wire.validate_record_fields_loop
    have hrest_fit : cnt'.val + rest.length ≤ Usize.max := by
      rw [hcnt'_val]; simp at hfit; omega
    have hrest_ch : ∀ s ∈ rest, ∃ q,
        aspis_core.field.wide_exact.WideExact.from_le_bytes s =
          ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO }) :=
      fun s hs => hchunks s (List.mem_cons_of_mem ch hs)
    apply loop_cont_step _ _ _ _ ?_ (ih rem cnt' hrest_fit hrest_ch)
    unfold r1_wire.validate_record_fields_loop.body
    have hnext_it : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorChunksExact U8)
        { iter := { chunks := ch :: rest, remainder := rem }, count := cnt } =
        ok (some (cnt, ch), { iter := { chunks := rest, remainder := rem }, count := cnt' }) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.iter.traits.iterator.IteratorChunksExact,
        core.slice.iter.IteratorChunksExact.next, hcnt']
    rw [hnext_it, bind_ok]
    show (do let o1 ← aspis_core.field.wide_exact.WideExact.from_le_bytes ch; _) = _
    simp only [bind_tc_eq, hdec, bind_ok, aspis_core.field.wide_exact.WideExact.impl.c1, hne_zero,
      Bool.false_eq_true, ↓reduceIte]

private lemma encode_value_slice_loop_total_28
    (wv : Array aspis_core.field.wide_exact.WideExact 28#usize)
    (hwv : ∀ i < 28, ∃ q, CanonQM31 q ∧ wv.val[i]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO }) :
    ∀ (n : Nat) (out : alloc.vec.Vec U8) (idx : Usize),
      idx.val ≤ 28 → 28 - idx.val = n →
      ValidChunks idx.val out.val →
      ∃ enc, r1_wire.encode_value_slice_loop (Array.to_slice wv) out idx = ok enc ∧
        ValidChunks 28 enc.val := by
  intro n
  induction n with
  | zero =>
    intro out idx hle hn hv
    have hlen : (Array.to_slice wv).val.length = 28 := by simpa [Array.to_slice] using wv.property
    have hge : ¬ idx < Slice.len (Array.to_slice wv) := by
      intro hlt
      have hlt' : idx.val < (Slice.len (Array.to_slice wv)).val := hlt
      simp [Slice.len, Array.to_slice, hlen] at hlt'
      omega
    have hidx28 : idx.val = 28 := by omega
    refine ⟨out, ?_, by rwa [← hidx28]⟩
    unfold r1_wire.encode_value_slice_loop
    apply loop_done_step
    unfold r1_wire.encode_value_slice_loop.body
    simp only [hge, ↓reduceIte]
  | succ m ih =>
    intro out idx hle hn hv
    have hlen : (Array.to_slice wv).val.length = 28 := by simpa [Array.to_slice] using wv.property
    have hlt : idx < Slice.len (Array.to_slice wv) := by
      change idx.val < (Slice.len (Array.to_slice wv)).val
      simp [Slice.len, Array.to_slice, hlen]; omega
    have hil : idx.val < wv.val.length := by have h := wv.property; change wv.val.length = 28 at h; omega
    have hidx : Slice.index_usize (Array.to_slice wv) idx = ok wv.val[idx.val]! := by
      simp [Slice.index_usize, Array.to_slice, List.getElem?_eq_getElem hil, List.getElem!_eq_getElem?_getD]
    obtain ⟨q, cq, hq⟩ := hwv idx.val (by omega)
    obtain ⟨bytes, hto, hfrom⟩ := wide_exact_to_le_bytes_roundtrip q cq
    have hout_len : out.val.length = 32 * idx.val := validChunks_length hv
    have hblen : bytes.val.length = 32 := bytes.property
    have hfit : out.val.length + (Array.to_slice bytes).val.length ≤ Usize.max := by
      have := usize_max_ge
      simp [Array.to_slice, hblen, hout_len]; omega
    obtain ⟨out1, hext, hout1_val⟩ := vec_extend_u8_total out (Array.to_slice bytes) hfit
    have hv_one : ValidChunks 1 bytes.val := by
      refine ⟨bytes.val, [], q, hblen, by simp, ?_, rfl⟩
      simpa only [Array.to_slice] using hfrom
    have hi1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      usize_wrapping_add_val idx 1#usize (by change idx.val + 1 < 4294967296; omega)
    have hv1 : ValidChunks (Usize.wrapping_add idx 1#usize).val out1.val := by
      rw [hi1, hout1_val]
      simpa [Array.to_slice] using validChunks_append hv hv_one
    obtain ⟨enc, henc, hv28⟩ := ih out1 (Usize.wrapping_add idx 1#usize) (by omega) (by omega) hv1
    refine ⟨enc, ?_, hv28⟩
    unfold r1_wire.encode_value_slice_loop
    apply loop_cont_step _ _ _ _ ?_ henc
    unfold r1_wire.encode_value_slice_loop.body
    simp only [hlt, ↓reduceIte, hidx, hq, hto, lift, hext, bind_ok]

private lemma row_val_sumcheck (round : U32) (hr : round.val < 10) :
    (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val = 15 + round.val := by
  have hcast : (UScalar.cast .U8 round).val = round.val := by
    rw [UScalar.cast_val_eq]
    change round.val % 256 = round.val
    exact Nat.mod_eq_of_lt (by omega)
  rw [U8.wrapping_add_val_eq, hcast, UScalar.size_def]
  have h15 : (15#u8).val = 15 := rfl
  rw [h15]
  exact Nat.mod_eq_of_lt (by change 15 + round.val < 256; omega)

private lemma row_shape_sumcheck (round : U32) (hr : round.val < 10) :
    r1_wire.row_shape (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) =
      ok (some (2#u8, 896#usize)) := by
  have hrow := row_val_sumcheck round hr
  set r := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
  have hmul : Usize.wrapping_mul 28#usize 32#usize = 896#usize := by
    apply UScalar.eq_of_val_eq
    have h28 : (28#usize).val = 28 := rfl
    have h32 : (32#usize).val = 32 := rfl
    have h896 : (896#usize).val = 896 := rfl
    rw [usize_wrapping_mul_val 28#usize 32#usize (by rw [h28, h32]; omega), h28, h32, h896]
  have hcases : r = 15#u8 ∨ r = 16#u8 ∨ r = 17#u8 ∨ r = 18#u8 ∨ r = 19#u8 ∨
      r = 20#u8 ∨ r = 21#u8 ∨ r = 22#u8 ∨ r = 23#u8 ∨ r = 24#u8 := by
    have hv : r.val = 15 ∨ r.val = 16 ∨ r.val = 17 ∨ r.val = 18 ∨ r.val = 19 ∨
        r.val = 20 ∨ r.val = 21 ∨ r.val = 22 ∨ r.val = 23 ∨ r.val = 24 := by omega
    rcases hv with h | h | h | h | h | h | h | h | h | h <;>
      [left; (right; left); (right; right; left); (right; right; right; left);
       (right; right; right; right; left); (right; right; right; right; right; left);
       (right; right; right; right; right; right; left); (right; right; right; right; right; right; right; left);
       (right; right; right; right; right; right; right; right; left);
       (right; right; right; right; right; right; right; right; right)] <;>
      exact UScalar.eq_of_val_eq h
  change r1_wire.row_shape r = ok (some (2#u8, 896#usize))
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;>
    (rw [h]; unfold r1_wire.row_shape; split <;>
     first | contradiction | (split_ifs <;> first | (simp only [hmul, lift, bind_ok]) | (exfalso; revert ‹_›; decide)))

/-- Full wire-encoding, framing, and `parse_record` totality for one sumcheck round (`round < 10`)
    on canonical polynomial coefficients. -/
theorem encode_and_record_total_round
    (round : U32) (hr : round.val < 10)
    (coeffs : Array aspis_core.field.QM31 28#usize)
    (cc : ∀ i < 28, CanonQM31 coeffs.val[i]!) :
    ∃ wv enc wire,
      host_sumcheck.wide_values coeffs = ok wv ∧
      r1_wire.encode_value_slice (Array.to_slice wv) = ok enc ∧
      r1_wire.record (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref enc) = ok (.Ok wire) ∧
      wire.val.length = 901 ∧
      r1_wire.parse_record (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref wire) =
        ok (.Ok (alloc.vec.Vec.deref enc)) := by
  obtain ⟨wv, hwv, hwv_spec⟩ := wide_values_total coeffs cc
  obtain ⟨enc, henc, hv28⟩ := encode_value_slice_loop_total_28 wv
    (fun i hi => ⟨coeffs.val[i]!, cc i hi, hwv_spec i hi⟩)
    28 (alloc.vec.Vec.new U8) 0#usize (by decide) rfl rfl
  have henc' : r1_wire.encode_value_slice (Array.to_slice wv) = ok enc := henc
  have henc_len : enc.val.length = 896 := by
    have := validChunks_length hv28; omega
  set row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
  have hrow_val : row.val = 15 + round.val := row_val_sumcheck round hr
  have hshape := row_shape_sumcheck round hr
  have hval_fields : r1_wire.validate_record_fields row (alloc.vec.Vec.deref enc) = ok (.Ok ()) := by
    unfold r1_wire.validate_record_fields
    unfold core.slice.Slice.chunks_exact
    have h32 : (32#usize).val > 0 := by decide
    simp only [h32, ↓reduceDIte, bind_tc_eq, bind_ok]
    simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_eq, bind_ok]
    apply validate_record_fields_loop_ok row
    · have hlen_chunks : (List.toChunksExact 32 (by decide) enc.val).1.length = 28 := by
        have : ∀ n l, ValidChunks n l → (List.toChunksExact 32 (by decide) l).1.length = n := by
          intro n
          induction n with
          | zero => intro l hl; subst hl; rw [toChunksExact_nil_32]; rfl
          | succ k ih =>
            intro l ⟨c, rest, _, hc, hl, _, hr⟩
            subst hl
            rw [toChunksExact_append_32 c rest hc]; simp [ih rest hr]
        exact this 28 enc.val hv28
      have hmax := usize_max_ge
      change (0#usize).val + ((List.toChunksExact 32 (by decide) (alloc.vec.Vec.deref enc).val).1.attach.map _).length ≤ Usize.max
      rw [List.length_map, List.length_attach]
      have hderef : (alloc.vec.Vec.deref enc).val = enc.val := by simp [alloc.vec.Vec.deref]
      rw [hderef, hlen_chunks]
      have h0 : (0#usize).val = 0 := rfl
      omega
    · intro s hs
      have hderef : (alloc.vec.Vec.deref enc).val = enc.val := by simp [alloc.vec.Vec.deref]
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hs
      obtain ⟨c, hc, rfl⟩ := hs
      rw [hderef] at hc
      obtain ⟨_, q, hdec⟩ := validChunks_toChunksExact hv28 c hc
      exact ⟨q, hdec⟩
  have hsz_cast : UScalar.cast .U32 896#usize = 896#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]; rfl
  set hdr := core.num.U32.to_le_bytes (UScalar.cast .U32 896#usize)
  have hhdr_len : hdr.val.length = 4 := hdr.property
  have h5add : Usize.wrapping_add 5#usize 896#usize = 901#usize := by
    apply UScalar.eq_of_val_eq
    have h5 : (5#usize).val = 5 := rfl
    have h896 : (896#usize).val = 896 := rfl
    have h901 : (901#usize).val = 901 := rfl
    rw [usize_wrapping_add_val 5#usize 896#usize (by rw [h5, h896]; omega), h5, h896, h901]
  have hcap : (alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize 896#usize)).val = [] := rfl
  obtain ⟨out1, hout1, hout1_val⟩ := vec_push_u8_total
    (alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize 896#usize)) 2#u8
    (by rw [hcap]; simp; have := usize_max_ge; omega)
  rw [hcap, List.nil_append] at hout1_val
  obtain ⟨out2, hout2, hout2_val⟩ := vec_extend_u8_total out1 (Array.to_slice hdr)
    (by have := usize_max_ge
        have hlen1 : out1.val.length = 1 := by simp [hout1_val]
        have hlenh : (Array.to_slice hdr).val.length = 4 := by simpa [Array.to_slice] using hhdr_len
        omega)
  obtain ⟨wire, hwire, hwire_val⟩ := vec_extend_u8_total out2 (alloc.vec.Vec.deref enc)
    (by have := usize_max_ge
        have hlen2 : out2.val.length = 5 := by
          have : (Array.to_slice hdr).val.length = 4 := by simpa [Array.to_slice] using hhdr_len
          simp [hout2_val, hout1_val, this]
        have hlene : (alloc.vec.Vec.deref enc).val.length = 896 := by simpa [alloc.vec.Vec.deref] using henc_len
        omega)
  have hwire_list : wire.val = 2#u8 :: hdr.val ++ enc.val := by
    simp [hwire_val, hout2_val, hout1_val, Array.to_slice, alloc.vec.Vec.deref]
  have hwire_len : wire.val.length = 901 := by
    rw [hwire_list]; simp [hhdr_len, henc_len]
  have hparse : r1_wire.parse_record row (alloc.vec.Vec.deref wire) = ok (.Ok (alloc.vec.Vec.deref enc)) := by
    unfold r1_wire.parse_record
    rw [hshape, bind_ok]
    dsimp +zeta
    have hlen_ok : (Slice.len (alloc.vec.Vec.deref wire) != 901#usize) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      change (alloc.vec.Vec.deref wire).val.length = (901#usize).val
      simpa [alloc.vec.Vec.deref] using hwire_len
    simp only [lift, bind_tc_eq, bind_ok, h5add, hlen_ok, Bool.false_eq_true, ↓reduceIte]
    have hidx0 : Slice.index_usize (alloc.vec.Vec.deref wire) 0#usize = ok 2#u8 := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwire_list]
    simp only [hidx0, bind_tc_eq, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hhdr_eq : hdr = core.num.U32.to_le_bytes 896#u32 := by
      simp only [hdr, hsz_cast]
    have hhdr_val_eq : hdr.val = [hdr.val[0]!, hdr.val[1]!, hdr.val[2]!, hdr.val[3]!] := by
      match h : hdr.val, hhdr_len with
      | [b0, b1, b2, b3], _ => rfl
    set b0 := hdr.val[0]!
    set b1 := hdr.val[1]!
    set b2 := hdr.val[2]!
    set b3 := hdr.val[3]!
    have hwl : wire.val = 2#u8 :: b0 :: b1 :: b2 :: b3 :: enc.val := by
      rw [hwire_list, hhdr_val_eq]; rfl
    have hi1 : Slice.index_usize (alloc.vec.Vec.deref wire) 1#usize = ok b0 := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwl]
    have hi2 : Slice.index_usize (alloc.vec.Vec.deref wire) 2#usize = ok b1 := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwl]
    have hi3 : Slice.index_usize (alloc.vec.Vec.deref wire) 3#usize = ok b2 := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwl]
    have hi4 : Slice.index_usize (alloc.vec.Vec.deref wire) 4#usize = ok b3 := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwl]
    simp only [hi1, hi2, hi3, hi4, lift, bind_tc_eq, bind_ok]
    have hrt : core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = 896#u32 := by
      have hmk : Array.make 4#usize [b0, b1, b2, b3] = hdr := by
        have hv : (Array.make 4#usize [b0, b1, b2, b3]).val = hdr.val := by
          trans [b0, b1, b2, b3]
          · simp
          · exact hhdr_val_eq.symm
        have hln : ∀ {m : Nat} {a b : Data.ListN.ListN U8 m}, a.toList = b.toList → a = b := by
          intro m
          induction m with
          | zero => intro a b _; cases a; cases b; rfl
          | succ m ih =>
            intro a b h
            cases a with | cons x xs =>
            cases b with | cons y ys =>
              simp only [Data.ListN.ListN.toList] at h
              injection h with h1 h2
              subst h1
              exact congrArg _ (ih h2)
        have hmk' : (Array.make 4#usize [b0, b1, b2, b3]).list = hdr.list := hln hv
        cases h1 : Array.make 4#usize [b0, b1, b2, b3]
        cases h2 : hdr
        rw [h1, h2] at hmk'
        exact congrArg Std.Array.mk hmk'
      rw [hmk, hhdr_eq]
      exact I3.u32_roundtrip36 896#u32
    have hcast_back : UScalar.cast .Usize 896#u32 = 896#usize := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      have := usize_size_ge
      rw [UScalar.size_def] at this
      change 896 % 2 ^ UScalarTy.Usize.numBits = 896
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hrt, hcast_back, lift, bind_tc_eq, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hslice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (alloc.vec.Vec.deref wire) { start := 5#usize } =
        ok (alloc.vec.Vec.deref enc) := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
        core.slice.index.SliceIndexRangeFromUsizeSlice.index
      have h5le : (5#usize).val ≤ (alloc.vec.Vec.deref wire).val.length := by
        simp [alloc.vec.Vec.deref, hwl]
      simp only [h5le, ↓reduceIte]
      congr 1
      apply Slice.ext
      simp [Slice.drop, alloc.vec.Vec.deref, hwl]
    have hge14 : row ≥ 14#u8 := by change 14 ≤ row.val; omega
    simp only [hslice, hge14, ↓reduceIte, hval_fields, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    have h901 : 901 % Usize.size = 901 := by
      have hsz := usize_size_ge
      have heq : Usize.size = UScalar.size .Usize := by
        simp [Usize.size, UScalar.size_def, Usize.numBits, UScalarTy.numBits]
      rw [heq]
      exact Nat.mod_eq_of_lt (by omega)
    simp [h5add, hlen_ok, alloc.vec.Vec.deref, hwire_len, h901]
  have hrec : r1_wire.record row (alloc.vec.Vec.deref enc) = ok (.Ok wire) := by
    unfold r1_wire.record
    rw [hshape, bind_ok]
    have hlen_enc_eq : Slice.len (alloc.vec.Vec.deref enc) = 896#usize := by
      apply UScalar.eq_of_val_eq
      change (alloc.vec.Vec.deref enc).val.length = (896#usize).val
      simpa [alloc.vec.Vec.deref] using henc_len
    dsimp only [hdr] at hout2
    simp [hlen_enc_eq, lift, hout1, hout2, hwire, hparse, core.result.Result.Insts.CoreOpsTry.branch]
  exact ⟨wv, enc, wire, hwv, henc', hrec, hwire_len, hparse⟩

/-! ## Sampler and SemanticTranscript totality -/

private lemma usize_wrapping_sub_one (ju : Usize) (hpos : 0 < ju.val) :
    (Usize.wrapping_sub ju 1#usize).val = ju.val - 1 := by
  have h1 : (1#usize).val = 1 := rfl
  rw [Usize.wrapping_sub_val_eq, h1, UScalar.size_def]
  have hs := usize_size_ge
  rw [UScalar.size_def] at hs
  have hjb : ju.val < 2 ^ UScalarTy.Usize.numBits := ju.hBounds
  have : ju.val + (2 ^ UScalarTy.Usize.numBits - 1) = (ju.val - 1) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [this, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private lemma qm31_div_pass_loop_total :
    ∀ (j : Nat) (rank : Array U32 8#usize) (rem : U64) (ju : Usize),
      ju.val = j → j ≤ 8 →
      ∃ res, sampler.qm31_div_pass_loop rank rem ju = ok res := by
  intro j
  induction j with
  | zero =>
    intro rank rem ju hj _
    have hge : ¬ ju > 0#usize := by intro h; have : 0 < ju.val := h; omega
    refine ⟨(rank, rem), ?_⟩
    unfold sampler.qm31_div_pass_loop
    apply loop_done_step
    unfold sampler.qm31_div_pass_loop.body
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    intro rank rem ju hj hle
    have hgt : ju > 0#usize := by change 0 < ju.val; omega
    have hj1 : (Usize.wrapping_sub ju 1#usize).val = k := by
      rw [usize_wrapping_sub_one ju (by omega)]; omega
    have hrl : (Usize.wrapping_sub ju 1#usize).val < rank.val.length := by
      have h := rank.property; change rank.val.length = 8 at h; omega
    have hidx : ∃ x, Array.index_usize rank (Usize.wrapping_sub ju 1#usize) = ok x :=
      array_index_total rank (Usize.wrapping_sub ju 1#usize) (by change (Usize.wrapping_sub ju 1#usize).val < 8; omega)
    obtain ⟨x, hx⟩ := hidx
    set dividend : U64 := (U64.wrapping_shl rem 32#u32) ||| (core.convert.num.FromU64U32.from x)
    set p64 : U64 := core.convert.num.FromU64U32.from aspis_core.field.P
    have hp64_val : p64.val = M31P := by
      change (UScalar.cast .U64 aspis_core.field.P).val = M31P
      rw [UScalar.cast_val_eq]
      have hp : aspis_core.field.P.val = M31P := by unfold aspis_core.field.P; rfl
      rw [hp]; rfl
    have hp64_ne : (p64.bv != 0) = true := by
      rw [bne_iff_ne]
      intro h
      have h0 : p64.val = 0 := congrArg BitVec.toNat h
      rw [hp64_val] at h0; exact absurd h0 (by decide)
    have hp64_ne_val : (p64.val != 0) = true := by rw [bne_iff_ne, hp64_val]; decide
    have hdiv : ∃ q, dividend / p64 = ok q := by
      refine ⟨⟨dividend.bv.udiv p64.bv⟩, ?_⟩
      simp only [HDiv.hDiv, UScalar.div, hp64_ne, ↓reduceIte]
    have hmod : ∃ r, dividend % p64 = ok r := by
      refine ⟨⟨dividend.bv.umod p64.bv⟩, ?_⟩
      simp only [HMod.hMod, UScalar.rem, hp64_ne_val, ↓reduceIte]
    obtain ⟨q, hq⟩ := hdiv
    obtain ⟨r, hr⟩ := hmod
    have hupd : ∃ a, Array.update rank (Usize.wrapping_sub ju 1#usize) (UScalar.cast .U32 q) = ok a :=
      array_update_total rank (Usize.wrapping_sub ju 1#usize) (UScalar.cast .U32 q)
        (by change (Usize.wrapping_sub ju 1#usize).val < 8; omega)
    obtain ⟨a, ha⟩ := hupd
    obtain ⟨res, hres⟩ := ih a r (Usize.wrapping_sub ju 1#usize) hj1 (by omega)
    refine ⟨res, ?_⟩
    unfold sampler.qm31_div_pass_loop
    apply loop_cont_step _ _ _ _ ?_ hres
    unfold sampler.qm31_div_pass_loop.body
    dsimp only [dividend, p64] at hq hr
    simp [hgt, lift, hx, hq, ha, hr]

private lemma qm31_digits_loop0_total (block : Array U8 32#usize) :
    ∀ (n : Nat) (rank : Array U32 8#usize) (i : Usize),
      8 - i.val = n →
      ∃ out, sampler.qm31_digits_loop0 block rank i = ok out := by
  intro n
  induction n with
  | zero =>
    intro rank i hn
    have hge : ¬ i < 8#usize := by intro h; change i.val < 8 at h; omega
    refine ⟨rank, ?_⟩
    unfold sampler.qm31_digits_loop0
    apply loop_done_step
    unfold sampler.qm31_digits_loop0.body
    simp only [hge, ↓reduceIte]
  | succ m ih =>
    intro rank i hn
    have hlt : i < 8#usize := by change i.val < 8; omega
    have h4 : (4#usize).val = 4 := rfl
    have hst : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      rw [usize_wrapping_mul_val 4#usize i (by rw [h4]; omega), h4]
    have hbl : block.val.length = 32 := block.property
    have hidx : ∀ (k : Usize), k.val < 32 → ∃ b, Array.index_usize block k = ok b := by
      intro k hk
      refine ⟨block.val[k.val]!, by simp [Array.index_usize, List.getElem?_eq_getElem (by omega : k.val < block.val.length), List.getElem!_eq_getElem?_getD]⟩
    have ha1 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize).val = 4 * i.val + 1 := by
      have h1 : (1#usize).val = 1 := rfl
      rw [usize_wrapping_add_val _ 1#usize (by rw [hst, h1]; omega), hst, h1]
    have ha2 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize).val = 4 * i.val + 2 := by
      have h2 : (2#usize).val = 2 := rfl
      rw [usize_wrapping_add_val _ 2#usize (by rw [hst, h2]; omega), hst, h2]
    have ha3 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize).val = 4 * i.val + 3 := by
      have h3 : (3#usize).val = 3 := rfl
      rw [usize_wrapping_add_val _ 3#usize (by rw [hst, h3]; omega), hst, h3]
    obtain ⟨b0, hb0⟩ := hidx (Usize.wrapping_mul 4#usize i) (by omega)
    obtain ⟨b1, hb1⟩ := hidx (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize) (by omega)
    obtain ⟨b2, hb2⟩ := hidx (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize) (by omega)
    obtain ⟨b3, hb3⟩ := hidx (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize) (by omega)
    set w := core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])
    have hupd : ∃ a, Array.update rank i w = ok a :=
      array_update_total rank i w (by change i.val < 8; omega)
    obtain ⟨a, ha⟩ := hupd
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize (by change i.val + 1 < 4294967296; omega)
    obtain ⟨out, hout⟩ := ih a (Usize.wrapping_add i 1#usize) (by omega)
    refine ⟨out, ?_⟩
    unfold sampler.qm31_digits_loop0
    apply loop_cont_step _ _ _ _ ?_ hout
    unfold sampler.qm31_digits_loop0.body
    dsimp only [w] at ha
    simp only [hlt, ↓reduceIte, lift, bind_tc_eq, bind_ok, hb0, hb1, hb2, hb3, ha]

private lemma qm31_digits_loop1_total :
    ∀ (n : Nat) (rank : Array U32 8#usize) (digits : Array U32 4#usize) (i : Usize),
      4 - i.val = n →
      ∃ out, sampler.qm31_digits_loop1 rank digits i = ok out := by
  intro n
  induction n with
  | zero =>
    intro rank digits i hn
    have hge : ¬ i < 4#usize := by intro h; change i.val < 4 at h; omega
    refine ⟨digits, ?_⟩
    unfold sampler.qm31_digits_loop1
    apply loop_done_step
    unfold sampler.qm31_digits_loop1.body
    simp only [hge, ↓reduceIte]
  | succ m ih =>
    intro rank digits i hn
    have hlt : i < 4#usize := by change i.val < 4; omega
    obtain ⟨⟨q, rem⟩, hdiv⟩ := qm31_div_pass_loop_total 8 rank 0#u64 8#usize rfl (by omega)
    have hpass : sampler.qm31_div_pass rank = ok (q, UScalar.cast .U32 rem) := by
      unfold sampler.qm31_div_pass
      simp [hdiv, lift]
    have hupd : ∃ a, Array.update digits i (UScalar.cast .U32 rem) = ok a :=
      array_update_total digits i (UScalar.cast .U32 rem) (by change i.val < 4; omega)
    obtain ⟨a, ha⟩ := hupd
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize (by change i.val + 1 < 4294967296; omega)
    obtain ⟨out, hout⟩ := ih q a (Usize.wrapping_add i 1#usize) (by omega)
    refine ⟨out, ?_⟩
    unfold sampler.qm31_digits_loop1
    apply loop_cont_step _ _ _ _ ?_ hout
    unfold sampler.qm31_digits_loop1.body
    simp [hlt, hpass, ha, lift]

theorem qm31_sample_total (block : Array U8 32#usize) :
    ∃ q, sampler.qm31_sample block = ok q ∧ CanonQM31 q := by
  obtain ⟨rank1, h0⟩ := qm31_digits_loop0_total block 8 (Array.repeat 8#usize 0#u32) 0#usize rfl
  obtain ⟨digits, h1⟩ := qm31_digits_loop1_total 4 rank1 (Array.repeat 4#usize 0#u32) 0#usize rfl
  have hdig : sampler.qm31_digits block = ok digits := by
    unfold sampler.qm31_digits
    simp only [h0, h1, bind_tc_eq, bind_ok]
  have hdlen : digits.val.length = 4 := digits.property
  have hi : ∀ k : Usize, k.val < 4 → Array.index_usize digits k = ok digits.val[k.val]! := by
    intro k hk
    simp [Array.index_usize, List.getElem?_eq_getElem (by omega : k.val < digits.val.length), List.getElem!_eq_getElem?_getD]
  have hq : sampler.qm31_sample block =
      ok { c0 := { a := digits.val[0]!, b := digits.val[1]! },
           c1 := { a := digits.val[2]!, b := digits.val[3]! } } := by
    unfold sampler.qm31_sample
    simp only [hdig, hi 0#usize (by decide), hi 1#usize (by decide),
      hi 2#usize (by decide), hi 3#usize (by decide), aspis_core.field.CM31.new, bind_tc_eq, bind_ok]
    rfl
  exact ⟨_, hq, I3.qm31_sample_canon27 block _ hq⟩

/-- Totality of `r1_wire.SemanticTranscript.semantic` for a sumcheck round (`round < 10`) when
    `digest.digest` is total, `transcript.next_row = 15 + round`, and `parse_record` succeeds. -/
theorem semantic_total_round
    {H : Type} (digest : aspis_core.digest.Digest32 H)
    (hdigest_total : ∀ (h : H) (s : Slice (Slice U8)), ∃ out, digest.digest h s = ok out)
    (transcript : r1_wire.SemanticTranscript H)
    (round : U32) (hr : round.val < 10)
    (hnext : transcript.next_row = U8.wrapping_add 15#u8 (UScalar.cast .U8 round))
    (framed : Slice U8)
    (parsed : Slice U8)
    (hparse : r1_wire.parse_record (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) framed = ok (.Ok parsed)) :
    ∃ chal t',
      r1_wire.SemanticTranscript.semantic digest transcript
        (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) framed = ok (.Ok chal, t') ∧
      CanonQM31 chal ∧
      t'.next_row = U8.wrapping_add transcript.next_row 1#u8 := by
  set row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
  have hrow_val : row.val = 15 + round.val := row_val_sumcheck round hr
  have hnotgt : ¬ row > 24#u8 := by intro h; have : 24 < row.val := h; omega
  have hne : (row != transcript.next_row) = false := by rw [hnext]; simp
  obtain ⟨absorbed, habs⟩ := hdigest_total transcript.hash
    (Array.to_slice (Array.make 3#usize [Array.to_slice transcript.state,
      Array.to_slice (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]), framed]))
  obtain ⟨block, hblk⟩ := hdigest_total transcript.hash
    (Array.to_slice (Array.make 2#usize [Array.to_slice absorbed, Array.to_slice (Array.make 1#usize [1#u8])]))
  obtain ⟨nextState, hnst⟩ := hdigest_total transcript.hash
    (Array.to_slice (Array.make 2#usize [Array.to_slice absorbed, Array.to_slice (Array.make 1#usize [2#u8])]))
  obtain ⟨chal, hchal, cchal⟩ := qm31_sample_total block
  have hsbv : r1_wire.SemanticTranscript.sample_block_validated digest transcript row framed =
      ok (.Ok block, { transcript with state := nextState, next_row := U8.wrapping_add transcript.next_row 1#u8 }) := by
    unfold r1_wire.SemanticTranscript.sample_block_validated
    simp only [hne, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_eq, bind_ok, habs, hblk, hnst]
  have hsb : r1_wire.SemanticTranscript.sample_block digest transcript row framed =
      ok (.Ok block, { transcript with state := nextState, next_row := U8.wrapping_add transcript.next_row 1#u8 }) := by
    unfold r1_wire.SemanticTranscript.sample_block
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hparse, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_eq, bind_ok, hsbv]
  refine ⟨chal, { transcript with state := nextState, next_row := U8.wrapping_add transcript.next_row 1#u8 }, ?_, cchal, rfl⟩
  unfold r1_wire.SemanticTranscript.semantic
  simp only [hnotgt, ↓reduceIte, bind_tc_eq]
  rw [hsb, bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry.branch, hchal]

#print axioms vec_extend_u8_total
#print axioms encode_and_record_total_round
#print axioms qm31_sample_total
#print axioms semantic_total_round
end Pin3Con
