import AspisDeliveryCarrierModel26

/-! `check_model26`: the emitted `check_delivery_carrier_bytes_v1` equals `carrierModel26` on every
input. A model rejection is the emitted error return; a model digest step is the emitted
hashv / to_bytes / comparison tail over a slice whose bytes are the model's tail. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace AspisRefine.Carrier26
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2 AspisRefine.PoolHash1
open aspis_statement.pool_v1.delivery_digest

@[simp] theorem uv496 : (496#usize : Usize).val = 496 := rfl
@[simp] theorem uv4 : (4#usize : Usize).val = 4 := rfl
@[simp] theorem uv5 : (5#usize : Usize).val = 5 := rfl
@[simp] theorem uv208 : (208#usize : Usize).val = 208 := rfl

@[simp] theorem tsv26 {N : Usize} (a : Array U8 N) : a.to_slice.val = a.val := by
  simp [Array.to_slice]

theorem bne_usize26 (x y : Usize) : (x != y) = decide (x.val ≠ y.val) := by
  by_cases h : x = y
  · subst h; simp
  · have : x.val ≠ y.val := fun e => h (by scalar_tac)
    simp [h, this]

theorem bne_u8_26 (x y : U8) : (x != y) = decide (x ≠ y) := by
  by_cases h : x = y <;> simp [h]

/-- The emitted return of a model outcome. -/
def outcomeR26 (o : Outcome26) (exp : Array U8 32#usize) :
    Result (core.result.Result Unit solana_program_error.ProgramError) :=
  match o with
  | .reject e => rejectR26 e
  | .digest t => if h : t.length ≤ Usize.max then digestR26 (Slice.from t h) exp else .fail .panic

theorem check_model26 (row : OptionTry26) (d : Slice U8) (prog : Array U8 32#usize) (w : Bool)
    (exp : Array U8 32#usize) :
    pair_forest.check_delivery_carrier_bytes_v1 d prog w exp = outcomeR26 (carrierModel26 d.val prog.val w) exp := by
  have hd := d.property
  unfold carrierModel26 pair_forest.check_delivery_carrier_bytes_v1
  by_cases h2 : d.val.length < 2
  · have : Slice.len d < 2#usize := by scalar_tac
    simp only [h2, ite_true, this, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
  have n2 : ¬ Slice.len d < 2#usize := by scalar_tac
  simp only [h2, n2, ite_false, if_false]
  have ws : (Usize.wrapping_sub (Slice.len d) 2#usize).val = d.val.length - 2 := by
    rw [wrap_sub26 _ _ (by simp [Slice.len_val, Slice.length]; omega)]; simp [Slice.len_val, Slice.length]
  simp only [lift, bind_ok, u16_26 row, ws]
  rcases hc : u16At26 d.val (d.val.length - 2) with _ | cur
  · simp only [rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
  simp only []
  by_cases c0 : cur.val = 0
  · have : cur = 0#usize := by scalar_tac
    simp only [c0, ite_true]
    simp only [this, ite_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
  have nc0 : ¬ cur = 0#usize := fun e => c0 (by rw [e]; rfl)
  simp only [c0, nc0, ite_false, if_false]
  obtain ⟨r1, hr1, vr1⟩ := ranges26 row d cur
  rw [hr1]
  simp only [bind_ok]
  rcases r1 with _ | ⟨p, b, l⟩
  · simp only [Option.map_none] at vr1
    rw [← vr1]
    simp only [rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
  simp only [Option.map_some] at vr1
  rw [← vr1]
  split
  · rename_i hh; simp at hh
  rename_i r hh
  simp only [Option.some.injEq] at hh
  subst hh
  simp only [Aeneas.Std.uncurry]
  obtain ⟨pb, -, -, pbig, -⟩ := ranges_bound26 _ _ _ _ _ vr1.symm
  have wp : (Usize.wrapping_add p 32#usize).val = p.val + 32 := by
    rw [wrap_add26 _ _ (by simp; scalar_tac)]; simp
  obtain ⟨sp, hsp, vsp⟩ := range26 d p (Usize.wrapping_add p 32#usize) (by rw [wp]; omega) (by rw [wp]; exact pb)
  simp only [hsp, full26, slice_ne26, bind_ok, vsp, wp, tsv26]
  by_cases cp : d.val.slice p.val (p.val + 32) ≠ prog.val
  · simp only [cp, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
  simp only [cp, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
  have wc : (Usize.wrapping_sub cur 1#usize).val = cur.val - 1 := by
    rw [wrap_sub26 _ _ (by simp; omega)]; simp
  obtain ⟨r2, hr2, vr2⟩ := ranges26 row d (Usize.wrapping_sub cur 1#usize)
  rw [hr2]
  simp only [bind_ok]
  rw [wc] at vr2
  rcases r2 with _ | ⟨q, body, len⟩
  · simp only [Option.map_none] at vr2
    rw [← vr2]
    simp only [rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
  simp only [Option.map_some] at vr2
  rw [← vr2]
  split
  · rename_i hh; simp at hh
  rename_i r hh
  simp only [Option.some.injEq] at hh
  subst hh
  simp only [Aeneas.Std.uncurry]
  obtain ⟨qb, bq, bl, qbig, lbig⟩ := ranges_bound26 _ _ _ _ _ vr2.symm
  have wq : (Usize.wrapping_add q 32#usize).val = q.val + 32 := by
    rw [wrap_add26 _ _ (by simp; scalar_tac)]; simp
  obtain ⟨sq, hsq, vsq⟩ := range26 d q (Usize.wrapping_add q 32#usize) (by rw [wq]; omega) (by rw [wq]; exact qb)
  simp only [hsq, full26, slice_ne26, bind_ok, vsq, wq, tsv26]
  by_cases cq : d.val.slice q.val (q.val + 32) ≠ POOL_V1_DELIVERY_CARRIER_PROGRAM.val
  · simp only [cq, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
  simp only [cq, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
  rw [carrier_bytes26, bne_usize26]
  by_cases cl : len.val ≠ 496
  · simp only [cl, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, uv496]
  have cl' : len.val = 496 := by omega
  simp only [cl, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true, cl', uv496, not_true_eq_false]
  have wb : (Usize.wrapping_add body len).val = body.val + len.val := by
    rw [wrap_add26 _ _ (by scalar_tac)]
  obtain ⟨c, hcar, vc⟩ := range26 d body (Usize.wrapping_add body len) (by rw [wb]; omega) (by rw [wb]; omega)
  simp only [hcar, bind_ok, wb]
  have vc' : c.val = d.val.slice body.val (body.val + 496) := by rw [vc, wb, cl']
  have clen : c.val.length = 496 := by
    rw [vc']; simp only [List.slice, List.length_take, List.length_drop]; omega
  obtain ⟨m4, hm4, vm4⟩ := range_to26 c 4#usize (by simp; omega)
  simp only [hm4, full26, slice_ne26, bind_ok, vm4, tsv26, ← vc']
  simp only [uv4]
  by_cases cm : c.val.slice 0 4 ≠ POOL_V1_DELIVERY_CARRIER_MAGIC.val
  · cases w <;> simp only [cm, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
  have cm' : ¬ (c.val.slice 0 4 ≠ POOL_V1_DELIVERY_CARRIER_MAGIC.val) := cm
  rw [idx26 c 4#usize (by simp; omega), version26, kind_offset26, idx26 c 5#usize (by simp; omega)]
  simp only [bne_u8_26, uv4, uv5]
  cases w
  · simp only [cm', decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true, bind_ok, false_and]
    by_cases c4 : c.val[4]! = 1#u8
    swap
    · simp only [c4, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
    try simp only [c4, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
    by_cases c5 : c.val[5]! = 1#u8
    swap
    · simp only [c5, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
    try simp only [c5, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
    obtain ⟨t, ht, vt⟩ := range_from26 c POOL_V1_DELIVERY_TRANSFER_RANGE_START (by rw [transfer_start26]; simp; omega)
    rw [transfer_start26] at ht vt
    have tl : (c.val.drop 208).length ≤ Usize.max := by have := t.property; rw [vt] at this; simpa using this
    have te : t = Slice.from (c.val.drop 208) tl := by apply Slice.ext; rw [vt]; simp [Slice.from_val]
    simp only [transfer_start26, withdrawal_start26, ht, bind_ok, outcomeR26, ite_true, ite_false, Bool.false_eq_true, tl, _root_.dite_true, ← te, ne_eq,
      not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, decide_false, decide_true]
    simp only [digestR26, lift, bind_ok, rejectR26]
  · simp only [cm', decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true, bind_ok, true_and]
    by_cases c4 : c.val[4]! = 1#u8
    swap
    · simp only [c4, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
    try simp only [c4, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
    by_cases c5 : c.val[5]! = 2#u8
    swap
    · simp only [c5, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
    try simp only [c5, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
    rw [transfer_start26, loop26 c (by omega) (352 - 208) 208#usize false (by simp)]
    simp only [bind_ok, uv208]
    by_cases cz : nonzeroFrom26 c.val 208 false = true
    · simp only [cz, ite_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
    simp only [cz, ite_false, Bool.false_eq_true]
    obtain ⟨t, ht, vt⟩ := range_from26 c POOL_V1_DELIVERY_WITHDRAWAL_RANGE_START (by rw [withdrawal_start26]; simp; omega)
    rw [withdrawal_start26] at ht vt
    have tl : (c.val.drop 352).length ≤ Usize.max := by have := t.property; rw [vt] at this; simpa using this
    have te : t = Slice.from (c.val.drop 352) tl := by apply Slice.ext; rw [vt]; simp [Slice.from_val]
    simp only [transfer_start26, withdrawal_start26, ht, bind_ok, outcomeR26, ite_true, ite_false, Bool.false_eq_true, tl, _root_.dite_true, ← te, ne_eq,
      not_false_eq_true, not_true_eq_false, false_and, and_false, true_and, decide_false, decide_true]
    simp only [digestR26, lift, bind_ok, rejectR26]

#print axioms check_model26
end AspisRefine.Carrier26
end
