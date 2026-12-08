import AspisDeliveryCarrierModel26

/-! `check_model26`: the emitted v2-only `check_delivery_carrier_bytes_v1` equals `carrierModel26`
on every input. A model rejection is the emitted error return; a model digest step is the emitted
hashv / to_bytes / comparison tail over a slice whose bytes are `carrier[208..]`.

Explicit refusal and acceptance corollaries:
- `legacy_v1_carrier_refused26`: any carrier with version byte 1 (including all 496-byte legacy v1
  carriers, for transfer or withdrawal, and for any expected digest) is refused with
  `InvalidDeliveryCarrier`.
- `carrier_too_short_refused26` / `carrier_too_long_refused26`: lengths below 320 or above 2700
  are refused with `InvalidDeliveryCarrier`.
- `carrier_zero_scheme_refused26`: a zero scheme byte at offset 12 is refused with
  `InvalidDeliveryCarrier`.
- `carrier_v2_reduces_to_digest26`: any carrier satisfying the v2 framing, length bounds [320, 2700],
  magic ASC8, version 2, matching transition kind, and nonzero scheme byte reduces to `digestR26`
  over `carrier[208..]`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace AspisRefine.Carrier26
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2 AspisRefine.PoolHash1
open aspis_statement.pool_v1.delivery_digest

@[simp] theorem uv320 : (320#usize : Usize).val = 320 := rfl
@[simp] theorem uv2700 : (2700#usize : Usize).val = 2700 := rfl
@[simp] theorem uv4 : (4#usize : Usize).val = 4 := rfl
@[simp] theorem uv5 : (5#usize : Usize).val = 5 := rfl
@[simp] theorem uv12 : (12#usize : Usize).val = 12 := rfl
@[simp] theorem uv208 : (208#usize : Usize).val = 208 := rfl

@[simp] theorem tsv26 {N : Usize} (a : Array U8 N) : a.to_slice.val = a.val := by
  simp [Array.to_slice]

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
  rw [min_bytes26, max_bytes26]
  by_cases hlt : len.val < 320
  · have hlt' : len < 320#usize := by simp only [UScalar.lt_equiv, uv320]; exact hlt
    simp only [hlt, hlt', ite_true, rejectR26, outcomeR26, bind_ok]
  have nlt : ¬ len < 320#usize := by simp only [UScalar.lt_equiv, uv320]; exact hlt
  simp only [hlt, nlt, ite_false, if_false]
  by_cases hgt : len.val > 2700
  · have hgt' : len > 2700#usize := by simp only [gt_iff_lt, UScalar.lt_equiv, uv2700]; exact hgt
    simp only [hgt, hgt', ite_true, rejectR26, outcomeR26, bind_ok]
  have ngt : ¬ len > 2700#usize := by simp only [gt_iff_lt, UScalar.lt_equiv, uv2700]; exact hgt
  simp only [hgt, ngt, ite_false, if_false]
  have wb : (Usize.wrapping_add body len).val = body.val + len.val := by
    rw [wrap_add26 _ _ (by scalar_tac)]
  obtain ⟨c, hcar, vc⟩ := range26 d body (Usize.wrapping_add body len) (by rw [wb]; omega) (by rw [wb]; omega)
  simp only [hcar, bind_ok, wb]
  have vc' : c.val = d.val.slice body.val (body.val + len.val) := by rw [vc, wb]
  have clen : c.val.length = len.val := by
    rw [vc']; simp only [List.slice, List.length_take, List.length_drop]; omega
  obtain ⟨m4, hm4, vm4⟩ := range_to26 c 4#usize (by simp; omega)
  simp only [hm4, full26, slice_ne26, bind_ok, vm4, tsv26, ← vc']
  simp only [uv4]
  by_cases cm : c.val.slice 0 4 ≠ POOL_V1_DELIVERY_CARRIER_MAGIC.val
  · cases w <;> simp only [cm, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
  have cm' : ¬ (c.val.slice 0 4 ≠ POOL_V1_DELIVERY_CARRIER_MAGIC.val) := cm
  rw [idx26 c 4#usize (by simp; omega), version26, kind_offset26, idx26 c 5#usize (by simp; omega),
    scheme_offset26, idx26 c 12#usize (by simp; omega)]
  simp only [bne_u8_26, uv4, uv5, uv12]
  cases w
  · simp only [cm', decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true, bind_ok]
    by_cases c4 : c.val[4]! = 2#u8
    swap
    · simp only [c4, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
    try simp only [c4, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
    by_cases c5 : c.val[5]! = 1#u8
    swap
    · simp only [c5, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
    try simp only [c5, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
    by_cases c12 : c.val[12]! = 0#u8
    · simp only [c12, eq_self_iff_true, ite_true, ite_false, not_true_eq_false, ite_self, rejectR26, outcomeR26, bind_ok]
    simp only [c12, ite_false]
    obtain ⟨t, ht, vt⟩ := range_from26 c POOL_V2_DELIVERY_RANGE_START (by rw [range_start26]; simp; omega)
    rw [range_start26] at ht vt
    have tl : (c.val.drop 208).length ≤ Usize.max := by have := t.property; rw [vt] at this; simpa using this
    have te : t = Slice.from (c.val.drop 208) tl := by apply Slice.ext; rw [vt]; simp [Slice.from_val]
    simp only [range_start26, ht, bind_ok, outcomeR26, ite_true, ite_false, Bool.false_eq_true, tl, _root_.dite_true, ← te, ne_eq,
      not_false_eq_true, not_true_eq_false, decide_false, decide_true]
    simp only [digestR26, lift, bind_ok, rejectR26]
  · simp only [cm', decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true, bind_ok]
    by_cases c4 : c.val[4]! = 2#u8
    swap
    · simp only [c4, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
    try simp only [c4, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
    by_cases c5 : c.val[5]! = 2#u8
    swap
    · simp only [c5, decide_true, ite_true, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, rejectR26, outcomeR26, bind_ok, Bool.false_eq_true, ite_false, ite_true, ite_self]
    try simp only [c5, decide_false, ite_false, ne_eq, not_false_eq_true, not_true_eq_false, eq_self_iff_true, if_false, Bool.false_eq_true]
    by_cases c12 : c.val[12]! = 0#u8
    · simp only [c12, eq_self_iff_true, ite_true, ite_false, not_true_eq_false, ite_self, rejectR26, outcomeR26, bind_ok]
    simp only [c12, ite_false]
    obtain ⟨t, ht, vt⟩ := range_from26 c POOL_V2_DELIVERY_RANGE_START (by rw [range_start26]; simp; omega)
    rw [range_start26] at ht vt
    have tl : (c.val.drop 208).length ≤ Usize.max := by have := t.property; rw [vt] at this; simpa using this
    have te : t = Slice.from (c.val.drop 208) tl := by apply Slice.ext; rw [vt]; simp [Slice.from_val]
    simp only [range_start26, ht, bind_ok, outcomeR26, ite_true, ite_false, Bool.false_eq_true, tl, _root_.dite_true, ← te, ne_eq,
      not_false_eq_true, not_true_eq_false, decide_false, decide_true]
    simp only [digestR26, lift, bind_ok, rejectR26]

/-! Explicit refusal and acceptance theorems for the v2-only carrier check. -/

/-- Any carrier whose version byte is 1 (a legacy v1 carrier, for either transfer or withdrawal,
at any length and for any expected digest) is refused with `InvalidDeliveryCarrier`. -/
theorem legacy_v1_carrier_refused26 (row : OptionTry26) (d : Slice U8) (prog : Array U8 32#usize)
    (w : Bool) (exp : Array U8 32#usize) (cur : Usize) (p pb pl q body len : Nat)
    (hd2 : 2 ≤ d.val.length)
    (hcur : u16At26 d.val (d.val.length - 2) = some cur)
    (hcur0 : cur.val ≠ 0)
    (hr1 : sysvarRanges26 d.val cur.val = some (p, pb, pl))
    (hprog : d.val.slice p (p + 32) = prog.val)
    (hr0 : sysvarRanges26 d.val (cur.val - 1) = some (q, body, len))
    (hnoop : d.val.slice q (q + 32) = POOL_V1_DELIVERY_CARRIER_PROGRAM.val)
    (hv1 : (d.val.slice body (body + len))[4]! = 1#u8) :
    pair_forest.check_delivery_carrier_bytes_v1 d prog w exp = rejectR26 .InvalidDeliveryCarrier := by
  rw [check_model26 row]
  unfold carrierModel26
  have hn2 : ¬ d.val.length < 2 := by omega
  simp only [hn2, ite_false, hcur, hcur0, hr1, hprog, hr0, hnoop, ne_eq, not_true_eq_false]
  by_cases hlt : len < 320
  · simp only [hlt, ite_true, outcomeR26]
  by_cases hgt : len > 2700
  · simp only [hlt, hgt, ite_true, ite_false, outcomeR26]
  by_cases hm : (d.val.slice body (body + len)).slice 0 4 = POOL_V1_DELIVERY_CARRIER_MAGIC.val
  swap
  · simp only [hlt, hgt, hm, not_false_eq_true, ite_true, ite_false, outcomeR26]
  have hne : ¬ (d.val.slice body (body + len))[4]! = 2#u8 := by rw [hv1]; decide
  simp only [hlt, hgt, hm, hne, not_true_eq_false, not_false_eq_true, ite_true, ite_false, outcomeR26]

/-- Any carrier shorter than 320 bytes (`POOL_V2_DELIVERY_CARRIER_MIN_BYTES`) is refused with
`InvalidDeliveryCarrier`. -/
theorem carrier_too_short_refused26 (row : OptionTry26) (d : Slice U8) (prog : Array U8 32#usize)
    (w : Bool) (exp : Array U8 32#usize) (cur : Usize) (p pb pl q body len : Nat)
    (hd2 : 2 ≤ d.val.length)
    (hcur : u16At26 d.val (d.val.length - 2) = some cur)
    (hcur0 : cur.val ≠ 0)
    (hr1 : sysvarRanges26 d.val cur.val = some (p, pb, pl))
    (hprog : d.val.slice p (p + 32) = prog.val)
    (hr0 : sysvarRanges26 d.val (cur.val - 1) = some (q, body, len))
    (hnoop : d.val.slice q (q + 32) = POOL_V1_DELIVERY_CARRIER_PROGRAM.val)
    (hshort : len < 320) :
    pair_forest.check_delivery_carrier_bytes_v1 d prog w exp = rejectR26 .InvalidDeliveryCarrier := by
  rw [check_model26 row]
  unfold carrierModel26
  have hn2 : ¬ d.val.length < 2 := by omega
  simp [hn2, hcur, hcur0, hr1, hprog, hr0, hnoop, hshort, outcomeR26]

/-- Any carrier longer than 2700 bytes (`POOL_V2_DELIVERY_CARRIER_MAX_BYTES`) is refused with
`InvalidDeliveryCarrier`. -/
theorem carrier_too_long_refused26 (row : OptionTry26) (d : Slice U8) (prog : Array U8 32#usize)
    (w : Bool) (exp : Array U8 32#usize) (cur : Usize) (p pb pl q body len : Nat)
    (hd2 : 2 ≤ d.val.length)
    (hcur : u16At26 d.val (d.val.length - 2) = some cur)
    (hcur0 : cur.val ≠ 0)
    (hr1 : sysvarRanges26 d.val cur.val = some (p, pb, pl))
    (hprog : d.val.slice p (p + 32) = prog.val)
    (hr0 : sysvarRanges26 d.val (cur.val - 1) = some (q, body, len))
    (hnoop : d.val.slice q (q + 32) = POOL_V1_DELIVERY_CARRIER_PROGRAM.val)
    (hlong : len > 2700) :
    pair_forest.check_delivery_carrier_bytes_v1 d prog w exp = rejectR26 .InvalidDeliveryCarrier := by
  rw [check_model26 row]
  unfold carrierModel26
  have hn2 : ¬ d.val.length < 2 := by omega
  have nlt : ¬ len < 320 := by omega
  simp [hn2, hcur, hcur0, hr1, hprog, hr0, hnoop, nlt, hlong, outcomeR26]

/-- Any carrier with scheme byte `0` at offset 12 (`POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET`) is
refused with `InvalidDeliveryCarrier`. -/
theorem carrier_zero_scheme_refused26 (row : OptionTry26) (d : Slice U8) (prog : Array U8 32#usize)
    (w : Bool) (exp : Array U8 32#usize) (cur : Usize) (p pb pl q body len : Nat)
    (hd2 : 2 ≤ d.val.length)
    (hcur : u16At26 d.val (d.val.length - 2) = some cur)
    (hcur0 : cur.val ≠ 0)
    (hr1 : sysvarRanges26 d.val cur.val = some (p, pb, pl))
    (hprog : d.val.slice p (p + 32) = prog.val)
    (hr0 : sysvarRanges26 d.val (cur.val - 1) = some (q, body, len))
    (hnoop : d.val.slice q (q + 32) = POOL_V1_DELIVERY_CARRIER_PROGRAM.val)
    (hsch : (d.val.slice body (body + len))[12]! = 0#u8) :
    pair_forest.check_delivery_carrier_bytes_v1 d prog w exp = rejectR26 .InvalidDeliveryCarrier := by
  rw [check_model26 row]
  unfold carrierModel26
  have hn2 : ¬ d.val.length < 2 := by omega
  simp only [hn2, ite_false, hcur, hcur0, hr1, hprog, hr0, hnoop, ne_eq, not_true_eq_false]
  by_cases hlt : len < 320
  · simp only [hlt, ite_true, outcomeR26]
  by_cases hgt : len > 2700
  · simp only [hlt, hgt, ite_true, ite_false, outcomeR26]
  by_cases hm : (d.val.slice body (body + len)).slice 0 4 = POOL_V1_DELIVERY_CARRIER_MAGIC.val
  swap
  · simp only [hlt, hgt, hm, not_false_eq_true, ite_true, ite_false, outcomeR26]
  by_cases hv : (d.val.slice body (body + len))[4]! = 2#u8
  swap
  · simp only [hlt, hgt, hm, hv, not_true_eq_false, not_false_eq_true, ite_true, ite_false, outcomeR26]
  by_cases hk : (d.val.slice body (body + len))[5]! = (if w then 2#u8 else 1#u8)
  swap
  · simp only [hlt, hgt, hm, hv, hk, not_true_eq_false, not_false_eq_true, ite_true, ite_false, outcomeR26]
  simp only [hlt, hgt, hm, hv, hk, hsch, not_true_eq_false, not_false_eq_true, ite_true, ite_false, outcomeR26]

/-- Exact characterization of the v2 acceptance condition: when framing, bounds `[320, 2700]`,
magic `ASC8`, version `2`, transition kind (`2` withdrawal / `1` transfer), and nonzero scheme
byte at offset 12 hold, `check_delivery_carrier_bytes_v1` reduces to the digest check over
`carrier[208..]`. -/
theorem carrier_v2_reduces_to_digest26 (row : OptionTry26) (d : Slice U8) (prog : Array U8 32#usize)
    (w : Bool) (exp : Array U8 32#usize) (cur : Usize) (p pb pl q body len : Nat)
    (hd2 : 2 ≤ d.val.length)
    (hcur : u16At26 d.val (d.val.length - 2) = some cur)
    (hcur0 : cur.val ≠ 0)
    (hr1 : sysvarRanges26 d.val cur.val = some (p, pb, pl))
    (hprog : d.val.slice p (p + 32) = prog.val)
    (hr0 : sysvarRanges26 d.val (cur.val - 1) = some (q, body, len))
    (hnoop : d.val.slice q (q + 32) = POOL_V1_DELIVERY_CARRIER_PROGRAM.val)
    (hmin : 320 ≤ len) (hmax : len ≤ 2700)
    (hmagic : (d.val.slice body (body + len)).slice 0 4 = POOL_V1_DELIVERY_CARRIER_MAGIC.val)
    (hver : (d.val.slice body (body + len))[4]! = 2#u8)
    (hkind : (d.val.slice body (body + len))[5]! = (if w then 2#u8 else 1#u8))
    (hsch : (d.val.slice body (body + len))[12]! ≠ 0#u8) :
    pair_forest.check_delivery_carrier_bytes_v1 d prog w exp =
      outcomeR26 (.digest ((d.val.slice body (body + len)).drop 208)) exp := by
  rw [check_model26 row]
  unfold carrierModel26
  have hn2 : ¬ d.val.length < 2 := by omega
  have nlt : ¬ len < 320 := by omega
  have ngt : ¬ len > 2700 := by omega
  simp only [hn2, hcur, hcur0, hr1, hprog, hr0, hnoop, nlt, ngt, hmagic, hver, hkind, hsch,
    ne_eq, not_true_eq_false, ite_false]

#print axioms check_model26
#print axioms legacy_v1_carrier_refused26
#print axioms carrier_too_short_refused26
#print axioms carrier_too_long_refused26
#print axioms carrier_zero_scheme_refused26
#print axioms carrier_v2_reduces_to_digest26
end AspisRefine.Carrier26
end
