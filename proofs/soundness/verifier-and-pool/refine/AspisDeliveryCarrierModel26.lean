import AspisX2.Funs
import AspisPoolHashField1
import contracts.CoreOptionResultCombinators_poolOptionTry26

/-! Byte model of the Pool's delivery-carrier check (round 5).

`carrierModel26` restates `aspis_pool::pair_forest::check_delivery_carrier_bytes_v1`
(programs/aspis-pool/src/pair_forest.rs 2437-2511, relayer pin) step by step over the
instructions-sysvar bytes, with every rejection path and the error it returns:
  * fewer than 2 bytes, or no trailing u16 current index: InvalidInstructionsSysvar;
  * current index 0 (no preceding instruction): InvalidDeliveryCarrier;
  * the current instruction's ranges do not parse: InvalidInstructionsSysvar;
  * its program id differs from the Pool's: InvalidDeliveryCarrier;
  * the preceding instruction's ranges do not parse: InvalidInstructionsSysvar;
  * its program id differs from the carrier (SPL Noop) program, its data length is not 496,
    the magic is not ASC8, the version byte is not 1, or the kind byte is not 2 (withdrawal)
    / 1 (private transfer): InvalidDeliveryCarrier;
  * for a withdrawal, a nonzero byte in carrier[208..352): InvalidDeliveryCarrier;
  * otherwise the outcome is the digest step over carrier[352..] (withdrawal) or
    carrier[208..] (transfer): HASH(domain, tail) compared with the statement digest,
    DeliveryDigestMismatch on difference.
`sysvarRanges26` restates `sysvar_instruction_ranges_v1` (count at 0, offset table at 2,
u16 account count, 33-byte metas, 32-byte program id, u16 data length, data).

`check_model26` proves that the emitted function equals this model on every input: a model
rejection is exactly the emitted error, and a model digest step is exactly the emitted hashv /
to_bytes / comparison tail. The hash function itself stays the emitted external. The only
trusted equation used is the candidate std row `poolOptionTry26` (Option `?`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace AspisRefine.Carrier26
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2 AspisRefine.PoolHash1
open aspis_statement.pool_v1.delivery_digest

abbrev OptionTry26 := AspisContracts.CoreOptionResultCombinators.poolOptionTry26

/-- `sysvar_u16_v1`: the little-endian u16 at offset `o`, if `o + 2` is within the data. -/
def u16At26 (d : List U8) (o : Nat) : Option Usize :=
  if o + 2 ≤ d.length then
    some (core.convert.num.FromUsizeU16.from (core.num.U16.from_le_bytes (Array.make 2#usize [d[o]!, d[o+1]!])))
  else none

/-- `sysvar_instruction_ranges_v1`: (program offset, data offset, data length) of instruction `i`. -/
def sysvarRanges26 (d : List U8) (i : Nat) : Option (Nat × Nat × Nat) :=
  match u16At26 d 0 with
  | none => none
  | some n =>
    if n.val ≤ i then none else
    match u16At26 d (2 + i * 2) with
    | none => none
    | some s =>
      match u16At26 d s.val with
      | none => none
      | some na =>
        match u16At26 d (s.val + 2 + na.val * 33 + 32) with
        | none => none
        | some len =>
          if d.length < s.val + 2 + na.val * 33 + 34 + len.val then none
          else if d.length < s.val + 2 + na.val * 33 + 32 then none
          else some (s.val + 2 + na.val * 33, s.val + 2 + na.val * 33 + 34, len.val)

/-- The withdrawal reserved-range loop: is any byte of `c[i..352)` nonzero (or `acc`). -/
def nonzeroFrom26 (c : List U8) (i : Nat) (acc : Bool) : Bool :=
  if i < 352 then nonzeroFrom26 c (i + 1) (if c[i]! != 0#u8 then true else acc) else acc
termination_by 352 - i

inductive Outcome26 where
  | reject (e : error.PoolV1ProgramError)
  | digest (tail : List U8)

def carrierModel26 (d prog : List U8) (withdrawal : Bool) : Outcome26 :=
  if d.length < 2 then .reject .InvalidInstructionsSysvar else
  match u16At26 d (d.length - 2) with
  | none => .reject .InvalidInstructionsSysvar
  | some cur =>
    if cur.val = 0 then .reject .InvalidDeliveryCarrier else
    match sysvarRanges26 d cur.val with
    | none => .reject .InvalidInstructionsSysvar
    | some (p, _, _) =>
      if d.slice p (p + 32) ≠ prog then .reject .InvalidDeliveryCarrier else
      match sysvarRanges26 d (cur.val - 1) with
      | none => .reject .InvalidInstructionsSysvar
      | some (q, body, len) =>
        if d.slice q (q + 32) ≠ POOL_V1_DELIVERY_CARRIER_PROGRAM.val then .reject .InvalidDeliveryCarrier
        else if len ≠ 496 then .reject .InvalidDeliveryCarrier
        else
          let c := d.slice body (body + len)
          if c.slice 0 4 ≠ POOL_V1_DELIVERY_CARRIER_MAGIC.val then .reject .InvalidDeliveryCarrier
          else if c[4]! ≠ 1#u8 then .reject .InvalidDeliveryCarrier
          else if c[5]! ≠ (if withdrawal then 2#u8 else 1#u8) then .reject .InvalidDeliveryCarrier
          else if withdrawal ∧ nonzeroFrom26 c 208 false = true then .reject .InvalidDeliveryCarrier
          else .digest (c.drop (if withdrawal then 352 else 208))

/-- The emitted error return of a rejection. -/
def rejectR26 (e : error.PoolV1ProgramError) :
    Result (core.result.Result Unit solana_program_error.ProgramError) := do
  let pe ← core.convert.IntoFrom.into
    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e
  Result.ok (core.result.Result.Err pe)

/-- The emitted digest tail: external hash, its bytes, comparison with the statement digest. -/
def digestR26 (tail : Slice U8) (expected : Array U8 32#usize) :
    Result (core.result.Result Unit solana_program_error.ProgramError) := do
  let s7 ← lift (Array.to_slice (Array.make 2#usize [POOL_V1_DELIVERY_DIGEST_DOMAIN, tail]))
  let h ← solana_sha256_hasher.hashv s7
  let digest ← solana_hash.Hash.to_bytes h
  let b3 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 digest expected
  if b3 then rejectR26 .DeliveryDigestMismatch else Result.ok (core.result.Result.Ok ())

/-! Constants. -/
theorem withdrawal_start26 : POOL_V1_DELIVERY_WITHDRAWAL_RANGE_START = 352#usize := by
  unfold POOL_V1_DELIVERY_WITHDRAWAL_RANGE_START; rfl
theorem transfer_start26 : POOL_V1_DELIVERY_TRANSFER_RANGE_START = 208#usize := by
  unfold POOL_V1_DELIVERY_TRANSFER_RANGE_START; rfl
theorem carrier_bytes26 : POOL_V1_DELIVERY_CARRIER_BYTES = 496#usize := by
  unfold POOL_V1_DELIVERY_CARRIER_BYTES; rfl
theorem version26 : POOL_V1_DELIVERY_CARRIER_VERSION = 1#u8 := by
  unfold POOL_V1_DELIVERY_CARRIER_VERSION; rfl
theorem kind_offset26 : POOL_V1_DELIVERY_CARRIER_KIND_OFFSET = 5#usize := by
  unfold POOL_V1_DELIVERY_CARRIER_KIND_OFFSET; rfl

/-! Generic equalities. -/
theorem slice_ne26 (s t : Slice U8) :
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t =
      .ok (decide (s.val ≠ t.val)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s t (by intro x y; simp)
  have hn := core.cmp.PartialEq.ne.trait_default.spec
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t hs
  obtain ⟨b,hb,hv⟩ := spec_result hn
  rw [hb]
  congr 1
  have : (s ≠ t) ↔ (s.val ≠ t.val) :=
    not_congr ⟨fun e => by rw [e], fun e => by apply Slice.ext; exact e⟩
  cases b <;> simp_all

theorem size_max26 : Usize.max + 1 = Usize.size := by
  rw [Usize.max_def, Usize.size_def]
  have : 0 < 2 ^ Usize.numBits := by positivity
  omega

theorem wrap_add26 (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize]
  exact Nat.mod_eq_of_lt (by have := size_max26; omega)

theorem wrap_sub26 (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val := by
  rw [Usize.wrapping_sub_val_eq, UScalar.size_UScalarTyUsize]
  have hx : x.val ≤ Usize.max := by scalar_tac
  have := size_max26
  rw [show x.val + (Usize.size - y.val) = (x.val - y.val) + Usize.size by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem u16_26 (row : OptionTry26) (d : Slice U8) (o : Usize) :
    pair_forest.sysvar_u16_v1 d o = .ok (u16At26 d.val o.val) := by
  have hc := Usize.checked_add_bv_spec o 2#usize
  have hd := d.property
  unfold pair_forest.sysvar_u16_v1 u16At26
  rcases h : Usize.checked_add o 2#usize with _ | v <;> simp only [h] at hc
  · have hn : ¬ (o.val + 2 ≤ d.val.length) := by scalar_tac
    simp [lift, row.1, row.2, hn]
  · have hv : v.val = o.val + 2 := by simpa using hc.2.1
    by_cases hin : o.val + 2 ≤ d.val.length
    · have g1 : ¬ (v > Slice.len d) := by simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
      have i0 : Slice.index_usize d o = .ok d.val[o.val]! := by
        simp only [Slice.index_usize]
        rw [Slice.getElem?_Usize_eq]
        simp [List.getElem?_eq_getElem (by omega : o.val < d.val.length), List.getElem!_eq_getElem?_getD]
      have w1 : (Usize.wrapping_add o 1#usize).val = o.val + 1 := by
        rw [wrap_add26 _ _ (by simp; omega)]; simp
      have i1 : Slice.index_usize d (Usize.wrapping_add o 1#usize) = .ok d.val[o.val+1]! := by
        simp only [Slice.index_usize]
        rw [Slice.getElem?_Usize_eq, w1]
        simp [List.getElem?_eq_getElem (by omega : o.val + 1 < d.val.length), List.getElem!_eq_getElem?_getD]
      have hle : v.val ≤ d.val.length := by omega
      simp [lift, row.1, hin, hle, i0, i1]
    · have g1 : v > Slice.len d := by simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
      have hle : ¬ v.val ≤ d.val.length := by omega
      simp [lift, row.1, hin, hle]

theorem u16_bound26 (d : List U8) (o : Nat) (v : Usize) (h : u16At26 d o = some v) : v.val < 65536 := by
  unfold u16At26 at h
  split at h
  · injection h with h; subst h
    rw [core.convert.num.FromUsizeU16.from_val_eq]
    scalar_tac
  · cases h

theorem cadd26 (x y : Usize) (h : x.val + y.val < 2 ^ 32) :
    ∃ z, Usize.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have hc := Usize.checked_add_bv_spec x y
  rcases e : Usize.checked_add x y with _ | z <;> simp only [e] at hc
  · exfalso; scalar_tac
  · exact ⟨z,rfl,hc.2.1⟩

theorem cmul26 (x y : Usize) (h : x.val * y.val < 2 ^ 32) :
    ∃ z, Usize.checked_mul x y = some z ∧ z.val = x.val * y.val := by
  have hc := Usize.checked_mul_bv_spec x y
  rcases e : Usize.checked_mul x y with _ | z <;> simp only [e] at hc
  · exfalso; scalar_tac
  · exact ⟨z,rfl,hc.2.1⟩

@[simp] theorem uv2 : (2#usize : Usize).val = 2 := rfl
@[simp] theorem uv32 : (32#usize : Usize).val = 32 := rfl
@[simp] theorem uv33 : (33#usize : Usize).val = 33 := rfl
@[simp] theorem uv34 : (34#usize : Usize).val = 34 := rfl
@[simp] theorem uv0 : (0#usize : Usize).val = 0 := rfl

theorem ranges26 (row : OptionTry26) (d : Slice U8) (i : Usize) :
    ∃ r, pair_forest.sysvar_instruction_ranges_v1 d i = .ok r ∧
      r.map (fun x => (x.1.val, x.2.1.val, x.2.2.val)) = sysvarRanges26 d.val i.val := by
  unfold pair_forest.sysvar_instruction_ranges_v1 sysvarRanges26
  simp only [u16_26 row, bind_ok, row.1, lift]
  have hd := d.property
  rcases hn : u16At26 d.val (0#usize).val with _ | n
  · simp only [show (0#usize).val = 0 from rfl] at hn
    simp [hn, row.2]
  have hn' : u16At26 d.val 0 = some n := hn
  have bn := u16_bound26 _ _ _ hn'
  simp only [hn']
  by_cases hge : n.val ≤ i.val
  · have : (i ≥ n) := by scalar_tac
    simp [this, hge]
  have nge : ¬ (i ≥ n) := by scalar_tac
  simp only [nge, hge, if_false]
  obtain ⟨m2,hm2,vm2⟩ := cmul26 i 2#usize (by simp; omega)
  obtain ⟨a2,ha2,va2⟩ := cadd26 2#usize m2 (by rw [vm2]; simp; omega)
  simp only [hm2, ha2, bind_ok, u16_26 row]
  have oa : a2.val = 2 + i.val * 2 := by rw [va2, vm2]; simp
  rcases hs : u16At26 d.val a2.val with _ | s
  · rw [oa] at hs; simp [hs, row.2]
  have bs := u16_bound26 _ _ _ hs
  rw [oa] at hs
  simp only [hs, bind_ok, u16_26 row]
  rcases hna : u16At26 d.val s.val with _ | na
  · simp [hna, row.2]
  have bna := u16_bound26 _ _ _ hna
  simp only [hna, bind_ok]
  obtain ⟨p5,hp5,vp5⟩ := cadd26 s 2#usize (by simp; omega)
  obtain ⟨p6,hp6,vp6⟩ := cmul26 na 33#usize (by simp; omega)
  obtain ⟨p7,hp7,vp7⟩ := cadd26 p5 p6 (by rw [vp5,vp6]; simp; omega)
  obtain ⟨p8,hp8,vp8⟩ := cadd26 p7 32#usize (by rw [vp7,vp5,vp6]; simp; omega)
  simp only [hp5, hp6, hp7, hp8, bind_ok, u16_26 row]
  have o8 : p8.val = s.val + 2 + na.val * 33 + 32 := by rw [vp8,vp7,vp5,vp6]; simp
  rcases hl : u16At26 d.val p8.val with _ | len
  · rw [o8] at hl; simp [hl, row.2]
  have bl := u16_bound26 _ _ _ hl
  rw [o8] at hl
  simp only [hl, bind_ok]
  obtain ⟨p10,hp10,vp10⟩ := cadd26 p7 34#usize (by rw [vp7,vp5,vp6]; simp; omega)
  obtain ⟨p11,hp11,vp11⟩ := cadd26 p10 len (by rw [vp10,vp7,vp5,vp6]; simp; omega)
  have o7 : p7.val = s.val + 2 + na.val * 33 := by rw [vp7,vp5,vp6]; simp
  have o11 : p11.val = s.val + 2 + na.val * 33 + 34 + len.val := by rw [vp11,vp10,o7]; simp
  have o12 : p8.val = s.val + 2 + na.val * 33 + 32 := o8
  simp only [hp10, hp11, hp8, bind_ok]
  by_cases c1 : d.val.length < s.val + 2 + na.val * 33 + 34 + len.val
  · have : p11 > Slice.len d := by simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp [this, c1]
  have n1 : ¬ p11 > Slice.len d := by simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
  by_cases c2 : d.val.length < s.val + 2 + na.val * 33 + 32
  · have : p8 > Slice.len d := by simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp [n1, this, c1, c2]
  have n2 : ¬ p8 > Slice.len d := by simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
  simp [n1, n2, c1, c2, o7, vp10]

#print axioms ranges26

theorem idx26 (s : Slice U8) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok s.val[i.val]! := by
  simp only [Slice.index_usize]
  rw [Slice.getElem?_Usize_eq]
  simp [List.getElem?_eq_getElem h, List.getElem!_eq_getElem?_getD]

theorem full26 {N : Usize} (a : Array U8 N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
      .ok a.to_slice := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]

theorem range26 (s : Slice U8) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.val.length) :
    ∃ t : Slice U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := a, «end» := b } = .ok t ∧ t.val = s.val.slice a.val b.val := by
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have : a ≤ b ∧ b ≤ s.length := ⟨by scalar_tac, by simp [Slice.length]; omega⟩
  simp only [this, and_self, if_true]
  exact ⟨_, rfl, by simp⟩

theorem loop26 (c : Slice U8) (hc : 352 ≤ c.val.length) :
    ∀ (n : Nat) (i : Usize) (acc : Bool), i.val + n = 352 →
      pair_forest.check_delivery_carrier_bytes_v1_loop c i acc = .ok (nonzeroFrom26 c.val i.val acc) := by
  intro n
  induction n with
  | zero =>
    intro i acc hi
    unfold pair_forest.check_delivery_carrier_bytes_v1_loop
    rw [loop]
    have : ¬ i < POOL_V1_DELIVERY_WITHDRAWAL_RANGE_START := by rw [withdrawal_start26]; scalar_tac
    simp only [pair_forest.check_delivery_carrier_bytes_v1_loop.body, this, if_false, bind_ok]
    rw [nonzeroFrom26]
    simp; omega
  | succ n ih =>
    intro i acc hi
    have lt : i < POOL_V1_DELIVERY_WITHDRAWAL_RANGE_START := by rw [withdrawal_start26]; scalar_tac
    have e2 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [wrap_add26 i 1#usize (by simp; scalar_tac)]; simp
    have next := ih (Usize.wrapping_add i 1#usize) (if c.val[i.val]! != 0#u8 then true else acc) (by rw [e2]; omega)
    have hb : pair_forest.check_delivery_carrier_bytes_v1_loop.body c i acc =
        .ok (ControlFlow.cont (Usize.wrapping_add i 1#usize, if c.val[i.val]! != 0#u8 then true else acc)) := by
      simp only [pair_forest.check_delivery_carrier_bytes_v1_loop.body, lt, ite_true, bind_ok,
        idx26 c i (by omega), lift]
      split <;> simp_all
    unfold pair_forest.check_delivery_carrier_bytes_v1_loop at next ⊢
    rw [loop]
    simp only [hb, bind_ok]
    have hlt : i.val < 352 := by omega
    rw [next, e2]
    conv_rhs => rw [nonzeroFrom26.eq_1]
    simp only [hlt, ite_true]

#print axioms loop26

theorem range_to26 (s : Slice U8) (e : Usize) (h : e.val ≤ s.val.length) :
    ∃ t : Slice U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := e } = .ok t ∧ t.val = s.val.slice 0 e.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  have : e ≤ s.length := by simp [Slice.length]; scalar_tac
  simp only [this, if_true]
  exact ⟨_, rfl, by simp⟩

theorem range_from26 (s : Slice U8) (a : Usize) (h : a.val ≤ s.val.length) :
    ∃ t : Slice U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := a } = .ok t ∧ t.val = s.val.drop a.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  have : a.val ≤ s.length := by simp [Slice.length]; omega
  simp only [this, if_true]
  exact ⟨_, rfl, by simp⟩

theorem ranges_bound26 (d : List U8) (i p b l : Nat) (h : sysvarRanges26 d i = some (p, b, l)) :
    p + 32 ≤ d.length ∧ b = p + 34 ∧ b + l ≤ d.length ∧ p < 2 ^ 22 ∧ l < 65536 := by
  unfold sysvarRanges26 at h
  split at h; · cases h
  rename_i n _
  split at h; · cases h
  split at h; · cases h
  rename_i s hs
  split at h; · cases h
  rename_i na hna
  split at h; · cases h
  rename_i len hl
  have bs := u16_bound26 _ _ _ hs
  have bna := u16_bound26 _ _ _ hna
  have bl := u16_bound26 _ _ _ hl
  split at h; · cases h
  split at h; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨by omega, rfl, by omega, by omega, bl⟩

#print axioms range_to26

#print axioms slice_ne26
#print axioms u16_26
end AspisRefine.Carrier26
end
