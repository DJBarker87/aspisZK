import funds11.ComposedSoundness

/-!
# Canonical Offer Extraction from Verifier CPI Semantics (`V2-PIN-5`)

Derives the canonical model payment, envelope, and `Offer` directly from any executed
`V2-PIN-5` verifier CPI call `c : Call` (`AspisV2/Funs.lean` `323ccaad` and
`AspisV2Pool/Funs.lean` `5b6689ea`), without assuming `replayOn`, `replayVisible`,
or any new runtime axiom (on unified `V2-PIN-5` externals):

1. **`payOfPub`, `envOfPub`, `offerOfCall`**: explicit constructive maps sending any
   `PairForestTerminalStatement24` and `Call` to `(Payment.Public, Envelope, Offer)`.
2. **`statementValid_of_recorded`** and **`call_recorded_of_sublist`**: extract
   `StatementValid c.pub` from `c.recorded z` on any consistent trace `z` (zero `SHA H`
   premise, zero `solana_hash` axioms), and transport `c.recorded z₁` along any sublist
   `z₁.Sublist z₂` of a consistent trace `z₂`.
3. **`canonical_offer_of_acceptedOn`**: proves directly from `AcceptedW24` (`AspisV2Pool`)
   + `VerifiedAt` (`AspisV2`) + `c.recorded z` (with `TraceConsistent z`) that `offerOfCall c`
   automatically satisfies ALL THREE conjuncts of `Experiment.matchesCall`:
   - `V2.Refine.Iff.CommonCaller c.pub (some c.slices) (payOfPub c.pub) (envOfPub c.pub)`,
   - `V2.Refine.bytes c.proof.val = (offerOfCall c).proof`,
   - `V2.Sound.IOP.Payment.validate (payOfPub c.pub) = some (payOfPub c.pub).toStatement`.
4. **`commonCaller_publicBytes_and_nullifier_eq`** and **`call_unique_of_matchesOffer`**:
   prove that any `(pay, env)` satisfying `CommonCaller c.pub (some c.slices) pay env` agrees
   with `(payOfPub c.pub, envOfPub c.pub)` on `publicBytes` and `nullifier`, and that any two
   accepted `VerifiedAt` calls matching the same `(a.pay, a.env, a.proof)` are literally equal
   (`c₁ = c₂`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace V2.Funds12

open Aeneas Aeneas.Std AspisV2
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds5P.Pin5VerifierCpi V2.Funds10
open V2.Compose V2.Funds11 V2.Campaign V2Model V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Iff

/-! ## 1. Low-level Result, Slice, Array, and Byte Encoding Helpers -/

private theorem bind_ok_inv' {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases hx : x with
  | ret a => exact ⟨a, rfl, by simpa [hx] using h⟩
  | vis e k => rw [hx] at h; simp [Bind.bind, bind_vis] at h
  | div => rw [hx] at h; simp [Bind.bind, bind_div] at h

private theorem array_index_usize_eq_ok {α : Type} {n : Usize} {a : Array α n} {i : Usize} {v : α}
    (h : Array.index_usize a i = .ok v) : a.val[i.val]? = some v := by
  unfold Array.index_usize at h
  change (match a.val[i.val]? with
    | none => Result.fail Error.arrayOutOfBounds
    | some x => Result.ok x) = Result.ok v at h
  cases hg : a.val[i.val]? with
  | none => rw [hg] at h; exact False.elim (by simp at h)
  | some x =>
    rw [hg] at h
    have := Result.ok_injective h
    subst this; rfl

private theorem array_update_eq_ok {α : Type} {n : Usize} {a a' : Array α n} {i : Usize} {v : α}
    (h : Array.update a i v = .ok a') : a'.val = a.val.set i.val v := by
  unfold Array.update at h
  split at h
  · exact False.elim (by simp at h)
  · have heq := Result.ok_injective h
    rw [← heq]
    simp

private theorem array_index_usize_of_getElem? {α : Type} {n : Usize} {a : Array α n} {i : Usize}
    {v : α} (h : a.val[i.val]? = some v) : Array.index_usize a i = .ok v := by
  unfold Array.index_usize
  change (match a.val[i.val]? with
    | none => Result.fail Error.arrayOutOfBounds
    | some x => Result.ok x) = Result.ok v
  rw [h]

private theorem ok_err_ne_ok' {α ε : Type} {e : ε} {a : α}
    (h : (Result.ok (core.result.Result.Err e) : Result (core.result.Result α ε)) =
      Result.ok (core.result.Result.Ok a)) : False :=
  nomatch (Result.ok_injective h)

private theorem from_residual_ne_ok' {α ε₁ ε₂ : Type} {inst : core.convert.From ε₂ ε₁}
    {r : core.result.Result Never ε₁} {a : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst r =
      Result.ok (core.result.Result.Ok a)) : False := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  cases r with
  | Ok x => cases x
  | Err e =>
    obtain ⟨e', _, h⟩ := bind_ok_inv' h
    exact ok_err_ne_ok' h

private theorem try_branch_ok_inv {α β ε₁ ε₂ : Type}
    {inst : core.convert.From ε₂ ε₁}
    {r : core.result.Result α ε₁}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε₁) α →
      Result (core.result.Result β ε₂)}
    {b : β}
    (h : (core.result.Result.Insts.CoreOpsTry.branch r >>= k) =
      Result.ok (core.result.Result.Ok b))
    (herr : ∀ e, k (.Break (.Err e)) =
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β inst (.Err e)) :
    ∃ a, r = core.result.Result.Ok a ∧ k (.Continue a) = Result.ok (core.result.Result.Ok b) := by
  cases r with
  | Ok a =>
    exact ⟨a, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using h⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    rw [herr e] at h
    exact False.elim (from_residual_ne_ok' h)

private theorem map_err_ok_inv' {α ε₁ ε₂ F : Type} {inst : core.ops.function.FnOnce F ε₁ ε₂}
    {r : core.result.Result α ε₁} {f : F} {a : α}
    (h : core.result.Result.map_err inst r f = Result.ok (core.result.Result.Ok a)) :
    r = core.result.Result.Ok a := by
  unfold core.result.Result.map_err at h
  cases r with
  | Ok a' => exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj (Result.ok_injective h))
  | Err e =>
    obtain ⟨e', _, h⟩ := bind_ok_inv' h
    exact False.elim (ok_err_ne_ok' h)

private theorem allM_eq_decide {α : Type} [DecidableEq α]
    (f : α × α → Result Bool) (hf : ∀ a b, f (a, b) = Result.ok (decide (a = b))) :
    ∀ (xs ys : List α), xs.length = ys.length →
      List.allM f (xs.zip ys) = Result.ok (decide (xs = ys)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => simp [Pure.pure]
    | cons _ _ => simp at h
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM_cons, hf a b]
      by_cases hab : a = b
      · subst hab; simp [ih ys h]
      · simp [hab, Pure.pure]

private theorem partialEqArray_u8_eq_bool {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      Result.ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.length = b.length := by
    change a.val.length = b.val.length
    rw [a.property, b.property]
  rw [ite_eq_left hlen]
  have h1 := allM_eq_decide (fun x : U8 × U8 => match x with
    | (x, y) => do
      let b1 ← core.cmp.PartialEqU8.ne x y
      Result.ok (decide (¬ b1 = true))) (fun x y => by
        simp only [core.cmp.impls.PartialEqU8.ne, liftFun2]
        by_cases h : x = y <;> simp [h]) a.val b.val (by rw [a.property, b.property])
  have h2 : List.allM (fun x : U8 × U8 => match x with
      | (x, y) => do
        let b1 ← core.cmp.PartialEqU8.ne x y
        Result.ok (decide (¬ b1 = true))) (a.val.zip b.val) = Result.ok (decide (a = b)) := by
    rw [h1]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.val ≠ b.val := fun hv => hab ((Array.eq_iff a b).mpr hv)
      simp [hab, hne]
  exact h2

private theorem partialEqArray_u8_ne_false_iff {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false ↔ a = b := by
  unfold core.array.equality.PartialEqArray.ne
  rw [partialEqArray_u8_eq_bool, bind_tc_ok]
  by_cases hab : a = b <;> simp [hab]

private theorem partialEqArray_m31_ne_false_iff {n : Usize}
    (a b : Array AspisV2.aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.ne
      AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = .ok false ↔ a = b := by
  unfold core.array.equality.PartialEqArray.ne
  have heq : core.array.equality.PartialEqArray.eq
      AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = Result.ok (decide (a = b)) := by
    unfold core.array.equality.PartialEqArray.eq
    have hlen : a.length = b.length := by
      change a.val.length = b.val.length
      rw [a.property, b.property]
    rw [ite_eq_left hlen]
    have h1 := allM_eq_decide (fun x : AspisV2.aspis_core.field.M31 × AspisV2.aspis_core.field.M31 =>
      match x with
      | (x, y) => do
        let b1 ← AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x y
        Result.ok (decide (¬ b1 = true))) (fun x y => by
          change (do
            let b1 ← core.cmp.PartialEq.ne.default
              AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq x y
            Result.ok (decide (¬ b1 = true))) = Result.ok (decide (x = y))
          unfold core.cmp.PartialEq.ne.default
            AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
          by_cases h : x = y <;> simp [h]) a.val b.val (by rw [a.property, b.property])
    convert h1 using 2
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.val ≠ b.val := fun hv => hab ((Array.eq_iff a b).mpr hv)
      simp [hab, hne]
  rw [heq, bind_tc_ok]
  by_cases hab : a = b <;> simp [hab]

private theorem slice_eq_array_u8_val {n : Usize} (s : Slice U8) (a : Array U8 n)
    (h : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a = .ok true) :
    s.val = a.val := by
  rw [V2.Refine.slice_eq] at h
  exact (V2.Refine.equal_bytes s.val a.val).mp (of_decide_eq_true (Result.ok_injective h))

private theorem slice_ne_array_u8_false_val {n : Usize} (s : Slice U8) (a : Array U8 n)
    (h : Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a = .ok false) :
    s.val = a.val := by
  rw [V2.Refine.slice_ne] at h
  have hnot := of_decide_eq_false (Result.ok_injective h)
  push Not at hnot
  exact (V2.Refine.equal_bytes s.val a.val).mp hnot

private theorem slice_index_range_val {s out : Slice U8} {a b : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := a, «end» := b } = .ok out) :
    a.val ≤ b.val ∧ b.val ≤ s.val.length ∧ out.val = (s.val.drop a.val).take (b.val - a.val) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hcond
    have hval := Result.ok_injective h
    subst hval
    refine ⟨hcond.1, hcond.2, ?_⟩
    simp [Slice.from_val, List.slice]
  · simp at h

private theorem try_from_copy_slice_val {n : Usize} {s : Slice U8} {arr : Array U8 n}
    (h : core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 s = .ok (.Ok arr)) :
    arr.val = s.val := by
  unfold core.array.TryFromArrayCopySlice.try_from at h
  split at h
  · have harr := core.result.Result.Ok.inj (Result.ok_injective h)
    subst harr
    simp [Array.from_val]
  · exact False.elim (ok_err_ne_ok' h)

private theorem try_from_shared_slice_val {n : Usize} {s : Slice U8} {arr : Array U8 n}
    (h : core.array.TryFromSharedArraySlice.try_from n s = .ok (.Ok arr)) :
    arr.val = s.val := by
  unfold core.array.TryFromSharedArraySlice.try_from at h
  split at h
  · have harr := core.result.Result.Ok.inj (Result.ok_injective h)
    subst harr
    simp [Array.from_val]
  · exact False.elim (ok_err_ne_ok' h)

private theorem slice_copy_from_slice_val {dst src out : Slice U8}
    (h : core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = .ok out) :
    out.val = src.val := by
  unfold core.slice.Slice.copy_from_slice at h
  split at h
  · have := Result.ok_injective h; subst this; rfl
  · simp at h

private theorem le32_eq_u32_from_le_bytes_arr (arr : Array U8 4#usize) :
    V2.Sound.RO.Exchange.le32 (core.num.U32.from_le_bytes arr).val =
      V2.Refine.bytes arr.val := by
  rw [V2.Refine.codec_u32_from_le_bytes arr]
  exact V2.Refine.le_bytes_word (V2.Refine.bytes arr.val) (by
    rw [V2.Refine.bytes_length, arr.property]; rfl)

private theorem fromLEBytes_cons_nat' (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat =
      b.toNat + 256 * (BitVec.fromLEBytes bs).toNat := by
  rw [BitVec.fromLEBytes, BitVec.or_comm,
    ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  have hw : 8 * (b :: bs).length = 8 * bs.length + 8 := by simp [Nat.mul_add]
  have hb := (BitVec.fromLEBytes bs ++ b).isLt
  rw [BitVec.toNat_setWidth, hw, Nat.mod_eq_of_lt hb,
    BitVec.toNat_append_eq_mul_add]
  simp only [Nat.reducePow]; omega

private theorem u64_eq_u64_from_le_bytes (arr : Array U8 8#usize) :
    V2.Sound.RO.Exchange.Strict.Run.u64 (core.num.U64.from_le_bytes arr).val =
      V2.Refine.bytes arr.val := by
  have hl : arr.val.length = 8 := by have := arr.property; exact this
  rcases hsplit : arr.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · have hval : (core.num.U64.from_le_bytes arr).val =
        b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val +
          256 * (b4.val + 256 * (b5.val + 256 * (b6.val + 256 * b7.val)))))) := by
      change ((BitVec.fromLEBytes (arr.val.map U8.bv)).cast (by simp)).toNat = _
      rw [BitVec.toNat_cast, hsplit]
      dsimp only [List.map]
      simp only [fromLEBytes_cons_nat']
      have hnil : (BitVec.fromLEBytes []).toNat = 0 := rfl
      rw [hnil]; rfl
    have hb0 : b0.val < 256 := b0.hBounds
    have hb1 : b1.val < 256 := b1.hBounds
    have hb2 : b2.val < 256 := b2.hBounds
    have hb3 : b3.val < 256 := b3.hBounds
    have hb4 : b4.val < 256 := b4.hBounds
    have hb5 : b5.val < 256 := b5.hBounds
    have hb6 : b6.val < 256 := b6.hBounds
    have hb7 : b7.val < 256 := b7.hBounds
    rw [hval]
    unfold V2.Sound.RO.Exchange.Strict.Run.u64 V2.Sound.RO.Exchange.le32 V2.Refine.bytes V2.Refine.byte
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply UInt8.toNat_inj.mp; simp; try omega)
  · simp [hsplit] at hl

private theorem u64_eq_to_le_bytes (x : U64) :
    V2.Sound.RO.Exchange.Strict.Run.u64 x.val =
      V2.Refine.bytes (core.num.U64.to_le_bytes x).val := by
  have hrt : core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
    apply UScalar.val_eq_imp
    change ((BitVec.fromLEBytes ((core.num.U64.to_le_bytes x).val.map U8.bv)).cast (by simp)).toNat = x.val
    rw [BitVec.toNat_cast]
    unfold core.num.U64.to_le_bytes
    rw [Aeneas.Std.Array.from_val]
    have hm : ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv) = x.bv.toLEBytes := by
      simp only [List.map_map]; exact List.map_id _
    change (BitVec.fromLEBytes ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv)).toNat = x.val
    rw [hm, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]
    exact U64.bv_toNat x
  have h := u64_eq_u64_from_le_bytes (core.num.U64.to_le_bytes x)
  rwa [hrt] at h

private theorem list_take_drop_split {α : Type} (xs : List α) (a b : ℕ)
    (hab : a ≤ b) :
    xs.take b = xs.take a ++ (xs.drop a).take (b - a) := by
  have h1 : xs.take b = (xs.take a ++ xs.drop a).take b := by rw [List.take_append_drop]
  rw [h1, List.take_append, List.take_take, Nat.min_eq_right hab]
  by_cases ha : a ≤ xs.length
  · rw [List.length_take_of_le ha]
  · have hlt : xs.length < a := Nat.lt_of_not_ge ha
    rw [List.drop_of_length_le (le_of_lt hlt), List.take_nil, List.take_nil, List.append_nil]

private theorem usize_size_ge_65536 : 65536 ≤ UScalar.size .Usize := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [UScalar.size_def, UScalarTy.numBits, h]

private theorem usize_max_ge_65535 : 65535 ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Usize.max, UScalarTy.numBits, Usize.numBits, h]

private theorem usize_add_val_of_lt (a b : Usize) (h : a.val + b.val < 65536) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  have hsz := usize_size_ge_65536
  rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by omega)]

private theorem usize_mul_val_of_lt (a b : Usize) (h : a.val * b.val < 65536) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  have hsz := usize_size_ge_65536
  rw [Usize.wrapping_mul_val_eq, Nat.mod_eq_of_lt (by omega)]

private theorem value_limit_eq :
    AspisV2.aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
  unfold AspisV2.aspis_statement.spend.VALUE_LIMIT; rfl

private theorem pair_capacity_24_eq :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = .ok 1048576#u64 := by
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24
    AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
  rfl

private theorem tree_state_24_bytes_eq :
    AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES = .ok 848#usize := by
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
    AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  have hsz : 65536 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have htry : ∀ (n : ℕ) (hn : n < 65536) (hc : n ≤ UScalar.cMax .Usize),
      UScalar.tryMk .Usize n = Result.ok (Usize.ofNat n hc) := fun n hn hc => by
    unfold UScalar.tryMk UScalar.tryMkOpt Result.ofOption
    have hcb : UScalar.check_bounds .Usize n = true := by
      unfold UScalar.check_bounds
      simp only [decide_eq_true_eq]
      exact lt_of_lt_of_le hn hsz
    rw [dite_eq_left hcb]
  have h1 : (1#usize + 20#usize : Result Usize) = Result.ok 21#usize := by
    change UScalar.tryMk .Usize ((1#usize).val + (20#usize).val) = Result.ok 21#usize
    have h := htry 21 (by omega) (by decide)
    simpa [UScalar.ofNatCore_val_eq] using h
  have h2 : (40#usize * 21#usize : Result Usize) = Result.ok 840#usize := by
    change UScalar.tryMk .Usize ((40#usize).val * (21#usize).val) = Result.ok 840#usize
    have h := htry 840 (by omega) (by decide)
    simpa [UScalar.ofNatCore_val_eq] using h
  have h3 : (8#usize + 840#usize : Result Usize) = Result.ok 848#usize := by
    change UScalar.tryMk .Usize ((8#usize).val + (840#usize).val) = Result.ok 848#usize
    have h := htry 848 (by omega) (by decide)
    simpa [UScalar.ofNatCore_val_eq] using h
  rw [h1, bind_ok, h2, bind_ok, h3]

/-! ## 2. Canonical Model Projections (`payOfPub`, `envOfPub`, `offerOfCall`) -/

/-- Convert a 32-byte Rust array to a model `V2.Sound.IOP.Payment.Address`. -/
def addrOfArray (a : Array U8 32#usize) : V2.Sound.IOP.Payment.Address :=
  fun i => ⟨(a.val.getD i.val 0#u8).val, (a.val.getD i.val 0#u8).hBounds⟩

/-- Convert a 10-element Rust `M31` array to a model `V2.Sound.IOP.Payment.Digest`. -/
def digestOfArray (a : Array AspisV2.aspis_core.field.M31 10#usize) : V2.Sound.IOP.Payment.Digest :=
  fun k => absM31 (a.val.getD k.val 0#u32)

/-- Convert a 20-level Rust frontier array to a model frontier `ℕ → V2.Sound.IOP.Payment.Digest`. -/
def frontierOfArray (a : Array (Array AspisV2.aspis_core.field.M31 10#usize) 20#usize) :
    ℕ → V2.Sound.IOP.Payment.Digest :=
  fun j => if j < 20 then digestOfArray (a.val.getD j (Array.repeat 10#usize 0#u32)) else 0

/-- Canonical `V2.Sound.IOP.Payment.Public` extracted directly from `PairForestTerminalStatement24`. -/
def payOfPub (pub : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24) :
    V2.Sound.IOP.Payment.Public :=
  match pub.payment with
  | .PrivateTransfer p =>
    { transfer := true
      asset := absM31 p.asset_id
      amount := 0
      fee := absM31 p.fee_amount
      anchor := digestOfArray p.anchor_root
      nullifier := digestOfArray p.nullifier
      recipient := digestOfArray p.recipient_commitment
      change := digestOfArray p.change_commitment
      appendIndex := pub.transition.live_snapshot.next_pair_index.val
      nextRoot := digestOfArray pub.transition.candidate_afterstate.next_root
      frontier := frontierOfArray pub.transition.live_snapshot.frontier
      after := frontierOfArray pub.transition.candidate_afterstate.next_frontier
      pool := addrOfArray p.pool
      domain := addrOfArray p.deployment_domain
      payout := addrOfArray p.fee_payout_token_account
      destination := 0
      livePool := addrOfArray pub.transition.live_snapshot.pool
      liveDomain := addrOfArray pub.transition.live_snapshot.deployment_domain
      sequenceNumber := pub.transition.live_snapshot.sequence.val
      next := pub.transition.candidate_afterstate.next_pair_index.val
      current := digestOfArray pub.transition.live_snapshot.current_root }
  | .Withdrawal w =>
    { transfer := false
      asset := absM31 w.asset_id
      amount := absM31 w.amount
      fee := absM31 w.fee_amount
      anchor := digestOfArray w.anchor_root
      nullifier := digestOfArray w.nullifier
      recipient := 0
      change := digestOfArray w.change_commitment
      appendIndex := pub.transition.live_snapshot.next_pair_index.val
      nextRoot := digestOfArray pub.transition.candidate_afterstate.next_root
      frontier := frontierOfArray pub.transition.live_snapshot.frontier
      after := frontierOfArray pub.transition.candidate_afterstate.next_frontier
      pool := addrOfArray w.pool
      domain := addrOfArray w.deployment_domain
      payout := addrOfArray w.fee_payout_token_account
      destination := addrOfArray w.destination_token_account
      livePool := addrOfArray pub.transition.live_snapshot.pool
      liveDomain := addrOfArray pub.transition.live_snapshot.deployment_domain
      sequenceNumber := pub.transition.live_snapshot.sequence.val
      next := pub.transition.candidate_afterstate.next_pair_index.val
      current := digestOfArray pub.transition.live_snapshot.current_root }

/-- Canonical `Envelope` extracted directly from `PairForestTerminalStatement24`. -/
def envOfPub (pub : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24) :
    Envelope :=
  match pub.payment with
  | .PrivateTransfer p =>
    { anchorSequence := ⟨p.anchor_sequence.val, p.anchor_sequence.hBounds⟩
      delivery := addrOfArray p.delivery_digest }
  | .Withdrawal w =>
    { anchorSequence := ⟨w.anchor_sequence.val, w.anchor_sequence.hBounds⟩
      delivery := addrOfArray w.delivery_digest }

/-- Canonical `Offer` extracted constructively from an executed verifier `Call`
(the auxiliary `claims`/`order`/`counters` slots are unused by `wireRunBatch` and
`Experiment.matchesCall`). -/
def offerOfCall (c : Call) : Offer :=
  { pay := payOfPub c.pub
    env := envOfPub c.pub
    proof := V2.Refine.bytes c.proof.val
    claims := []
    order := fun _ => default
    counters := ⟨fun _ => 0, 0⟩ }

private theorem addr_eq_bytes (a : Array U8 32#usize) :
    V2.Sound.RO.Exchange.Strict.Run.addr (addrOfArray a) = V2.Refine.bytes a.val := by
  apply List.ext_getElem
  · rw [V2.Sound.RO.Exchange.Strict.Run.addr, List.length_ofFn, V2.Refine.bytes_length, a.property]
    rfl
  · intro i h1 h2
    simp only [V2.Sound.RO.Exchange.Strict.Run.addr, List.getElem_ofFn, addrOfArray,
      V2.Refine.bytes, V2.Refine.byte, List.getElem_map]
    have hi : i < a.val.length := by simpa [V2.Refine.bytes] using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem addrOfArray_eq_zero_iff (a : Array U8 32#usize) :
    addrOfArray a = 0 ↔ a = Array.repeat 32#usize 0#u8 := by
  constructor
  · intro hz
    apply (Array.eq_iff a (Array.repeat 32#usize 0#u8)).mpr
    apply List.ext_getElem
    · rw [a.property, (Array.repeat 32#usize 0#u8).property]
    · intro i h1 h2
      have hi : i < 32 := by rw [a.property] at h1; exact h1
      have h0 : addrOfArray a ⟨i, hi⟩ = (0 : V2.Sound.IOP.Payment.Address) ⟨i, hi⟩ :=
        congrFun hz ⟨i, hi⟩
      have hval : (a.val[i]).val = 0 := by
        simpa [addrOfArray, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using
          congrArg Fin.val h0
      have hr : (Array.repeat 32#usize 0#u8).val[i] = 0#u8 := by
        have hrep : (Array.repeat 32#usize 0#u8).val = List.replicate 32 0#u8 := rfl
        simp only [hrep, List.getElem_replicate]
      exact (UScalar.val_eq_imp (a.val[i]) 0#u8 hval).trans hr.symm
  · rintro rfl
    funext i
    apply Fin.ext
    have hi : i.val < (Array.repeat 32#usize 0#u8).val.length := by
      rw [(Array.repeat 32#usize 0#u8).property]; exact i.isLt
    change (List.getD (Array.repeat 32#usize 0#u8).val i.val 0#u8).val = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hrep : (Array.repeat 32#usize 0#u8).val = List.replicate 32 0#u8 := rfl
    have hgi : (Array.repeat 32#usize 0#u8).val[i.val] = 0#u8 := by
      simp only [hrep, List.getElem_replicate]
    rw [hgi]; rfl

/-! ## 3. `StatementValid` from `c.recorded z` and Sublist Transport for `Call.recorded` -/

/-- Any accepted `Call.recorded z` on a consistent trace `z` implies `StatementValid c.pub`
(zero `SHA H` premise, zero `solana_hash` axioms). -/
theorem statementValid_of_recorded {c : Call} {z : Trace}
    (hCons : V2.Refine.Fwd8.TraceConsistent z) (hRec : c.recorded z) :
    StatementValid c.pub := by
  let H := V2.Refine.completion z
  have ht : TraceSound H z := V2.Refine.Iff.traceSound_completion hCons
  have hbr := IffParam.V2.Refine.Iff.recordedHandler_iff_sha_contains H (param_sha_iff H)
    hCons ht (pub := c.pub) (o := some c.slices) (b := c.proof) (s := ())
  obtain ⟨okH, _, ps, ev, _, _⟩ := hbr.mp hRec
  have hfmt := IffParam.V2.Refine.verifier_format H c.pub (some c.slices) c.proof () okH
  have hlen : c.proof.val.length = 65372 := by
    have h1 := hfmt.1.1
    rwa [V2.Refine.bytes_length] at h1
  obtain ⟨p, g, _, _, _, _, _, _, _, _, pre, _, _, prep, _, _, _, _, _⟩ :=
    IffParam.V2.Refine.accepted_log H H (param_sha_iff H) c.pub (some c.slices) c.proof () ps ev
  obtain ⟨_, _, _, _, _, _, _, ⟨hst⟩⟩ :=
    IffParam.V2.Refine.OnlineProof.prep_has_state_terminal H (param_sha_iff H) c.pub (some c.slices)
      c.proof () _ g p pre hlen prep
  rcases hst with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hterm_st, _, _, _, _, _⟩
  exact V2.Refine.Iff.statementValid_of_terminal hterm_st

/-- Sublist transport for `Call.recorded`: if `z₁.Sublist z₂`, `z₂` is consistent, and
`c.recorded z₁`, then `c.recorded z₂` (zero `SHA H` premise, zero `solana_hash` axioms). -/
theorem call_recorded_of_sublist {c : Call} {z₁ z₂ : Trace}
    (hsub : z₁.Sublist z₂)
    (hcons₂ : V2.Refine.Fwd8.TraceConsistent z₂)
    (hrec₁ : c.recorded z₁) : c.recorded z₂ := by
  have hcons₁ : V2.Refine.Fwd8.TraceConsistent z₁ :=
    fun h1 h2 => hcons₂ (hsub.subset h1) (hsub.subset h2)
  let H := V2.Refine.completion z₂
  have ht₂ : TraceSound H z₂ := V2.Refine.Iff.traceSound_completion hcons₂
  have ht₁ : TraceSound H z₁ := fun k d hm => ht₂ k d (hsub.subset hm)
  have hbr₁ := IffParam.V2.Refine.Iff.recordedHandler_iff_sha_contains H (param_sha_iff H)
    hcons₁ ht₁ (pub := c.pub) (o := some c.slices) (b := c.proof) (s := ())
  have hbr₂ := IffParam.V2.Refine.Iff.recordedHandler_iff_sha_contains H (param_sha_iff H)
    hcons₂ ht₂ (pub := c.pub) (o := some c.slices) (b := c.proof) (s := ())
  obtain ⟨okH, hcontain₁, ps, ev, hlg, eq⟩ := hbr₁.mp hrec₁
  exact hbr₂.mpr ⟨okH, fun k hk => hsub.subset (hcontain₁ k hk), ps, ev, hlg, eq⟩

/-! ## 4. `digest24_canonical`, `PaymentPublic24.validate`, `validate_transition_24`, and `IncrementalMerkleTree24.validate` -/

private theorem digest24_canonical_loop_spec
    (d : Array AspisV2.aspis_core.field.M31 10#usize) :
    ∀ (rem : ℕ) (i : Usize), i.val + rem = 10 →
      AspisV2.aspis_statement.poseidon24.digest24_canonical_loop d i = .ok true →
      ∀ k : Fin 10, i.val ≤ k.val →
        ∃ m, d.val[k.val]? = some m ∧ CanonM31 m := by
  intro rem
  induction rem with
  | zero =>
    intro i hi _ k hk
    omega
  | succ rem ih =>
    intro i hi hloop k hk
    unfold AspisV2.aspis_statement.poseidon24.digest24_canonical_loop at hloop
    rw [loop] at hloop
    unfold AspisV2.aspis_statement.poseidon24.digest24_canonical_loop.body at hloop
    have hlt : i < AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
      unfold AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      change i.val < 10; omega
    obtain ⟨cf, hcf, hloop⟩ := bind_ok_inv' hloop
    rw [ite_eq_left hlt] at hcf
    obtain ⟨m, hm, hcf⟩ := bind_ok_inv' hcf
    have hm_get : d.val[i.val]? = some m := array_index_usize_eq_ok hm
    by_cases hge : m ≥ AspisV2.aspis_core.field.P
    · rw [ite_eq_left hge] at hcf
      have hcfEq := Result.ok_injective hcf
      subst hcfEq
      dsimp only at hloop
      exact False.elim (Bool.false_ne_true (Result.ok_injective hloop))
    · rw [ite_eq_right hge] at hcf
      have hcanon : CanonM31 m := by
        change m.val < V2.Sound.p
        have hnot : ¬ m.val ≥ AspisV2.aspis_core.field.P.val := hge
        have hp : AspisV2.aspis_core.field.P.val = 2147483647 := by
          unfold AspisV2.aspis_core.field.P; rfl
        unfold V2.Sound.p; omega
      obtain ⟨i1, hi1, hcf⟩ := bind_ok_inv' hcf
      have hi1_eq : i1 = Usize.wrapping_add i 1#usize := (Result.ok_injective hi1).symm
      subst hi1_eq
      have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_val_of_lt i 1#usize (by change i.val + 1 < 65536; omega)
      have hcfEq := Result.ok_injective hcf
      subst hcfEq
      dsimp only at hloop
      by_cases heq : k.val = i.val
      · rw [heq]; exact ⟨m, hm_get, hcanon⟩
      · exact ih (Usize.wrapping_add i 1#usize) (by omega) hloop k (by omega)

private theorem digest24_canonical_spec
    {d : Array AspisV2.aspis_core.field.M31 10#usize}
    (h : AspisV2.aspis_statement.poseidon24.digest24_canonical d = .ok true) :
    DigestM31Match d (digestOfArray d) := by
  unfold AspisV2.aspis_statement.poseidon24.digest24_canonical at h
  intro k
  obtain ⟨m, hm, hcan⟩ := digest24_canonical_loop_spec d 10 0#usize rfl h k (Nat.zero_le _)
  refine ⟨m, hm, hcan, ?_⟩
  unfold digestOfArray
  rw [List.getD_eq_getElem?_getD, hm]
  rfl

private theorem paymentValid_of_validate
    {pub : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24}
    (hv : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate pub.payment =
      .ok (.Ok ())) :
    V2.Sound.IOP.Payment.paymentValid (payOfPub pub) ∧
    (match pub.payment with
     | .PrivateTransfer p =>
       CanonM31 p.asset_id ∧ CanonM31 p.fee_amount ∧
       DigestM31Match p.anchor_root (digestOfArray p.anchor_root) ∧
       DigestM31Match p.nullifier (digestOfArray p.nullifier) ∧
       DigestM31Match p.recipient_commitment (digestOfArray p.recipient_commitment) ∧
       DigestM31Match p.change_commitment (digestOfArray p.change_commitment)
     | .Withdrawal w =>
       CanonM31 w.asset_id ∧ CanonM31 w.fee_amount ∧ CanonM31 w.amount ∧
       DigestM31Match w.anchor_root (digestOfArray w.anchor_root) ∧
       DigestM31Match w.nullifier (digestOfArray w.nullifier) ∧
       DigestM31Match w.change_commitment (digestOfArray w.change_commitment)) := by
  have hpVal : AspisV2.aspis_core.field.P.val = 2147483647 := by
    unfold AspisV2.aspis_core.field.P; rfl
  have hvlVal := value_limit_eq
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate at hv
  cases hp : pub.payment with
  | PrivateTransfer p =>
    rw [hp] at hv
    dsimp only at hv
    obtain ⟨b, hb, hv⟩ := bind_ok_inv' hv
    cases b with
    | true => exact False.elim (ok_err_ne_ok' hv)
    | false =>
      have hpool : p.pool ≠ Array.repeat 32#usize 0#u8 := by
        rw [partialEqArray_u8_eq_bool] at hb
        exact of_decide_eq_false (Result.ok_injective hb)
      obtain ⟨b1, hb1, hv⟩ := bind_ok_inv' hv
      cases b1 with
      | true => exact False.elim (ok_err_ne_ok' hv)
      | false =>
        have hdom : p.deployment_domain ≠ Array.repeat 32#usize 0#u8 := by
          rw [partialEqArray_u8_eq_bool] at hb1
          exact of_decide_eq_false (Result.ok_injective hb1)
        by_cases has : p.asset_id ≥ AspisV2.aspis_core.field.P
        · rw [ite_eq_left has] at hv; exact False.elim (ok_err_ne_ok' hv)
        · rw [ite_eq_right has] at hv
          have hasset : CanonM31 p.asset_id := by
            change p.asset_id.val < V2.Sound.p
            have hnot : ¬ p.asset_id.val ≥ AspisV2.aspis_core.field.P.val := has
            unfold V2.Sound.p; omega
          obtain ⟨b2, hb2, hv⟩ := bind_ok_inv' hv
          cases b2 with
          | false => exact False.elim (ok_err_ne_ok' hv)
          | true =>
            obtain ⟨b3, hb3, hv⟩ := bind_ok_inv' hv
            cases b3 with
            | false => exact False.elim (ok_err_ne_ok' hv)
            | true =>
              obtain ⟨b4, hb4, hv⟩ := bind_ok_inv' hv
              cases b4 with
              | false => exact False.elim (ok_err_ne_ok' hv)
              | true =>
                obtain ⟨b5, hb5, hv⟩ := bind_ok_inv' hv
                cases b5 with
                | false => exact False.elim (ok_err_ne_ok' hv)
                | true =>
                  obtain ⟨i1, hi1, hv⟩ := bind_ok_inv' hv
                  have hi1_eq : i1 = 1073741824#u32 := Result.ok_injective (hi1.symm.trans hvlVal)
                  subst hi1_eq
                  by_cases hfee : p.fee_amount ≥ 1073741824#u32
                  · rw [ite_eq_left hfee] at hv; exact False.elim (ok_err_ne_ok' hv)
                  · rw [ite_eq_right hfee] at hv
                    have hfeeLt : p.fee_amount.val < 2 ^ 30 := by
                      have : ¬ p.fee_amount.val ≥ 1073741824 := hfee; omega
                    have hfeeCan : CanonM31 p.fee_amount := by
                      change p.fee_amount.val < V2.Sound.p; unfold V2.Sound.p; omega
                    obtain ⟨b6, hb6, hv⟩ := bind_ok_inv' hv
                    have hb6_eq : b6 = decide (p.fee_payout_token_account = Array.repeat 32#usize 0#u8) := by
                      rw [partialEqArray_u8_eq_bool] at hb6
                      exact (Result.ok_injective hb6).symm
                    subst hb6_eq
                    by_cases hne : (decide (p.fee_amount = 0#u32) !=
                        decide (p.fee_payout_token_account = Array.repeat 32#usize 0#u8)) = true
                    · rw [ite_eq_left hne] at hv; exact False.elim (ok_err_ne_ok' hv)
                    · have hiff : p.fee_amount = 0#u32 ↔
                          p.fee_payout_token_account = Array.repeat 32#usize 0#u8 := by
                        by_cases h1 : p.fee_amount = 0#u32 <;>
                          by_cases h2 : p.fee_payout_token_account = Array.repeat 32#usize 0#u8 <;>
                          simp_all
                      have hfeeVal : (absM31 p.fee_amount).val = p.fee_amount.val := by
                        unfold absM31; exact ZMod.val_natCast_of_lt hfeeCan
                      refine ⟨?_, hasset, hfeeCan, digest24_canonical_spec hb2,
                        digest24_canonical_spec hb3, digest24_canonical_spec hb4,
                        digest24_canonical_spec hb5⟩
                      simp only [V2.Sound.IOP.Payment.paymentValid, payOfPub, hp, Bool.true_eq_false,
                        false_implies, and_true]
                      refine ⟨fun h => hpool ((addrOfArray_eq_zero_iff _).mp h),
                        fun h => hdom ((addrOfArray_eq_zero_iff _).mp h),
                        by rwa [hfeeVal], ?_⟩
                      rw [addrOfArray_eq_zero_iff]
                      constructor
                      · intro hf0
                        apply hiff.mp
                        apply UScalar.val_eq_imp
                        have hz0 : (0#u32).val = 0 := rfl
                        have : (absM31 p.fee_amount).val = 0 := by rw [hf0]; rfl
                        omega
                      · intro hp0
                        have hf0 := hiff.mpr hp0
                        rw [hf0]; rfl
  | Withdrawal w =>
    rw [hp] at hv
    dsimp only at hv
    obtain ⟨b, hb, hv⟩ := bind_ok_inv' hv
    cases b with
    | true => exact False.elim (ok_err_ne_ok' hv)
    | false =>
      have hpool : w.pool ≠ Array.repeat 32#usize 0#u8 := by
        rw [partialEqArray_u8_eq_bool] at hb
        exact of_decide_eq_false (Result.ok_injective hb)
      obtain ⟨b1, hb1, hv⟩ := bind_ok_inv' hv
      cases b1 with
      | true => exact False.elim (ok_err_ne_ok' hv)
      | false =>
        have hdom : w.deployment_domain ≠ Array.repeat 32#usize 0#u8 := by
          rw [partialEqArray_u8_eq_bool] at hb1
          exact of_decide_eq_false (Result.ok_injective hb1)
        by_cases has : w.asset_id ≥ AspisV2.aspis_core.field.P
        · rw [ite_eq_left has] at hv; exact False.elim (ok_err_ne_ok' hv)
        · rw [ite_eq_right has] at hv
          have hasset : CanonM31 w.asset_id := by
            change w.asset_id.val < V2.Sound.p
            have hnot : ¬ w.asset_id.val ≥ AspisV2.aspis_core.field.P.val := has
            unfold V2.Sound.p; omega
          by_cases ham0 : w.amount = 0#u32
          · rw [ite_eq_left ham0] at hv; exact False.elim (ok_err_ne_ok' hv)
          · rw [ite_eq_right ham0] at hv
            have hamPos : 0 < w.amount.val := by
              have : w.amount.val ≠ 0 := fun hz => ham0 (UScalar.val_eq_imp _ _ hz)
              omega
            obtain ⟨i1, hi1, hv⟩ := bind_ok_inv' hv
            have hi1_eq : i1 = 1073741824#u32 := Result.ok_injective (hi1.symm.trans hvlVal)
            subst hi1_eq
            by_cases hamGe : w.amount ≥ 1073741824#u32
            · rw [ite_eq_left hamGe] at hv; exact False.elim (ok_err_ne_ok' hv)
            · rw [ite_eq_right hamGe] at hv
              have hamLt : w.amount.val < 2 ^ 30 := by
                have : ¬ w.amount.val ≥ 1073741824 := hamGe; omega
              have hamCan : CanonM31 w.amount := by
                change w.amount.val < V2.Sound.p; unfold V2.Sound.p; omega
              obtain ⟨b2, hb2, hv⟩ := bind_ok_inv' hv
              cases b2 with
              | true => exact False.elim (ok_err_ne_ok' hv)
              | false =>
                have hdest : w.destination_token_account ≠ Array.repeat 32#usize 0#u8 := by
                  rw [partialEqArray_u8_eq_bool] at hb2
                  exact of_decide_eq_false (Result.ok_injective hb2)
                obtain ⟨b3, hb3, hv⟩ := bind_ok_inv' hv
                cases b3 with
                | false => exact False.elim (ok_err_ne_ok' hv)
                | true =>
                  obtain ⟨b4, hb4, hv⟩ := bind_ok_inv' hv
                  cases b4 with
                  | false => exact False.elim (ok_err_ne_ok' hv)
                  | true =>
                    obtain ⟨b5, hb5, hv⟩ := bind_ok_inv' hv
                    cases b5 with
                    | false => exact False.elim (ok_err_ne_ok' hv)
                    | true =>
                      by_cases hfee : w.fee_amount ≥ 1073741824#u32
                      · rw [ite_eq_left hfee] at hv; exact False.elim (ok_err_ne_ok' hv)
                      · rw [ite_eq_right hfee] at hv
                        have hfeeLt : w.fee_amount.val < 2 ^ 30 := by
                          have : ¬ w.fee_amount.val ≥ 1073741824 := hfee; omega
                        have hfeeCan : CanonM31 w.fee_amount := by
                          change w.fee_amount.val < V2.Sound.p; unfold V2.Sound.p; omega
                        obtain ⟨b6, hb6, hv⟩ := bind_ok_inv' hv
                        have hb6_eq : b6 =
                            decide (w.fee_payout_token_account = Array.repeat 32#usize 0#u8) := by
                          rw [partialEqArray_u8_eq_bool] at hb6
                          exact (Result.ok_injective hb6).symm
                        subst hb6_eq
                        by_cases hne : (decide (w.fee_amount = 0#u32) !=
                            decide (w.fee_payout_token_account = Array.repeat 32#usize 0#u8)) = true
                        · rw [ite_eq_left hne] at hv; exact False.elim (ok_err_ne_ok' hv)
                        · have hiff : w.fee_amount = 0#u32 ↔
                              w.fee_payout_token_account = Array.repeat 32#usize 0#u8 := by
                            by_cases h1 : w.fee_amount = 0#u32 <;>
                              by_cases h2 : w.fee_payout_token_account = Array.repeat 32#usize 0#u8 <;>
                              simp_all
                          have hfeeVal : (absM31 w.fee_amount).val = w.fee_amount.val := by
                            unfold absM31; exact ZMod.val_natCast_of_lt hfeeCan
                          have hamVal : (absM31 w.amount).val = w.amount.val := by
                            unfold absM31; exact ZMod.val_natCast_of_lt hamCan
                          refine ⟨?_, hasset, hfeeCan, hamCan, digest24_canonical_spec hb3,
                            digest24_canonical_spec hb4, digest24_canonical_spec hb5⟩
                          simp only [V2.Sound.IOP.Payment.paymentValid, payOfPub, hp, true_implies]
                          refine ⟨fun h => hpool ((addrOfArray_eq_zero_iff _).mp h),
                            fun h => hdom ((addrOfArray_eq_zero_iff _).mp h),
                            by rwa [hfeeVal], ?_,
                            by rwa [hamVal], by rwa [hamVal],
                            fun h => hdest ((addrOfArray_eq_zero_iff _).mp h)⟩
                          rw [addrOfArray_eq_zero_iff]
                          constructor
                          · intro hf0
                            apply hiff.mp
                            apply UScalar.val_eq_imp
                            have hz0 : (0#u32).val = 0 := rfl
                            have : (absM31 w.fee_amount).val = 0 := by rw [hf0]; rfl
                            omega
                          · intro hp0
                            have hf0 := hiff.mpr hp0
                            rw [hf0]; rfl

private theorem pair_empty_roots_24_eq_emptyAt (j : ℕ) (hj : j ≤ 20) :
    ∃ a, AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j]? = some a ∧
      digestOfArray a = V2.Sound.IOP.Payment.emptyAt j := by
  have hchk : ∀ lvl : Fin 21, ∀ k : Fin 10,
      let row := (AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]?.getD
        (Array.repeat 10#usize 0#u32))
      let m := row.val[k.val]?.getD 0#u32
      m.val = (V2.Sound.IOP.Payment.emptyRoots[lvl.val]?.getD [])[k.val]?.getD 0 := by
    unfold AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 V2.Sound.IOP.Payment.emptyRoots
    decide
  have hlt21 : j < AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length := by
    rw [AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property]
    simp only [UScalar.ofNatCore_val_eq]; omega
  refine ⟨AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j],
    List.getElem?_eq_getElem hlt21, ?_⟩
  funext k
  have hk := hchk ⟨j, by omega⟩ k
  simp only [List.getElem?_eq_getElem hlt21, Option.getD_some] at hk
  simp only [digestOfArray, absM31, V2.Sound.IOP.Payment.emptyAt, List.getD_eq_getElem?_getD]
  rw [hk]

private theorem u64_shr_and_1_eq_zero_iff (idx : U64) (l : Usize) (hl : l.val < 20) :
    ((Std.U64.wrapping_shr idx (UScalar.cast .U32 l)) &&& 1#u64 = 0#u64) ↔
      idx.val.testBit l.val = false := by
  have hcast : (UScalar.cast .U32 l).val = l.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U32 l (by
      change l.val < 2 ^ 32; omega)
  have hshr : (Std.U64.wrapping_shr idx (UScalar.cast .U32 l)).val = idx.val / 2 ^ l.val := by
    have h1 := V2.Refine.OnlineProof.u64_shr_val idx (UScalar.cast .U32 l) (by omega)
    rwa [hcast] at h1
  have hand : ((Std.U64.wrapping_shr idx (UScalar.cast .U32 l)) &&& 1#u64).val =
      (idx.val / 2 ^ l.val) % 2 := by
    let x := Std.U64.wrapping_shr idx (UScalar.cast .U32 l)
    let a : BitVec UScalarTy.U64.numBits := x.bv
    let b : BitVec UScalarTy.U64.numBits := (1#u64).bv
    have h1 : (x &&& 1#u64).val = (a &&& b).toNat := rfl
    rw [h1, BitVec.toNat_and]
    change x.val &&& 1 = _
    rw [hshr, show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have htb : idx.val.testBit l.val = decide ((idx.val / 2 ^ l.val) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt : (idx.val / 2 ^ l.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases (show (idx.val / 2 ^ l.val) % 2 = 0 ∨ (idx.val / 2 ^ l.val) % 2 = 1 by omega) with h | h <;>
      simp [h]
  rw [htb]
  constructor
  · intro hz
    have hv : ((Std.U64.wrapping_shr idx (UScalar.cast .U32 l)) &&& 1#u64).val = 0 := by
      rw [hz]; rfl
    rw [hand] at hv
    simp [hv]
  · intro hf
    apply UScalar.val_eq_imp
    change ((Std.U64.wrapping_shr idx (UScalar.cast .U32 l)) &&& 1#u64).val = 0
    rw [hand]
    have hlt : (idx.val / 2 ^ l.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hne : (idx.val / 2 ^ l.val) % 2 ≠ 1 := of_decide_eq_false hf
    omega

private theorem validate_transition_24_loop_spec
    (fArr aArr : Array (Array AspisV2.aspis_core.field.M31 10#usize) 20#usize)
    (idx : U64) (carry : Usize) :
    ∀ (rem : ℕ) (lvl : Usize), lvl.val + rem = 20 →
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        fArr aArr idx carry lvl = .ok (.Ok ()) →
      ∀ j, lvl.val ≤ j → j < 20 → j ≠ carry.val →
        frontierOfArray aArr j =
          if j < carry.val ∨ idx.val.testBit j = false then V2.Sound.IOP.Payment.emptyAt j
          else frontierOfArray fArr j := by
  intro rem
  induction rem with
  | zero =>
    intro lvl hlvl _ j hj1 hj2 _
    omega
  | succ rem ih =>
    intro lvl hlvl hloop j hj1 hj2 hjne
    unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop at hloop
    rw [loop] at hloop
    unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body at hloop
    have hlt : lvl < 20#usize := by change lvl.val < 20; omega
    obtain ⟨cf, hcf, hloop⟩ := bind_ok_inv' hloop
    rw [ite_eq_left hlt] at hcf
    have hl1_val : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 :=
      usize_add_val_of_lt lvl 1#usize (by change lvl.val + 1 < 65536; omega)
    by_cases hlc : lvl = carry
    · have hne_false : (lvl != carry) = false := by simp [hlc]
      rw [hne_false] at hcf
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hcf
      have hcfEq := Result.ok_injective hcf
      subst hcfEq; dsimp only at hloop
      have hj_gt : lvl.val + 1 ≤ j := by
        have : lvl.val = carry.val := congrArg UScalar.val hlc; omega
      exact ih (Usize.wrapping_add lvl 1#usize) (by omega) hloop j (by omega) hj2 hjne
    · have hne_true : (lvl != carry) = true := bne_iff_ne.mpr hlc
      rw [hne_true] at hcf
      simp only [↓reduceIte] at hcf
      obtain ⟨expected, hexp, hcf⟩ := bind_ok_inv' hcf
      obtain ⟨a2, ha2, hcf⟩ := bind_ok_inv' hcf
      obtain ⟨b, hb, hcf⟩ := bind_ok_inv' hcf
      cases b with
      | true =>
        simp only [↓reduceIte] at hcf
        have hcfEq := Result.ok_injective hcf
        subst hcfEq; dsimp only at hloop
        exact False.elim (ok_err_ne_ok' hloop)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hcf
        have hcfEq := Result.ok_injective hcf
        subst hcfEq; dsimp only at hloop
        have ha2_eq : a2 = expected := (partialEqArray_m31_ne_false_iff a2 expected).mp hb
        by_cases hj_eq : j = lvl.val
        · subst hj_eq
          have ha2_get : aArr.val[lvl.val]? = some a2 := array_index_usize_eq_ok ha2
          have hfl_lhs : frontierOfArray aArr lvl.val = digestOfArray expected := by
            simp only [frontierOfArray, hj2, ↓reduceIte, List.getD_eq_getElem?_getD, ha2_get,
              Option.getD_some, ha2_eq]
          rw [hfl_lhs]
          obtain ⟨erow, herow, heq_erow⟩ := pair_empty_roots_24_eq_emptyAt lvl.val (by omega)
          have herow_idx : Array.index_usize
              AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl = .ok erow :=
            array_index_usize_of_getElem? herow
          by_cases hltc : lvl < carry
          · have hltc' : lvl.val < carry.val := hltc
            rw [ite_eq_left hltc, herow_idx] at hexp
            have := Result.ok_injective hexp; subst this
            simp [hltc', heq_erow]
          · have hltc' : ¬ lvl.val < carry.val := hltc
            rw [ite_eq_right hltc] at hexp
            simp only [lift, bind_ok] at hexp
            by_cases hbit : (Std.U64.wrapping_shr idx (UScalar.cast .U32 lvl)) &&& 1#u64 = 0#u64
            · rw [ite_eq_left hbit, herow_idx] at hexp
              have := Result.ok_injective hexp; subst this
              have htb := (u64_shr_and_1_eq_zero_iff idx lvl hj2).mp hbit
              simp [hltc', htb, heq_erow]
            · rw [ite_eq_right hbit] at hexp
              have htb : idx.val.testBit lvl.val ≠ false :=
                fun hf => hbit ((u64_shr_and_1_eq_zero_iff idx lvl hj2).mpr hf)
              have hnotOr : ¬ (lvl.val < carry.val ∨ idx.val.testBit lvl.val = false) :=
                fun hor => hor.elim hltc' htb
              have hf_get : fArr.val[lvl.val]? = some expected := array_index_usize_eq_ok hexp
              rw [ite_eq_right hnotOr]
              simp only [frontierOfArray, hj2, ↓reduceIte, List.getD_eq_getElem?_getD, hf_get,
                Option.getD_some]
        · exact ih (Usize.wrapping_add lvl 1#usize) (by omega) hloop j (by omega) hj2 hjne

private theorem transitionValid_of_statementValid
    {pub : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24}
    (hv : StatementValid pub) :
    V2.Sound.IOP.Payment.transitionValid (payOfPub pub) := by
  have hcapVal := pair_capacity_24_eq
  obtain ⟨_, a, a1, ha, ha1, hvt⟩ := hv
  have hpool_eq : addrOfArray a = (payOfPub pub).pool := by
    cases hp : pub.payment <;> rw [hp] at ha <;>
      simp [AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool, payOfPub, hp] at ha ⊢ <;>
      subst ha <;> rfl
  have hdom_eq : addrOfArray a1 = (payOfPub pub).domain := by
    cases hp : pub.payment <;> rw [hp] at ha1 <;>
      simp [AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain,
        payOfPub, hp] at ha1 ⊢ <;>
      subst ha1 <;> rfl
  unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 at hvt
  obtain ⟨b, hb, hvt⟩ := bind_ok_inv' hvt
  cases b with
  | true => exact False.elim (ok_err_ne_ok' hvt)
  | false =>
    have hpEq : pub.transition.live_snapshot.pool = a :=
      (partialEqArray_u8_ne_false_iff _ _).mp hb
    obtain ⟨b1, hb1, hvt⟩ := bind_ok_inv' hvt
    cases b1 with
    | true => exact False.elim (ok_err_ne_ok' hvt)
    | false =>
      have hdEq : pub.transition.live_snapshot.deployment_domain = a1 :=
        (partialEqArray_u8_ne_false_iff _ _).mp hb1
      by_cases hseq : pub.transition.live_snapshot.sequence ≠
          pub.transition.live_snapshot.next_pair_index
      · have hne : (pub.transition.live_snapshot.sequence !=
            pub.transition.live_snapshot.next_pair_index) = true := bne_iff_ne.mpr hseq
        rw [hne] at hvt; exact False.elim (ok_err_ne_ok' hvt)
      · push Not at hseq
        have hne : (pub.transition.live_snapshot.sequence !=
            pub.transition.live_snapshot.next_pair_index) = false := by simp [hseq]
        rw [hne] at hvt; simp only [Bool.false_eq_true, ↓reduceIte] at hvt
        obtain ⟨cap, hcap, hvt⟩ := bind_ok_inv' hvt
        have hcap_eq : cap = 1048576#u64 := Result.ok_injective (hcap.symm.trans hcapVal)
        subst hcap_eq
        by_cases hlt : pub.transition.live_snapshot.next_pair_index ≥ 1048576#u64
        · rw [ite_eq_left hlt] at hvt; exact False.elim (ok_err_ne_ok' hvt)
        · rw [ite_eq_right hlt] at hvt
          have hidxLt : pub.transition.live_snapshot.next_pair_index.val < 2 ^ 20 := by
            have : ¬ pub.transition.live_snapshot.next_pair_index.val ≥ 1048576 := hlt; omega
          obtain ⟨o, ho, hvt⟩ := bind_ok_inv' hvt
          obtain ⟨b2, hb2, hvt⟩ := bind_ok_inv' hvt
          cases b2 with
          | true => exact False.elim (ok_err_ne_ok' hvt)
          | false =>
            have ho_eq : o = some (U64.ofNatCore (pub.transition.live_snapshot.next_pair_index.val + 1)
                (by change _ < 2 ^ 64; omega)) := by
              have h1 := Result.ok_injective ho
              subst h1
              unfold U64.checked_add core.num.checked_add_UScalar
              have hsum : pub.transition.live_snapshot.next_pair_index + 1#u64 =
                  Result.ok (U64.ofNatCore (pub.transition.live_snapshot.next_pair_index.val + 1)
                    (by change _ < 2 ^ 64; omega)) := by
                change UScalar.tryMk .U64
                  (pub.transition.live_snapshot.next_pair_index.val + (1#u64).val) = _
                unfold UScalar.tryMk UScalar.tryMkOpt Result.ofOption
                have hcb : UScalar.check_bounds .U64
                    (pub.transition.live_snapshot.next_pair_index.val + (1#u64).val) = true := by
                  unfold UScalar.check_bounds
                  simp only [decide_eq_true_eq]
                  change pub.transition.live_snapshot.next_pair_index.val + 1 < 2 ^ 64
                  omega
                rw [dite_eq_left hcb]
                rfl
              rw [hsum]; rfl
            have hnext_eq : o = some pub.transition.candidate_afterstate.next_pair_index := by
              unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hb2
              dsimp only [core.option.Option.Insts.CoreCmpPartialEqOption] at hb2
              rw [V2.Refine.optional_index, bind_tc_ok] at hb2
              have hdec : decide (o = some pub.transition.candidate_afterstate.next_pair_index) = true := by
                have := Result.ok_injective hb2
                cases h : decide (o = some pub.transition.candidate_afterstate.next_pair_index) <;>
                  simp [h] at this ⊢
              exact of_decide_eq_true hdec
            have hnextVal : pub.transition.candidate_afterstate.next_pair_index.val =
                pub.transition.live_snapshot.next_pair_index.val + 1 := by
              have := Option.some.inj (ho_eq.symm.trans hnext_eq)
              rw [← this]; rfl
            obtain ⟨carry, hcarry, hvt⟩ := bind_ok_inv' hvt
            have hcarryEq : carry.val = V2.Sound.IOP.Payment.carry (payOfPub pub).toStatement := by
              have hidxEq : pub.transition.live_snapshot.next_pair_index.val =
                  (payOfPub pub).toStatement.appendIndex := by
                cases hp : pub.payment <;> simp [payOfPub, hp]
              obtain ⟨c', hc', hcv⟩ :=
                V2.Refine.OnlineProof.bounded_append_carry_refines
                  pub.transition.live_snapshot.next_pair_index (payOfPub pub).toStatement hidxEq
              have : carry = c' := Result.ok_injective (hcarry.symm.trans hc')
              rw [this, hcv]
            have hloop := validate_transition_24_loop_spec
              pub.transition.live_snapshot.frontier
              pub.transition.candidate_afterstate.next_frontier
              pub.transition.live_snapshot.next_pair_index carry 20 0#usize rfl hvt
            have hlp : (payOfPub pub).livePool = (payOfPub pub).pool := by
              rw [← hpool_eq, ← hpEq]
              cases hp : pub.payment <;> simp [payOfPub, hp]
            have hld : (payOfPub pub).liveDomain = (payOfPub pub).domain := by
              rw [← hdom_eq, ← hdEq]
              cases hp : pub.payment <;> simp [payOfPub, hp]
            have hseq' : (payOfPub pub).sequenceNumber = (payOfPub pub).appendIndex := by
              have : pub.transition.live_snapshot.sequence.val =
                  pub.transition.live_snapshot.next_pair_index.val := congrArg UScalar.val hseq
              cases hp : pub.payment <;> simp [payOfPub, hp, this]
            have hidxLt' : (payOfPub pub).appendIndex < 2 ^ 20 := by
              cases hp : pub.payment <;> simpa [payOfPub, hp] using hidxLt
            have hnext' : (payOfPub pub).next = (payOfPub pub).appendIndex + 1 := by
              cases hp : pub.payment <;> simp [payOfPub, hp, hnextVal]
            refine ⟨hlp, hld, hseq', hidxLt', hnext', fun j hj hne => ?_⟩
            have hj_out := hloop j (Nat.zero_le _) hj (by rwa [hcarryEq])
            rw [hcarryEq] at hj_out
            cases hp : pub.payment <;>
              (simp only [payOfPub, hp] at hj_out ⊢; exact hj_out)

private theorem incrementalMerkleTree24_validate_loop_spec
    (idx : U64) (root : Array AspisV2.aspis_core.field.M31 10#usize)
    (frontier : Array (Array AspisV2.aspis_core.field.M31 10#usize) 20#usize) :
    ∀ (rem : ℕ) (l : Usize), l.val + rem = 20 →
      AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.validate_loop
        idx root frontier l = .ok (.Ok ()) →
      (idx = 0#u64 → digestOfArray root = V2.Sound.IOP.Payment.emptyAt 20) ∧
      ∀ j, l.val ≤ j → j < 20 →
        (∃ a, frontier.val[j]? = some a ∧ DigestM31Match a (digestOfArray a)) ∧
        (idx.val.testBit j = false → frontierOfArray frontier j = V2.Sound.IOP.Payment.emptyAt j) := by
  intro rem
  induction rem with
  | zero =>
    intro l hl hloop
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.validate_loop at hloop
    rw [loop] at hloop
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.validate_loop.body at hloop
    have hge : ¬ l < AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
      unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      change ¬ l.val < 20; omega
    obtain ⟨cf, hcf, hloop⟩ := bind_ok_inv' hloop
    rw [ite_eq_right hge] at hcf
    refine ⟨?_, fun j hj1 hj2 => by omega⟩
    intro hz
    rw [ite_eq_left hz] at hcf
    obtain ⟨a2, ha2, hcf⟩ := bind_ok_inv' hcf
    obtain ⟨b, hb, hcf⟩ := bind_ok_inv' hcf
    cases b with
    | true =>
      simp only [↓reduceIte] at hcf
      have hcfEq := Result.ok_injective hcf
      subst hcfEq; dsimp only at hloop
      exact False.elim (ok_err_ne_ok' hloop)
    | false =>
      have hreq : root = a2 := (partialEqArray_m31_ne_false_iff root a2).mp hb
      obtain ⟨erow, herow, heq_erow⟩ := pair_empty_roots_24_eq_emptyAt 20 (le_refl 20)
      have herow_idx : Array.index_usize
          AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24
          AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 = .ok erow :=
        array_index_usize_of_getElem? (by
          unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
          exact herow)
      have ha2_eq : a2 = erow := Result.ok_injective (ha2.symm.trans herow_idx)
      rw [hreq, ha2_eq, heq_erow]
  | succ rem ih =>
    intro l hl hloop
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.validate_loop at hloop
    rw [loop] at hloop
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.validate_loop.body at hloop
    have hlt : l < AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
      unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      change l.val < 20; omega
    obtain ⟨cf, hcf, hloop⟩ := bind_ok_inv' hloop
    rw [ite_eq_left hlt] at hcf
    obtain ⟨a2, ha2, hcf⟩ := bind_ok_inv' hcf
    have ha2_get : frontier.val[l.val]? = some a2 := array_index_usize_eq_ok ha2
    obtain ⟨b, hb, hcf⟩ := bind_ok_inv' hcf
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcf
      have hcfEq := Result.ok_injective hcf
      subst hcfEq; dsimp only at hloop
      exact False.elim (ok_err_ne_ok' hloop)
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at hcf
      have hl1_val : (Usize.wrapping_add l 1#usize).val = l.val + 1 :=
        usize_add_val_of_lt l 1#usize (by change l.val + 1 < 65536; omega)
      by_cases hbit : (Std.U64.wrapping_shr idx (UScalar.cast .U32 l)) &&& 1#u64 = 0#u64
      · rw [ite_eq_left hbit] at hcf
        obtain ⟨a3, ha3, hcf⟩ := bind_ok_inv' hcf
        obtain ⟨b1, hb1, hcf⟩ := bind_ok_inv' hcf
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hcf
          have hcfEq := Result.ok_injective hcf
          subst hcfEq; dsimp only at hloop
          exact False.elim (ok_err_ne_ok' hloop)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcf
          have hcfEq := Result.ok_injective hcf
          subst hcfEq; dsimp only at hloop
          have htail := ih (Usize.wrapping_add l 1#usize) (by omega) hloop
          refine ⟨htail.1, fun j hj1 hj2 => ?_⟩
          by_cases hj_eq : j = l.val
          · subst hj_eq
            have ha2_eq : a2 = a3 := (partialEqArray_m31_ne_false_iff a2 a3).mp hb1
            obtain ⟨erow, herow, heq_erow⟩ := pair_empty_roots_24_eq_emptyAt l.val (by omega)
            have herow_idx : Array.index_usize
                AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 l = .ok erow :=
              array_index_usize_of_getElem? herow
            have ha3_eq : a3 = erow := Result.ok_injective (ha3.symm.trans herow_idx)
            refine ⟨⟨a2, ha2_get, digest24_canonical_spec hb⟩, fun _ => ?_⟩
            simp only [frontierOfArray, hj2, ↓reduceIte, List.getD_eq_getElem?_getD, ha2_get,
              Option.getD_some, ha2_eq, ha3_eq, heq_erow]
          · exact htail.2 j (by omega) hj2
      · rw [ite_eq_right hbit] at hcf
        have hcfEq := Result.ok_injective hcf
        subst hcfEq; dsimp only at hloop
        have htail := ih (Usize.wrapping_add l 1#usize) (by omega) hloop
        refine ⟨htail.1, fun j hj1 hj2 => ?_⟩
        by_cases hj_eq : j = l.val
        · subst hj_eq
          refine ⟨⟨a2, ha2_get, digest24_canonical_spec hb⟩, fun hf => ?_⟩
          exact False.elim (hbit ((u64_shr_and_1_eq_zero_iff idx l hj2).mpr hf))
        · exact htail.2 j (by omega) hj2

private theorem incrementalMerkleTree24_validate_spec
    {tree : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24}
    (hv : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.validate tree =
      .ok (.Ok ())) :
    V2.Sound.IOP.Payment.canonicalTree tree.next_leaf_index.val (digestOfArray tree.root)
      (frontierOfArray tree.frontier) ∧
    DigestM31Match tree.root (digestOfArray tree.root) ∧
    (∀ j : Fin 20, ∃ a, tree.frontier.val[j.val]? = some a ∧
      DigestM31Match a (frontierOfArray tree.frontier j.val)) := by
  have hcapVal := pair_capacity_24_eq
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.validate at hv
  obtain ⟨cap, hcap, hv⟩ := bind_ok_inv' hv
  have hcap_eq : cap = 1048576#u64 := Result.ok_injective (hcap.symm.trans hcapVal)
  subst hcap_eq
  by_cases hgt : tree.next_leaf_index > 1048576#u64
  · rw [ite_eq_left hgt] at hv; exact False.elim (ok_err_ne_ok' hv)
  · rw [ite_eq_right hgt] at hv
    have hle : tree.next_leaf_index.val ≤ 2 ^ 20 := by
      have : ¬ tree.next_leaf_index.val > 1048576 := hgt; omega
    obtain ⟨b, hb, hv⟩ := bind_ok_inv' hv
    cases b with
    | false => exact False.elim (ok_err_ne_ok' hv)
    | true =>
      have hloop := incrementalMerkleTree24_validate_loop_spec
        tree.next_leaf_index tree.root tree.frontier 20 0#usize rfl hv
      refine ⟨⟨hle, fun hz => hloop.1 (UScalar.val_eq_imp tree.next_leaf_index 0#u64 (by simpa using hz)),
        fun j hj htb => (hloop.2 j (Nat.zero_le _) hj).2 htb⟩,
        digest24_canonical_spec hb, fun j => ?_⟩
      obtain ⟨a, ha, hdm⟩ := (hloop.2 j.val (Nat.zero_le _) j.isLt).1
      refine ⟨a, ha, ?_⟩
      have hfeq : frontierOfArray tree.frontier j.val = digestOfArray a := by
        simp only [frontierOfArray, j.isLt, ↓reduceIte, List.getD_eq_getElem?_getD, ha,
          Option.getD_some]
      rwa [hfeq]

/-! ## 5. Exact Byte-Level Decoding Specs (`decode_digest24_canonical`, `IncrementalMerkleTree24.decode`, `PaymentPublic24.decode`) -/

private theorem decode_digest24_canonical_loop_spec (raw : Array U8 40#usize) :
    ∀ (rem : ℕ) (i : Usize) (acc out : Array AspisV2.aspis_core.field.M31 10#usize),
      i.val + rem = 10 →
      (∀ j < i.val,
        let w := acc.val.getD j 0#u32
        CanonM31 w ∧
        V2.Sound.RO.Exchange.le32 (absM31 w).val =
          V2.Refine.bytes ((raw.val.drop (4 * j)).take 4)) →
      AspisV2.aspis_statement.poseidon24.decode_digest24_canonical_loop raw acc i =
        .ok (.Ok out) →
      ∀ j < 10,
        let w := out.val.getD j 0#u32
        CanonM31 w ∧
        V2.Sound.RO.Exchange.le32 (absM31 w).val =
          V2.Refine.bytes ((raw.val.drop (4 * j)).take 4) := by
  intro rem
  induction rem with
  | zero =>
    intro i acc out hi hacc hloop j hj
    unfold AspisV2.aspis_statement.poseidon24.decode_digest24_canonical_loop at hloop
    rw [loop] at hloop
    unfold AspisV2.aspis_statement.poseidon24.decode_digest24_canonical_loop.body at hloop
    have hge : ¬ i < AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
      unfold AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      change ¬ i.val < 10; omega
    obtain ⟨cf, hcf, hloop⟩ := bind_ok_inv' hloop
    dsimp only at hcf
    rw [ite_eq_right hge] at hcf
    have hcfEq := Result.ok_injective hcf
    subst hcfEq; dsimp only at hloop
    have hout := core.result.Result.Ok.inj (Result.ok_injective hloop)
    subst hout
    exact hacc j (by omega)
  | succ rem ih =>
    intro i acc out hi hacc hloop j hj
    unfold AspisV2.aspis_statement.poseidon24.decode_digest24_canonical_loop at hloop
    rw [loop] at hloop
    unfold AspisV2.aspis_statement.poseidon24.decode_digest24_canonical_loop.body at hloop
    have hlt : i < AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
      unfold AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      change i.val < 10; omega
    obtain ⟨cf, hcf, hloop⟩ := bind_ok_inv' hloop
    dsimp only at hcf
    rw [ite_eq_left hlt] at hcf
    have hm_val : (Usize.wrapping_mul 4#usize i).val = 4 * i.val :=
      usize_mul_val_of_lt 4#usize i (by change 4 * i.val < 65536; omega)
    have ha1_val : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize).val = 4 * i.val + 1 := by
      rw [usize_add_val_of_lt _ _ (by change (Usize.wrapping_mul 4#usize i).val + 1 < 65536; omega), hm_val]; rfl
    have ha2_val : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize).val = 4 * i.val + 2 := by
      rw [usize_add_val_of_lt _ _ (by change (Usize.wrapping_mul 4#usize i).val + 2 < 65536; omega), hm_val]; rfl
    have ha3_val : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize).val = 4 * i.val + 3 := by
      rw [usize_add_val_of_lt _ _ (by change (Usize.wrapping_mul 4#usize i).val + 3 < 65536; omega), hm_val]; rfl
    have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_add_val_of_lt i 1#usize (by change i.val + 1 < 65536; omega)
    obtain ⟨i1, hi1, hcf⟩ := bind_ok_inv' hcf
    have hi1_eq : i1 = Usize.wrapping_mul 4#usize i := (Result.ok_injective hi1).symm
    subst hi1_eq
    obtain ⟨b0, hb0, hcf⟩ := bind_ok_inv' hcf
    obtain ⟨i3, hi3, hcf⟩ := bind_ok_inv' hcf
    have hi3_eq : i3 = Usize.wrapping_mul 4#usize i := (Result.ok_injective hi3).symm
    subst hi3_eq
    obtain ⟨i4, hi4, hcf⟩ := bind_ok_inv' hcf
    have hi4_eq : i4 = Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize :=
      (Result.ok_injective hi4).symm
    subst hi4_eq
    obtain ⟨b1, hb1, hcf⟩ := bind_ok_inv' hcf
    obtain ⟨i6, hi6, hcf⟩ := bind_ok_inv' hcf
    have hi6_eq : i6 = Usize.wrapping_mul 4#usize i := (Result.ok_injective hi6).symm
    subst hi6_eq
    obtain ⟨i7, hi7, hcf⟩ := bind_ok_inv' hcf
    have hi7_eq : i7 = Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize :=
      (Result.ok_injective hi7).symm
    subst hi7_eq
    obtain ⟨b2, hb2, hcf⟩ := bind_ok_inv' hcf
    obtain ⟨i9, hi9, hcf⟩ := bind_ok_inv' hcf
    have hi9_eq : i9 = Usize.wrapping_mul 4#usize i := (Result.ok_injective hi9).symm
    subst hi9_eq
    obtain ⟨i10, hi10, hcf⟩ := bind_ok_inv' hcf
    have hi10_eq : i10 = Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize :=
      (Result.ok_injective hi10).symm
    subst hi10_eq
    obtain ⟨b3, hb3, hcf⟩ := bind_ok_inv' hcf
    obtain ⟨word, hword, hcf⟩ := bind_ok_inv' hcf
    have hword_eq : word = core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) :=
      (Result.ok_injective hword).symm
    subst hword_eq
    have hg0 : raw.val[(Usize.wrapping_mul 4#usize i).val]? = some b0 := array_index_usize_eq_ok hb0
    have hg1 : raw.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize).val]? = some b1 :=
      array_index_usize_eq_ok hb1
    have hg2 : raw.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize).val]? = some b2 :=
      array_index_usize_eq_ok hb2
    have hg3 : raw.val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize).val]? = some b3 :=
      array_index_usize_eq_ok hb3
    rw [hm_val] at hg0; rw [ha1_val] at hg1; rw [ha2_val] at hg2; rw [ha3_val] at hg3
    let word := core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])
    by_cases hge : word ≥ AspisV2.aspis_core.field.P
    · rw [ite_eq_left hge] at hcf
      have hcfEq := Result.ok_injective hcf
      subst hcfEq; dsimp only at hloop
      exact False.elim (ok_err_ne_ok' hloop)
    · rw [ite_eq_right hge] at hcf
      have hcan : CanonM31 word := by
        change word.val < V2.Sound.p
        have hnot : ¬ word.val ≥ AspisV2.aspis_core.field.P.val := hge
        have hp : AspisV2.aspis_core.field.P.val = 2147483647 := by
          unfold AspisV2.aspis_core.field.P; rfl
        unfold V2.Sound.p; omega
      obtain ⟨acc1, hacc1, hcf⟩ := bind_ok_inv' hcf
      obtain ⟨iNext, hiNext, hcf⟩ := bind_ok_inv' hcf
      have hiNext_eq : iNext = Usize.wrapping_add i 1#usize := (Result.ok_injective hiNext).symm
      subst hiNext_eq
      have hcfEq := Result.ok_injective hcf
      subst hcfEq; dsimp only at hloop
      have hacc1_val : acc1.val = acc.val.set i.val word := array_update_eq_ok hacc1
      have hlen_acc : acc.val.length = 10 := acc.property
      have hdrop4 : (raw.val.drop (4 * i.val)).take 4 = [b0, b1, b2, b3] := by
        have hlen_raw : raw.val.length = 40 := raw.property
        apply List.ext_getElem
        · simp [hlen_raw]; omega
        · intro t ht1 ht2
          have ht4 : t < 4 := by simpa using ht2
          rw [List.getElem_take, List.getElem_drop]
          have hge_idx : 4 * i.val + t < raw.val.length := by omega
          have hsome : raw.val[4 * i.val + t]? = some raw.val[4 * i.val + t] :=
            List.getElem?_eq_getElem hge_idx
          rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
          · exact Option.some.inj (hsome.symm.trans hg0)
          · exact Option.some.inj (hsome.symm.trans hg1)
          · exact Option.some.inj (hsome.symm.trans hg2)
          · exact Option.some.inj (hsome.symm.trans hg3)
      apply ih (Usize.wrapping_add i 1#usize) acc1 out (by omega) _ hloop j hj
      intro k hk
      rw [hi1_val] at hk
      by_cases hki : k = i.val
      · subst hki
        have hgetk : acc1.val.getD i.val 0#u32 = word := by
          rw [List.getD_eq_getElem?_getD, hacc1_val, List.getElem?_set_self (by omega)]
          rfl
        rw [hgetk, hdrop4]
        refine ⟨hcan, ?_⟩
        have hval : (absM31 word).val = word.val := by
          unfold absM31; exact ZMod.val_natCast_of_lt hcan
        rw [hval]
        exact le32_eq_u32_from_le_bytes_arr (Array.make 4#usize [b0, b1, b2, b3])
      · have hgetk : acc1.val.getD k 0#u32 = acc.val.getD k 0#u32 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hacc1_val,
            List.getElem?_set_ne (fun h => hki h.symm)]
        rw [hgetk]
        exact hacc k (by omega)

private theorem list_ofFn_succ_flatten {α : Type} {n : ℕ} (f : Fin (n + 1) → List α) :
    (List.ofFn f).flatten =
      (List.ofFn (fun i : Fin n => f i.castSucc)).flatten ++ f (Fin.last n) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]

private theorem decode_digest24_canonical_bytes {raw : Array U8 40#usize}
    {d : Array AspisV2.aspis_core.field.M31 10#usize}
    (h : AspisV2.aspis_statement.poseidon24.decode_digest24_canonical raw = .ok (.Ok d)) :
    V2.Sound.RO.Exchange.Strict.Run.encodeWords (digestOfArray d) = V2.Refine.bytes raw.val := by
  unfold AspisV2.aspis_statement.poseidon24.decode_digest24_canonical at h
  have hspec := decode_digest24_canonical_loop_spec raw 10 0#usize _ d rfl
    (fun _ hj => by change _ < 0 at hj; omega) h
  have hprefix : ∀ (k : ℕ) (hk : k ≤ 10),
      (List.ofFn (fun i : Fin k =>
        V2.Sound.RO.Exchange.le32 (digestOfArray d ⟨i.val, by have := i.isLt; omega⟩).val)).flatten =
      V2.Refine.bytes (raw.val.take (4 * k)) := by
    intro k
    induction k with
    | zero => intro _; simp [V2.Refine.bytes]
    | succ k ih =>
      intro hk
      rw [list_ofFn_succ_flatten]
      have hih := ih (by omega)
      have hstep := (hspec k (by omega)).2
      have hsplit := list_take_drop_split raw.val (4 * k) (4 * (k + 1)) (by omega)
      rw [show 4 * (k + 1) - 4 * k = 4 by omega] at hsplit
      rw [hsplit, V2.Refine.bytes, List.map_append]
      exact congrArg₂ (· ++ ·) hih hstep
  have h10 := hprefix 10 (le_refl 10)
  have htake : raw.val.take 40 = raw.val := List.take_of_length_le (by
    have hp := raw.property; simp only [UScalar.ofNatCore_val_eq] at hp; omega)
  rw [htake] at h10
  exact h10

private theorem decode_frontier_loop_spec (s : Slice U8) (hslen : s.val.length = 848) :
    ∀ (rem : ℕ) (l : Usize)
      (acc out : Array (Array AspisV2.aspis_core.field.M31 10#usize) 20#usize),
      l.val + rem = 20 →
      (∀ j < l.val,
        V2.Sound.RO.Exchange.Strict.Run.encodeWords (frontierOfArray acc j) =
          V2.Refine.bytes ((s.val.drop (48 + 40 * j)).take 40)) →
      AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop s acc l =
        .ok (out, 20#usize) →
      ∀ j < 20,
        V2.Sound.RO.Exchange.Strict.Run.encodeWords (frontierOfArray out j) =
          V2.Refine.bytes ((s.val.drop (48 + 40 * j)).take 40) := by
  intro rem
  induction rem with
  | zero =>
    intro l acc out hl hacc hloop j hj
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop at hloop
    rw [loop] at hloop
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body at hloop
    have hge : ¬ l < AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
      unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      change ¬ l.val < 20; omega
    obtain ⟨cf, hcf, hloop⟩ := bind_ok_inv' hloop
    dsimp only at hcf
    rw [ite_eq_right hge] at hcf
    have hcfEq := Result.ok_injective hcf
    subst hcfEq; dsimp only at hloop
    have hout := (Prod.mk.inj (Result.ok_injective hloop)).1
    subst hout
    exact hacc j (by omega)
  | succ rem ih =>
    intro l acc out hl hacc hloop j hj
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop at hloop
    rw [loop] at hloop
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier_loop.body at hloop
    have hlt : l < AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
      unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      change l.val < 20; omega
    obtain ⟨cf, hcf, hloop⟩ := bind_ok_inv' hloop
    dsimp only at hcf
    rw [ite_eq_left hlt] at hcf
    simp only [lift, bind_ok] at hcf
    have hmul : (Usize.wrapping_mul 40#usize l).val = 40 * l.val :=
      usize_mul_val_of_lt 40#usize l (by change 40 * l.val < 65536; omega)
    have hstart : (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)).val = 48 + 40 * l.val := by
      rw [usize_add_val_of_lt _ _ (by change 48 + (Usize.wrapping_mul 40#usize l).val < 65536; omega), hmul]; rfl
    have hend : (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)) 40#usize).val =
        48 + 40 * l.val + 40 := by
      rw [usize_add_val_of_lt _ _ (by change (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)).val + 40 < 65536; omega), hstart]; rfl
    have hl1 : (Usize.wrapping_add l 1#usize).val = l.val + 1 :=
      usize_add_val_of_lt l 1#usize (by change l.val + 1 < 65536; omega)
    obtain ⟨s2, hs2, hcf⟩ := bind_ok_inv' hcf
    obtain ⟨s3, hs3, hcf⟩ := bind_ok_inv' hcf
    obtain ⟨r, hr, hcf⟩ := bind_ok_inv' hcf
    cases r with
    | Err _ =>
      have hcfEq := Result.ok_injective hcf
      subst hcfEq; dsimp only at hloop
      have hl20 : l = 20#usize := (Prod.mk.inj (Result.ok_injective hloop)).2
      have : l.val = 20 := congrArg UScalar.val hl20
      omega
    | Ok d =>
      obtain ⟨acc1, hacc1, hcf⟩ := bind_ok_inv' hcf
      have hcfEq := Result.ok_injective hcf
      subst hcfEq; dsimp only at hloop
      have hs2_val := (slice_index_range_val hs2).2.2
      rw [hstart, hend, show 48 + 40 * l.val + 40 - (48 + 40 * l.val) = 40 by omega] at hs2_val
      have hs3_val := slice_copy_from_slice_val hs3
      have hraw1_val : (Array.from_slice (Array.repeat 40#usize 0#u8) s3).val =
          (s.val.drop (48 + 40 * l.val)).take 40 := by
        have hback : (Array.from_slice (Array.repeat 40#usize 0#u8) s3).val = s3.val := by
          unfold Array.from_slice
          have hs3len : s3.val.length = 40 := by rw [hs3_val, hs2_val]; simp [hslen]; omega
          simp [hs3len]
        rw [hback, hs3_val, hs2_val]
      have hd_bytes := decode_digest24_canonical_bytes hr
      rw [hraw1_val] at hd_bytes
      have hacc1_val : acc1.val = acc.val.set l.val d := array_update_eq_ok hacc1
      have hlen_acc : acc.val.length = 20 := acc.property
      apply ih (Usize.wrapping_add l 1#usize) acc1 out (by omega) _ hloop j hj
      intro k hk
      rw [hl1] at hk
      by_cases hkl : k = l.val
      · subst hkl
        have hfk : frontierOfArray acc1 l.val = digestOfArray d := by
          simp only [frontierOfArray, (show l.val < 20 by omega), ↓reduceIte,
            List.getD_eq_getElem?_getD, hacc1_val,
            List.getElem?_set_self (by show l.val < acc.val.length; omega),
            Option.getD_some]
        rw [hfk]
        exact hd_bytes
      · have hfk : frontierOfArray acc1 k = frontierOfArray acc k := by
          simp only [frontierOfArray, (show k < 20 by omega), ↓reduceIte,
            List.getD_eq_getElem?_getD, hacc1_val, List.getElem?_set_ne (fun h => hkl h.symm)]
        rw [hfk]
        exact hacc k (by omega)

private theorem encodeWords_frontier_eq (f : ℕ → V2.Sound.IOP.Payment.Digest) :
    V2.Sound.RO.Exchange.Strict.Run.encodeWords (fun i : Fin (20 * 10) =>
      let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
      f j.1.val j.2) =
    (List.ofFn (fun l : Fin 20 =>
      V2.Sound.RO.Exchange.Strict.Run.encodeWords (f l.val))).flatten := by
  have hprefix : ∀ (k : ℕ), k ≤ 20 →
      (List.ofFn (fun i : Fin (k * 10) =>
        V2.Sound.RO.Exchange.le32 (f (i.val / 10) ⟨i.val % 10, Nat.mod_lt _ (by omega)⟩).val)).flatten =
      (List.ofFn (fun l : Fin k =>
        V2.Sound.RO.Exchange.Strict.Run.encodeWords (f l.val))).flatten := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      conv_rhs => rw [list_ofFn_succ_flatten]
      simp only [Fin.val_castSucc]
      rw [← ih (by omega)]
      have hsplit : ∀ (m : ℕ) (g : Fin (k * 10 + m) → List UInt8),
          (List.ofFn g).flatten =
          (List.ofFn (fun i : Fin (k * 10) => g ⟨i.val, by omega⟩)).flatten ++
          (List.ofFn (fun j : Fin m => g ⟨k * 10 + j.val, by omega⟩)).flatten := by
        intro m
        induction m with
        | zero => intro g; simp
        | succ m ihm =>
          intro g
          rw [list_ofFn_succ_flatten, list_ofFn_succ_flatten, ← List.append_assoc]
          congr 1
          exact ihm (fun i => g ⟨i.val, by have := i.isLt; omega⟩)
      have h10 := hsplit 10 (fun i : Fin (k * 10 + 10) =>
        V2.Sound.RO.Exchange.le32 (f (i.val / 10) ⟨i.val % 10, Nat.mod_lt _ (by omega)⟩).val)
      have hcast : (List.ofFn (fun i : Fin ((k + 1) * 10) =>
          V2.Sound.RO.Exchange.le32 (f (i.val / 10) ⟨i.val % 10, Nat.mod_lt _ (by omega)⟩).val)).flatten =
          (List.ofFn (fun i : Fin (k * 10 + 10) =>
            V2.Sound.RO.Exchange.le32 (f (i.val / 10) ⟨i.val % 10, Nat.mod_lt _ (by omega)⟩).val)).flatten := by
        congr 1
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        simp only [List.getElem_ofFn]
      rw [hcast, h10]
      congr 1
      unfold V2.Sound.RO.Exchange.Strict.Run.encodeWords
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.length_ofFn] at hj1
      simp only [List.getElem_ofFn]
      have hdiv : (k * 10 + j) / 10 = k := by omega
      have hmod : (k * 10 + j) % 10 = j := by omega
      simp only [hdiv, hmod, Fin.val_last]
  have h20 := hprefix 20 (le_refl 20)
  rw [← h20]
  unfold V2.Sound.RO.Exchange.Strict.Run.encodeWords
  congr 1

private theorem incrementalMerkleTree24_decode_spec {s : Slice U8}
    {tree : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24}
    (h : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode s =
      .ok (.Ok tree)) :
    s.val.length = 848 ∧
    AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.validate tree =
      .ok (.Ok ()) ∧
    V2.Sound.RO.Exchange.Strict.Run.state tree.next_leaf_index.val (digestOfArray tree.root)
      (frontierOfArray tree.frontier) = V2.Refine.bytes s.val := by
  have htsVal := tree_state_24_bytes_eq
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv' h
  have hi1_eq : i1 = 848#usize := Result.ok_injective (hi1.symm.trans htsVal)
  subst hi1_eq
  by_cases hlen : Slice.len s ≠ 848#usize
  · have hne : (Slice.len s != 848#usize) = true := bne_iff_ne.mpr hlen
    rw [hne] at h; exact False.elim (ok_err_ne_ok' h)
  · push Not at hlen
    have hslen : s.val.length = 848 := by
      have := congrArg UScalar.val hlen; simpa [Slice.len, Slice.length] using this
    have hne : (Slice.len s != 848#usize) = false := by simp [hlen]
    rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s0, hs0, h⟩ := bind_ok_inv' h
    obtain ⟨r0, hr0, h⟩ := bind_ok_inv' h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv' h
    obtain ⟨val, hval, h⟩ := try_branch_ok_inv h (fun _ => rfl)
    have hr0_ok : r0 = .Ok val := map_err_ok_inv' (hr1.trans (congrArg Result.ok hval))
    have hval_bytes : val.val = s.val.take 8 := by
      have h1 := try_from_copy_slice_val (hr0.trans (congrArg Result.ok hr0_ok))
      have h2 := (slice_index_range_val hs0).2.2
      simpa using h1.trans h2
    simp only [lift, bind_ok] at h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv' h
    obtain ⟨r2, hr2, h⟩ := bind_ok_inv' h
    obtain ⟨r3, hr3, h⟩ := bind_ok_inv' h
    obtain ⟨val1, hval1, h⟩ := try_branch_ok_inv h (fun _ => rfl)
    have hr2_ok : r2 = .Ok val1 := map_err_ok_inv' (hr3.trans (congrArg Result.ok hval1))
    have hval1_bytes : val1.val = (s.val.drop 8).take 40 := by
      have h1 := try_from_shared_slice_val (hr2.trans (congrArg Result.ok hr2_ok))
      have h2 := (slice_index_range_val hs1).2.2
      simpa using h1.trans h2
    obtain ⟨r4, hr4, h⟩ := bind_ok_inv' h
    obtain ⟨val2, hval2, h⟩ := try_branch_ok_inv h (fun _ => rfl)
    have hroot_bytes : V2.Sound.RO.Exchange.Strict.Run.encodeWords (digestOfArray val2) =
        V2.Refine.bytes ((s.val.drop 8).take 40) := by
      have h1 := decode_digest24_canonical_bytes (hr4.trans (congrArg Result.ok hval2))
      rwa [hval1_bytes] at h1
    obtain ⟨r5, hr5, h⟩ := bind_ok_inv' h
    obtain ⟨val3, hval3, h⟩ := try_branch_ok_inv h (fun _ => rfl)
    have hfr_ok : AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier s = .ok (.Ok val3) :=
      hr5.trans (congrArg Result.ok hval3)
    obtain ⟨r6, hr6, h⟩ := bind_ok_inv' h
    obtain ⟨u, hu, h⟩ := try_branch_ok_inv h (fun _ => rfl)
    have htree_eq : tree = { next_leaf_index := core.num.U64.from_le_bytes val
                             root := val2
                             frontier := val3 } :=
      (core.result.Result.Ok.inj (Result.ok_injective h)).symm
    subst htree_eq
    have hvalid : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.validate
        { next_leaf_index := core.num.U64.from_le_bytes val
          root := val2
          frontier := val3 } =
        .ok (.Ok ()) := by
      cases u; exact hr6.trans (congrArg Result.ok hu)
    refine ⟨hslen, hvalid, ?_⟩
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.decode_frontier at hfr_ok
    obtain ⟨⟨fr1, l⟩, hfrloop, hfr_ok⟩ := bind_ok_inv' hfr_ok
    change (if (l != AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24) = true then
      Result.ok (core.result.Result.Err ()) else Result.ok (core.result.Result.Ok fr1)) =
      Result.ok (core.result.Result.Ok val3) at hfr_ok
    by_cases hl20 : l ≠ AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    · have hne' : (l != AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24) = true :=
        bne_iff_ne.mpr hl20
      rw [hne'] at hfr_ok; exact False.elim (ok_err_ne_ok' hfr_ok)
    · push Not at hl20
      have hne' : (l != AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24) = false := by
        simp [hl20]
      rw [hne'] at hfr_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hfr_ok
      have hfr1_eq : fr1 = val3 := core.result.Result.Ok.inj (Result.ok_injective hfr_ok)
      subst fr1
      have hl_eq : l = 20#usize := by
        simpa [AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24] using hl20
      subst hl_eq
      have hfl := decode_frontier_loop_spec s hslen 20 0#usize _ val3 rfl
        (fun _ hj => by change _ < 0 at hj; omega) hfrloop
      have hfr_all : (List.ofFn (fun j : Fin 20 =>
          V2.Sound.RO.Exchange.Strict.Run.encodeWords (frontierOfArray val3 j.val))).flatten =
          V2.Refine.bytes (s.val.drop 48) := by
        have hpref : ∀ (k : ℕ), k ≤ 20 →
            (List.ofFn (fun j : Fin k =>
              V2.Sound.RO.Exchange.Strict.Run.encodeWords (frontierOfArray val3 j.val))).flatten =
            V2.Refine.bytes ((s.val.drop 48).take (40 * k)) := by
          intro k
          induction k with
          | zero => intro _; simp [V2.Refine.bytes]
          | succ k ih =>
            intro hk
            rw [list_ofFn_succ_flatten]
            have hih := ih (by omega)
            have hstep := hfl k (by omega)
            have hsplit := list_take_drop_split (s.val.drop 48) (40 * k) (40 * (k + 1)) (by omega)
            rw [show 40 * (k + 1) - 40 * k = 40 by omega, List.drop_drop] at hsplit
            rw [hsplit, V2.Refine.bytes, List.map_append]
            exact congrArg₂ (· ++ ·) hih hstep
        have h20 := hpref 20 (le_refl 20)
        have htake : (s.val.drop 48).take 800 = s.val.drop 48 :=
          List.take_of_length_le (by simp [hslen])
        rwa [htake] at h20
      unfold V2.Sound.RO.Exchange.Strict.Run.state
      rw [encodeWords_frontier_eq, u64_eq_u64_from_le_bytes, hval_bytes, hroot_bytes, hfr_all]
      have hconcat : s.val = s.val.take 8 ++ (s.val.drop 8).take 40 ++ s.val.drop 48 := by
        have h1 := list_take_drop_split s.val 8 48 (by omega)
        rw [show 48 - 8 = 40 by omega] at h1
        rw [← h1, List.take_append_drop]
      conv_rhs => rw [hconcat]
      simp [V2.Refine.bytes, List.map_append, List.append_assoc]

private theorem paymentPublic24_decode_bytes {s : Slice U8}
    {pub : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24}
    (hdec : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.decode s =
      .ok (.Ok pub.payment))
    (hval : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate pub.payment =
      .ok (.Ok ())) :
    s.val.length = 316 ∧
    V2.Sound.RO.Exchange.Strict.Run.payment (payOfPub pub) (envOfPub pub) =
      V2.Refine.bytes s.val := by
  have hcanAll := (paymentValid_of_validate hval).2
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.decode at hdec
  dsimp only at hdec
  by_cases hlen : Slice.len s ≠ AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES
  · have hne : (Slice.len s !=
        AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES) = true :=
      bne_iff_ne.mpr hlen
    rw [hne] at hdec; exact False.elim (ok_err_ne_ok' hdec)
  · push Not at hlen
    have hslen : s.val.length = 316 := by
      have := congrArg UScalar.val hlen
      simpa [Slice.len, Slice.length,
        AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES] using this
    have hne : (Slice.len s !=
        AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES) = false := by
      simp [hlen]
    rw [hne] at hdec; simp only [Bool.false_eq_true, ↓reduceIte] at hdec
    obtain ⟨sTail, hsTail, hdec⟩ := bind_ok_inv' hdec
    obtain ⟨bTail, hbTail, hdec⟩ := bind_ok_inv' hdec
    cases bTail with
    | true => exact False.elim (ok_err_ne_ok' hdec)
    | false =>
      have htail_val : (s.val.drop 312).take 4 = [0#u8, 0#u8, 0#u8, 0#u8] := by
        have h1 := slice_ne_array_u8_false_val sTail _ hbTail
        have h2 := (slice_index_range_val hsTail).2.2
        simpa [Array.repeat] using h2.symm.trans h1
      obtain ⟨s1, hs1, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r, hr, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r1, hr1, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨poolArr, hpoolTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hpool_val : poolArr.val = (s.val.drop 8).take 32 := by
        have h1 := try_from_copy_slice_val (hr.trans (congrArg Result.ok
          (map_err_ok_inv' (hr1.trans (congrArg Result.ok hpoolTry)))))
        simpa using h1.trans (slice_index_range_val hs1).2.2
      obtain ⟨s2, hs2, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r2, hr2, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r3, hr3, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨domArr, hdomTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hdom_val : domArr.val = (s.val.drop 40).take 32 := by
        have h1 := try_from_copy_slice_val (hr2.trans (congrArg Result.ok
          (map_err_ok_inv' (hr3.trans (congrArg Result.ok hdomTry)))))
        simpa using h1.trans (slice_index_range_val hs2).2.2
      obtain ⟨s3, hs3, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r4, hr4, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r5, hr5, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨seqArr, hseqTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hseq_val : seqArr.val = (s.val.drop 72).take 8 := by
        have h1 := try_from_copy_slice_val (hr4.trans (congrArg Result.ok
          (map_err_ok_inv' (hr5.trans (congrArg Result.ok hseqTry)))))
        simpa using h1.trans (slice_index_range_val hs3).2.2
      simp only [lift, bind_ok] at hdec
      obtain ⟨s4, hs4, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r6, hr6, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r7, hr7, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨assetArr, hassetTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hasset_val : assetArr.val = (s.val.drop 80).take 4 := by
        have h1 := try_from_copy_slice_val (hr6.trans (congrArg Result.ok
          (map_err_ok_inv' (hr7.trans (congrArg Result.ok hassetTry)))))
        simpa using h1.trans (slice_index_range_val hs4).2.2
      dsimp only at hdec
      have hassetLt : ¬ core.num.U32.from_le_bytes assetArr ≥ AspisV2.aspis_core.field.P := by
        intro hge
        rw [ite_eq_left hge] at hdec
        exact ok_err_ne_ok' hdec
      rw [ite_eq_right hassetLt] at hdec
      obtain ⟨s5, hs5, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r8, hr8, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r9, hr9, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨ancRaw, hancTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hanc_raw : ancRaw.val = (s.val.drop 84).take 40 := by
        have h1 := try_from_shared_slice_val (hr8.trans (congrArg Result.ok
          (map_err_ok_inv' (hr9.trans (congrArg Result.ok hancTry)))))
        simpa using h1.trans (slice_index_range_val hs5).2.2
      obtain ⟨r10, hr10, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨ancDig, hancDig, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hanc_bytes : V2.Sound.RO.Exchange.Strict.Run.encodeWords (digestOfArray ancDig) =
          V2.Refine.bytes ((s.val.drop 84).take 40) := by
        have h1 := decode_digest24_canonical_bytes (hr10.trans (congrArg Result.ok hancDig))
        rwa [hanc_raw] at h1
      obtain ⟨s6, hs6, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r11, hr11, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r12, hr12, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨nfRaw, hnfTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hnf_raw : nfRaw.val = (s.val.drop 124).take 40 := by
        have h1 := try_from_shared_slice_val (hr11.trans (congrArg Result.ok
          (map_err_ok_inv' (hr12.trans (congrArg Result.ok hnfTry)))))
        simpa using h1.trans (slice_index_range_val hs6).2.2
      obtain ⟨r13, hr13, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨nfDig, hnfDig, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hnf_bytes : V2.Sound.RO.Exchange.Strict.Run.encodeWords (digestOfArray nfDig) =
          V2.Refine.bytes ((s.val.drop 124).take 40) := by
        have h1 := decode_digest24_canonical_bytes (hr13.trans (congrArg Result.ok hnfDig))
        rwa [hnf_raw] at h1
      obtain ⟨s7, hs7, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r14, hr14, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r15, hr15, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨chgRaw, hchgTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hchg_raw : chgRaw.val = (s.val.drop 204).take 40 := by
        have h1 := try_from_shared_slice_val (hr14.trans (congrArg Result.ok
          (map_err_ok_inv' (hr15.trans (congrArg Result.ok hchgTry)))))
        simpa using h1.trans (slice_index_range_val hs7).2.2
      obtain ⟨r16, hr16, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨chgDig, hchgDig, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hchg_bytes : V2.Sound.RO.Exchange.Strict.Run.encodeWords (digestOfArray chgDig) =
          V2.Refine.bytes ((s.val.drop 204).take 40) := by
        have h1 := decode_digest24_canonical_bytes (hr16.trans (congrArg Result.ok hchgDig))
        rwa [hchg_raw] at h1
      obtain ⟨s8, hs8, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r17, hr17, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r18, hr18, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨feeArr, hfeeTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hfee_val : feeArr.val = (s.val.drop 244).take 4 := by
        have h1 := try_from_copy_slice_val (hr17.trans (congrArg Result.ok
          (map_err_ok_inv' (hr18.trans (congrArg Result.ok hfeeTry)))))
        simpa using h1.trans (slice_index_range_val hs8).2.2
      dsimp only at hdec
      obtain ⟨s9, hs9, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r19, hr19, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r20, hr20, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨payArr, hpayTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hpay_val : payArr.val = (s.val.drop 248).take 32 := by
        have h1 := try_from_copy_slice_val (hr19.trans (congrArg Result.ok
          (map_err_ok_inv' (hr20.trans (congrArg Result.ok hpayTry)))))
        simpa using h1.trans (slice_index_range_val hs9).2.2
      obtain ⟨s10, hs10, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r21, hr21, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨r22, hr22, hdec⟩ := bind_ok_inv' hdec
      obtain ⟨delArr, hdelTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
      have hdel_val : delArr.val = (s.val.drop 280).take 32 := by
        have h1 := try_from_copy_slice_val (hr21.trans (congrArg Result.ok
          (map_err_ok_inv' (hr22.trans (congrArg Result.ok hdelTry)))))
        simpa using h1.trans (slice_index_range_val hs10).2.2
      obtain ⟨sMag, hsMag, hdec⟩ := bind_ok_inv' hdec
      have hmag_slice : sMag.val = s.val.take 8 := by
        simpa using (slice_index_range_val hsMag).2.2
      obtain ⟨bPT, hbPT, hdec⟩ := bind_ok_inv' hdec
      have hzero4 : V2.Sound.RO.Exchange.le32 0 = V2.Refine.bytes [0#u8, 0#u8, 0#u8, 0#u8] := by
        decide
      cases bPT with
      | true =>
        have hmag_eq : s.val.take 8 =
            AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24.val := by
          have h1 : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 sMag
              AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 = .ok true := hbPT
          exact hmag_slice.symm.trans (slice_eq_array_u8_val sMag _ h1)
        obtain ⟨s11, hs11, hdec⟩ := bind_ok_inv' hdec
        obtain ⟨r23, hr23, hdec⟩ := bind_ok_inv' hdec
        obtain ⟨r24, hr24, hdec⟩ := bind_ok_inv' hdec
        obtain ⟨recRaw, hrecTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
        have hrec_raw : recRaw.val = (s.val.drop 164).take 40 := by
          have h1 := try_from_shared_slice_val (hr23.trans (congrArg Result.ok
            (map_err_ok_inv' (hr24.trans (congrArg Result.ok hrecTry)))))
          simpa using h1.trans (slice_index_range_val hs11).2.2
        obtain ⟨r25, hr25, hdec⟩ := bind_ok_inv' hdec
        obtain ⟨recDig, hrecDig, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
        dsimp only at hdec
        obtain ⟨_, _, hdec⟩ := bind_ok_inv' hdec
        obtain ⟨_, _, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
        have hrec_bytes : V2.Sound.RO.Exchange.Strict.Run.encodeWords (digestOfArray recDig) =
            V2.Refine.bytes ((s.val.drop 164).take 40) := by
          have h1 := decode_digest24_canonical_bytes (hr25.trans (congrArg Result.ok hrecDig))
          rwa [hrec_raw] at h1
        have hpay_eq := core.result.Result.Ok.inj (Result.ok_injective hdec)
        rw [← hpay_eq] at hcanAll
        obtain ⟨hassetCan, hfeeCan, _⟩ := hcanAll
        have hassetVal : (absM31 (core.num.U32.from_le_bytes assetArr)).val =
            (core.num.U32.from_le_bytes assetArr).val := by
          unfold absM31; exact ZMod.val_natCast_of_lt hassetCan
        have hfeeVal : (absM31 (core.num.U32.from_le_bytes feeArr)).val =
            (core.num.U32.from_le_bytes feeArr).val := by
          unfold absM31; exact ZMod.val_natCast_of_lt hfeeCan
        have hmag_bytes : ("ASP24PT1".toUTF8.data.toList : V2.Sound.RO.Exchange.Bytes) =
            V2.Refine.bytes AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24.val := by
          unfold AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 V2.Refine.bytes
          decide
        refine ⟨hslen, ?_⟩
        unfold V2.Sound.RO.Exchange.Strict.Run.payment
        simp only [payOfPub, envOfPub, ← hpay_eq, ↓reduceIte]
        rw [hmag_bytes, ← hmag_eq, addr_eq_bytes, hpool_val, addr_eq_bytes, hdom_val,
          u64_eq_u64_from_le_bytes, hseq_val, hassetVal, le32_eq_u32_from_le_bytes_arr, hasset_val,
          hanc_bytes, hnf_bytes, hrec_bytes, hchg_bytes, hfeeVal, le32_eq_u32_from_le_bytes_arr,
          hfee_val, addr_eq_bytes, hpay_val, addr_eq_bytes, hdel_val, hzero4, ← htail_val]
        have hpart : s.val =
            s.val.take 8 ++ (s.val.drop 8).take 32 ++ (s.val.drop 40).take 32 ++
            (s.val.drop 72).take 8 ++ (s.val.drop 80).take 4 ++ (s.val.drop 84).take 40 ++
            (s.val.drop 124).take 40 ++ (s.val.drop 164).take 40 ++ (s.val.drop 204).take 40 ++
            (s.val.drop 244).take 4 ++ (s.val.drop 248).take 32 ++ (s.val.drop 280).take 32 ++
            (s.val.drop 312).take 4 := by
          have h1 := list_take_drop_split s.val 8 40 (by omega)
          have h2 := list_take_drop_split s.val 40 72 (by omega)
          have h3 := list_take_drop_split s.val 72 80 (by omega)
          have h4 := list_take_drop_split s.val 80 84 (by omega)
          have h5 := list_take_drop_split s.val 84 124 (by omega)
          have h6 := list_take_drop_split s.val 124 164 (by omega)
          have h7 := list_take_drop_split s.val 164 204 (by omega)
          have h8 := list_take_drop_split s.val 204 244 (by omega)
          have h9 := list_take_drop_split s.val 244 248 (by omega)
          have h10 := list_take_drop_split s.val 248 280 (by omega)
          have h11 := list_take_drop_split s.val 280 312 (by omega)
          have h12 := list_take_drop_split s.val 312 316 (by omega)
          have h316 : s.val.take 316 = s.val := List.take_of_length_le (by omega)
          simp only [show 40 - 8 = 32 by omega, show 80 - 72 = 8 by omega,
            show 84 - 80 = 4 by omega, show 124 - 84 = 40 by omega] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
          conv_lhs => rw [← h316, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
        conv_rhs => rw [hpart]
        simp [V2.Refine.bytes, List.map_append, List.append_assoc]
      | false =>
        obtain ⟨bWD, hbWD, hdec⟩ := bind_ok_inv' hdec
        cases bWD with
        | false => exact False.elim (ok_err_ne_ok' hdec)
        | true =>
          have hmag_eq : s.val.take 8 =
              AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24.val := by
            have h1 : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 sMag
                AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 = .ok true := hbWD
            exact hmag_slice.symm.trans (slice_eq_array_u8_val sMag _ h1)
          obtain ⟨sRes, hsRes, hdec⟩ := bind_ok_inv' hdec
          obtain ⟨bRes, hbRes, hdec⟩ := bind_ok_inv' hdec
          cases bRes with
          | true => exact False.elim (ok_err_ne_ok' hdec)
          | false =>
            have hres_val : (s.val.drop 200).take 4 = [0#u8, 0#u8, 0#u8, 0#u8] := by
              have h1 := slice_ne_array_u8_false_val sRes _ hbRes
              have h2 := (slice_index_range_val hsRes).2.2
              simpa [Array.repeat] using h2.symm.trans h1
            obtain ⟨sAmt, hsAmt, hdec⟩ := bind_ok_inv' hdec
            obtain ⟨r23, hr23, hdec⟩ := bind_ok_inv' hdec
            obtain ⟨r24, hr24, hdec⟩ := bind_ok_inv' hdec
            obtain ⟨amtArr, hamtTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
            have hamt_val : amtArr.val = (s.val.drop 164).take 4 := by
              have h1 := try_from_copy_slice_val (hr23.trans (congrArg Result.ok
                (map_err_ok_inv' (hr24.trans (congrArg Result.ok hamtTry)))))
              simpa using h1.trans (slice_index_range_val hsAmt).2.2
            dsimp only at hdec
            obtain ⟨sDst, hsDst, hdec⟩ := bind_ok_inv' hdec
            obtain ⟨r25, hr25, hdec⟩ := bind_ok_inv' hdec
            obtain ⟨r26, hr26, hdec⟩ := bind_ok_inv' hdec
            obtain ⟨dstArr, hdstTry, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
            dsimp only at hdec
            obtain ⟨_, _, hdec⟩ := bind_ok_inv' hdec
            obtain ⟨_, _, hdec⟩ := try_branch_ok_inv hdec (fun _ => rfl)
            have hdst_val : dstArr.val = (s.val.drop 168).take 32 := by
              have h1 := try_from_copy_slice_val (hr25.trans (congrArg Result.ok
                (map_err_ok_inv' (hr26.trans (congrArg Result.ok hdstTry)))))
              simpa using h1.trans (slice_index_range_val hsDst).2.2
            have hpay_eq := core.result.Result.Ok.inj (Result.ok_injective hdec)
            rw [← hpay_eq] at hcanAll
            obtain ⟨hassetCan, hfeeCan, hamtCan, _⟩ := hcanAll
            have hassetVal : (absM31 (core.num.U32.from_le_bytes assetArr)).val =
                (core.num.U32.from_le_bytes assetArr).val := by
              unfold absM31; exact ZMod.val_natCast_of_lt hassetCan
            have hfeeVal : (absM31 (core.num.U32.from_le_bytes feeArr)).val =
                (core.num.U32.from_le_bytes feeArr).val := by
              unfold absM31; exact ZMod.val_natCast_of_lt hfeeCan
            have hamtVal : (absM31 (core.num.U32.from_le_bytes amtArr)).val =
                (core.num.U32.from_le_bytes amtArr).val := by
              unfold absM31; exact ZMod.val_natCast_of_lt hamtCan
            have hmag_bytes : ("ASP24WD1".toUTF8.data.toList : V2.Sound.RO.Exchange.Bytes) =
                V2.Refine.bytes AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24.val := by
              unfold AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 V2.Refine.bytes
              decide
            refine ⟨hslen, ?_⟩
            unfold V2.Sound.RO.Exchange.Strict.Run.payment
            simp only [payOfPub, envOfPub, ← hpay_eq, Bool.false_eq_true, ↓reduceIte]
            rw [hmag_bytes, ← hmag_eq, addr_eq_bytes, hpool_val, addr_eq_bytes, hdom_val,
              u64_eq_u64_from_le_bytes, hseq_val, hassetVal, le32_eq_u32_from_le_bytes_arr,
              hasset_val, hanc_bytes, hnf_bytes, hamtVal, le32_eq_u32_from_le_bytes_arr, hamt_val,
              addr_eq_bytes, hdst_val, hchg_bytes, hfeeVal,
              le32_eq_u32_from_le_bytes_arr, hfee_val, addr_eq_bytes, hpay_val, addr_eq_bytes,
              hdel_val, hzero4]
            have hpart : s.val =
                s.val.take 8 ++ (s.val.drop 8).take 32 ++ (s.val.drop 40).take 32 ++
                (s.val.drop 72).take 8 ++ (s.val.drop 80).take 4 ++ (s.val.drop 84).take 40 ++
                (s.val.drop 124).take 40 ++ (s.val.drop 164).take 4 ++ (s.val.drop 168).take 32 ++
                (s.val.drop 200).take 4 ++ (s.val.drop 204).take 40 ++
                (s.val.drop 244).take 4 ++ (s.val.drop 248).take 32 ++ (s.val.drop 280).take 32 ++
                (s.val.drop 312).take 4 := by
              have h1 := list_take_drop_split s.val 8 40 (by omega)
              have h2 := list_take_drop_split s.val 40 72 (by omega)
              have h3 := list_take_drop_split s.val 72 80 (by omega)
              have h4 := list_take_drop_split s.val 80 84 (by omega)
              have h5 := list_take_drop_split s.val 84 124 (by omega)
              have h6 := list_take_drop_split s.val 124 164 (by omega)
              have h7a := list_take_drop_split s.val 164 168 (by omega)
              have h7b := list_take_drop_split s.val 168 200 (by omega)
              have h7c := list_take_drop_split s.val 200 204 (by omega)
              have h8 := list_take_drop_split s.val 204 244 (by omega)
              have h9 := list_take_drop_split s.val 244 248 (by omega)
              have h10 := list_take_drop_split s.val 248 280 (by omega)
              have h11 := list_take_drop_split s.val 280 312 (by omega)
              have h12 := list_take_drop_split s.val 312 316 (by omega)
              have h316 : s.val.take 316 = s.val := List.take_of_length_le (by omega)
              simp only [show 40 - 8 = 32 by omega, show 80 - 72 = 8 by omega,
                show 84 - 80 = 4 by omega, show 124 - 84 = 40 by omega] at h1 h2 h3 h4 h5 h6 h7a h7b h7c h8 h9 h10 h11 h12
              conv_lhs => rw [← h316, h12, h11, h10, h9, h8, h7c, h7b, h7a, h6, h5, h4, h3, h2, h1]
            conv_rhs => rw [hpart, hres_val, htail_val]
            simp [V2.Refine.bytes, List.map_append, List.append_assoc]

/-! ## 6. Adapter Extraction (`check_checkpoint_w24`, `build_stmt_boxed_w24`, `decode_and_validate_inputs_w24`) -/

private theorem check_checkpoint_w24_seq_eq
    {poolKey masterKey : solana_pubkey.Pubkey}
    {req : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {dom : Array U8 32#usize} {ckAcct : AspisV2.solana_account_info.AccountInfo}
    (h : AspisV2.r1_pool_adapter_w24.check_checkpoint_w24 poolKey req masterKey dom ckAcct =
      .ok (.Ok ())) :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_sequence req.payment =
      .ok req.checkpoint_sequence := by
  unfold AspisV2.r1_pool_adapter_w24.check_checkpoint_w24 at h
  obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok_inv' h
  cases r with
  | Err _ => exact False.elim (ok_err_ne_ok' h)
  | Ok v =>
    obtain ⟨s, _, h⟩ := bind_ok_inv' h
    obtain ⟨r1, _, h⟩ := bind_ok_inv' h
    obtain ⟨r2, _, h⟩ := bind_ok_inv' h
    obtain ⟨val, _, h⟩ := try_branch_ok_inv h (fun _ => rfl)
    obtain ⟨s1, _, h⟩ := bind_ok_inv' h
    simp only [lift, bind_ok] at h
    obtain ⟨r3, _, h⟩ := bind_ok_inv' h
    obtain ⟨r4, _, h⟩ := bind_ok_inv' h
    obtain ⟨val1, _, h⟩ := try_branch_ok_inv h (fun _ => rfl)
    obtain ⟨a1, _, h⟩ := bind_ok_inv' h
    obtain ⟨b, _, h⟩ := bind_ok_inv' h
    cases b with
    | true => exact False.elim (ok_err_ne_ok' h)
    | false =>
      obtain ⟨b1, _, h⟩ := bind_ok_inv' h
      cases b1 with
      | true => exact False.elim (ok_err_ne_ok' h)
      | false =>
        by_cases hs1 : val.sequence ≠ req.checkpoint_sequence
        · have hne : (val.sequence != req.checkpoint_sequence) = true := bne_iff_ne.mpr hs1
          rw [hne] at h; exact False.elim (ok_err_ne_ok' h)
        · push Not at hs1
          have hne : (val.sequence != req.checkpoint_sequence) = false := by simp [hs1]
          rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨i, hi, h⟩ := bind_ok_inv' h
          by_cases hs2 : val.sequence ≠ i
          · have hne2 : (val.sequence != i) = true := bne_iff_ne.mpr hs2
            rw [hne2] at h; exact False.elim (ok_err_ne_ok' h)
          · push Not at hs2
            rw [← hs2, hs1] at hi
            exact hi

private theorem build_stmt_boxed_w24_decodes
    {poolKey masterKey : solana_pubkey.Pubkey}
    {req : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {dom : Array U8 32#usize} {laneAcct : AspisV2.solana_account_info.AccountInfo}
    {sLane sBuf liveTree afterBytes : Slice U8}
    {stmt : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24}
    {liveSeq : U64}
    (hBuild : AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24 poolKey req masterKey dom
      laneAcct sLane sBuf = .ok (.Ok (stmt, liveSeq)))
    (hLive : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      sLane { start := AspisV2.aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES } =
      .ok liveTree)
    (hAfter : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      sBuf { «end» := 848#usize } = .ok afterBytes) :
    stmt.payment = req.payment ∧
    stmt.transition.output_lane = req.output_lane ∧
    stmt.transition.checkpoint_sequence = req.checkpoint_sequence ∧
    AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode liveTree =
      .ok (.Ok { next_leaf_index := stmt.transition.live_snapshot.next_pair_index
                 root := stmt.transition.live_snapshot.current_root
                 frontier := stmt.transition.live_snapshot.frontier }) ∧
    AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode afterBytes =
      .ok (.Ok { next_leaf_index := stmt.transition.candidate_afterstate.next_pair_index
                 root := stmt.transition.candidate_afterstate.next_root
                 frontier := stmt.transition.candidate_afterstate.next_frontier }) := by
  have htsVal := tree_state_24_bytes_eq
  unfold AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24 at hBuild
  obtain ⟨r, hr, hBuild⟩ := bind_ok_inv' hBuild
  obtain ⟨val, hval, hBuild⟩ := try_branch_ok_inv hBuild (fun _ => rfl)
  have hLaneOk : AspisV2.r1_pool_adapter_w24.decode_lane_boxed_w24 poolKey masterKey
      req.output_lane laneAcct sLane = .ok (.Ok val) :=
    hr.trans (congrArg Result.ok hval)
  obtain ⟨r1, hr1, hBuild⟩ := bind_ok_inv' hBuild
  obtain ⟨val1, hval1, hBuild⟩ := try_branch_ok_inv hBuild (fun _ => rfl)
  have hAfterOk : AspisV2.r1_pool_adapter_w24.decode_afterstate_boxed_w24 sBuf = .ok (.Ok val1) :=
    hr1.trans (congrArg Result.ok hval1)
  obtain ⟨cap, _, hBuild⟩ := bind_ok_inv' hBuild
  by_cases hge : val.tree.next_leaf_index ≥ cap
  · rw [ite_eq_left hge] at hBuild; exact False.elim (ok_err_ne_ok' hBuild)
  · rw [ite_eq_right hge] at hBuild
    simp only [lift, bind_ok] at hBuild
    obtain ⟨b, _, hBuild⟩ := bind_ok_inv' hBuild
    cases b with
    | true => exact False.elim (ok_err_ne_ok' hBuild)
    | false =>
      obtain ⟨a, _, hBuild⟩ := bind_ok_inv' hBuild
      have hpair := core.result.Result.Ok.inj (Result.ok_injective hBuild)
      have hstmt_eq := (Prod.mk.inj hpair).1
      have hTreeLive : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode
          liveTree = .ok (.Ok val.tree) := by
        unfold AspisV2.r1_pool_adapter_w24.decode_lane_boxed_w24 at hLaneOk
        obtain ⟨rl, hrl, hLaneOk⟩ := bind_ok_inv' hLaneOk
        obtain ⟨rl1, hrl1, hLaneOk⟩ := bind_ok_inv' hLaneOk
        obtain ⟨valL, hvalL, hLaneOk⟩ := try_branch_ok_inv hLaneOk (fun _ => rfl)
        have hDecL : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode sLane =
            .ok (.Ok valL) :=
          hrl.trans (congrArg Result.ok (map_err_ok_inv' (hrl1.trans (congrArg Result.ok hvalL))))
        obtain ⟨_, _, hLaneOk⟩ := bind_ok_inv' hLaneOk
        simp only [lift, bind_ok] at hLaneOk
        obtain ⟨_, _, hLaneOk⟩ := bind_ok_inv' hLaneOk
        obtain ⟨_, _, hLaneOk⟩ := bind_ok_inv' hLaneOk
        obtain ⟨_, _, hLaneOk⟩ := try_branch_ok_inv hLaneOk (fun _ => rfl)
        obtain ⟨_, _, hLaneOk⟩ := bind_ok_inv' hLaneOk
        obtain ⟨b0, _, hLaneOk⟩ := bind_ok_inv' hLaneOk
        cases b0 with
        | true => exact False.elim (ok_err_ne_ok' hLaneOk)
        | false =>
          by_cases hli : valL.lane_id ≠ req.output_lane
          · have hne : (valL.lane_id != req.output_lane) = true := bne_iff_ne.mpr hli
            rw [hne] at hLaneOk; exact False.elim (ok_err_ne_ok' hLaneOk)
          · push Not at hli
            have hne : (valL.lane_id != req.output_lane) = false := by simp [hli]
            rw [hne] at hLaneOk; simp only [Bool.false_eq_true, ↓reduceIte] at hLaneOk
            obtain ⟨b1, _, hLaneOk⟩ := bind_ok_inv' hLaneOk
            cases b1 with
            | true => exact False.elim (ok_err_ne_ok' hLaneOk)
            | false =>
              have hvalEq : valL = val := core.result.Result.Ok.inj (Result.ok_injective hLaneOk)
              subst hvalEq
              unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode at hDecL
              obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
              split at hDecL
              · exact False.elim (ok_err_ne_ok' hDecL)
              · obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
                obtain ⟨b2, _, hDecL⟩ := bind_ok_inv' hDecL
                cases b2 with
                | true => exact False.elim (ok_err_ne_ok' hDecL)
                | false =>
                  obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
                  split at hDecL
                  · exact False.elim (ok_err_ne_ok' hDecL)
                  · obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
                    obtain ⟨b3, _, hDecL⟩ := bind_ok_inv' hDecL
                    cases b3 with
                    | true => exact False.elim (ok_err_ne_ok' hDecL)
                    | false =>
                      obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
                      obtain ⟨b4, _, hDecL⟩ := bind_ok_inv' hDecL
                      cases b4 with
                      | true => exact False.elim (ok_err_ne_ok' hDecL)
                      | false =>
                        obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
                        obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
                        simp only [lift, bind_ok] at hDecL
                        split at hDecL
                        · exact False.elim (ok_err_ne_ok' hDecL)
                        · obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
                          obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
                          obtain ⟨_, _, hDecL⟩ := bind_ok_inv' hDecL
                          obtain ⟨_, _, hDecL⟩ := try_branch_ok_inv hDecL (fun _ => rfl)
                          obtain ⟨b5, _, hDecL⟩ := bind_ok_inv' hDecL
                          cases b5 with
                          | true => exact False.elim (ok_err_ne_ok' hDecL)
                          | false =>
                            obtain ⟨s4, hs4, hDecL⟩ := bind_ok_inv' hDecL
                            have hs4_eq : s4 = liveTree := Result.ok_injective (hs4.symm.trans hLive)
                            subst hs4_eq
                            obtain ⟨rt, hrt, hDecL⟩ := bind_ok_inv' hDecL
                            obtain ⟨tr, htr, hDecL⟩ := try_branch_ok_inv hDecL (fun _ => rfl)
                            have hEqL := core.result.Result.Ok.inj (Result.ok_injective hDecL)
                            rw [← hEqL]
                            exact hrt.trans (congrArg Result.ok htr)
      have hTreeAfter : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode
          afterBytes = .ok (.Ok { next_leaf_index := val1.next_pair_index
                                  root := val1.next_root
                                  frontier := val1.next_frontier }) := by
        unfold AspisV2.r1_pool_adapter_w24.decode_afterstate_boxed_w24 at hAfterOk
        obtain ⟨i1, hi1, hAfterOk⟩ := bind_ok_inv' hAfterOk
        have hi1_eq : i1 = 848#usize := Result.ok_injective (hi1.symm.trans htsVal)
        subst hi1_eq
        obtain ⟨_, _, hAfterOk⟩ := bind_ok_inv' hAfterOk
        simp only [lift, bind_ok] at hAfterOk
        split at hAfterOk
        · exact False.elim (ok_err_ne_ok' hAfterOk)
        · obtain ⟨_, _, hAfterOk⟩ := bind_ok_inv' hAfterOk
          obtain ⟨_, _, hAfterOk⟩ := bind_ok_inv' hAfterOk
          split at hAfterOk
          · exact False.elim (ok_err_ne_ok' hAfterOk)
          · obtain ⟨sa, hsa, hAfterOk⟩ := bind_ok_inv' hAfterOk
            have hsa_eq : sa = afterBytes := Result.ok_injective (hsa.symm.trans hAfter)
            subst sa
            obtain ⟨ra, hra, hAfterOk⟩ := bind_ok_inv' hAfterOk
            obtain ⟨ra1, hra1, hAfterOk⟩ := bind_ok_inv' hAfterOk
            obtain ⟨vala, hvala, hAfterOk⟩ := try_branch_ok_inv hAfterOk (fun _ => rfl)
            have hEqA := core.result.Result.Ok.inj (Result.ok_injective hAfterOk)
            subst hEqA
            have hDecA : AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode
                afterBytes = .ok (.Ok vala) :=
              hra.trans (congrArg Result.ok (map_err_ok_inv' (hra1.trans (congrArg Result.ok hvala))))
            unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.decode at hDecA
            obtain ⟨rt, hrt, hDecA⟩ := bind_ok_inv' hDecA
            obtain ⟨tr, htr, hDecA⟩ := try_branch_ok_inv hDecA (fun _ => rfl)
            have hEqV := core.result.Result.Ok.inj (Result.ok_injective hDecA)
            rw [← hEqV]
            exact hrt.trans (congrArg Result.ok htr)
      rw [← hstmt_eq]
      exact ⟨rfl, rfl, rfl, hTreeLive, hTreeAfter⟩

private theorem terminal_request_decode_payment_slice
    {data paySlice : Slice U8}
    {req : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    (hDec : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode data =
      .ok (.Ok req))
    (hPay : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
      { start := 113#usize,
        «end» := Usize.wrapping_add 113#usize
          AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES } =
      .ok paySlice) :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.decode paySlice =
      .ok (.Ok req.payment) := by
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode at hDec
  obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
  split at hDec
  · exact False.elim (ok_err_ne_ok' hDec)
  · obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨b, _, hDec⟩ := bind_ok_inv' hDec
    cases b with
    | true => exact False.elim (ok_err_ne_ok' hDec)
    | false =>
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨_, _, hDec⟩ := try_branch_ok_inv hDec (fun _ => rfl)
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨_, _, hDec⟩ := try_branch_ok_inv hDec (fun _ => rfl)
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨_, _, hDec⟩ := try_branch_ok_inv hDec (fun _ => rfl)
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      simp only [lift, bind_ok] at hDec
      split at hDec
      · exact False.elim (ok_err_ne_ok' hDec)
      · obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
        obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
        obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
        obtain ⟨_, _, hDec⟩ := try_branch_ok_inv hDec (fun _ => rfl)
        dsimp only at hDec
        obtain ⟨s5, hs5, hDec⟩ := bind_ok_inv' hDec
        have hs5_eq : s5 = paySlice := Result.ok_injective (hs5.symm.trans hPay)
        subst hs5_eq
        obtain ⟨r8, hr8, hDec⟩ := bind_ok_inv' hDec
        obtain ⟨val4, hval4, hDec⟩ := try_branch_ok_inv hDec (fun _ => rfl)
        have hreq := core.result.Result.Ok.inj (Result.ok_injective hDec)
        rw [← hreq]
        exact hr8.trans (congrArg Result.ok hval4)

private theorem pool_verifier_request_output_lane_eq {bytes : Slice U8}
    {reqP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {reqV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    (hP : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode bytes =
      .ok (.Ok reqP))
    (hV : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode bytes =
      .ok (.Ok reqV)) :
    reqP.output_lane = reqV.output_lane := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode at hP
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode at hV
  obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
  split at hP
  · exact False.elim (ok_err_ne_ok' hP)
  · split at hV
    · exact False.elim (ok_err_ne_ok' hV)
    · obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
      obtain ⟨bP, _, hP⟩ := bind_ok_inv' hP; obtain ⟨bV, _, hV⟩ := bind_ok_inv' hV
      cases bP with
      | true => exact False.elim (ok_err_ne_ok' hP)
      | false =>
        cases bV with
        | true => exact False.elim (ok_err_ne_ok' hV)
        | false =>
          obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
          obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
          obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
          obtain ⟨_, _, hP⟩ := try_branch_ok_inv hP (fun _ => rfl)
          obtain ⟨_, _, hV⟩ := try_branch_ok_inv hV (fun _ => rfl)
          obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
          obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
          obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
          obtain ⟨_, _, hP⟩ := try_branch_ok_inv hP (fun _ => rfl)
          obtain ⟨_, _, hV⟩ := try_branch_ok_inv hV (fun _ => rfl)
          obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
          obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
          obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
          obtain ⟨_, _, hP⟩ := try_branch_ok_inv hP (fun _ => rfl)
          obtain ⟨_, _, hV⟩ := try_branch_ok_inv hV (fun _ => rfl)
          obtain ⟨olP, holP, hP⟩ := bind_ok_inv' hP
          obtain ⟨olV, holV, hV⟩ := bind_ok_inv' hV
          have hol : olP = olV := Result.ok_injective (holP.symm.trans holV)
          simp only [lift, bind_ok] at hP hV
          split at hP
          · exact False.elim (ok_err_ne_ok' hP)
          · split at hV
            · exact False.elim (ok_err_ne_ok' hV)
            · obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
              obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
              obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
              obtain ⟨_, _, hP⟩ := try_branch_ok_inv hP (fun _ => rfl)
              obtain ⟨_, _, hV⟩ := try_branch_ok_inv hV (fun _ => rfl)
              dsimp only at hP hV
              obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
              obtain ⟨_, _, hP⟩ := bind_ok_inv' hP; obtain ⟨_, _, hV⟩ := bind_ok_inv' hV
              obtain ⟨_, _, hP⟩ := try_branch_ok_inv hP (fun _ => rfl)
              obtain ⟨_, _, hV⟩ := try_branch_ok_inv hV (fun _ => rfl)
              have hreqP := core.result.Result.Ok.inj (Result.ok_injective hP)
              have hreqV := core.result.Result.Ok.inj (Result.ok_injective hV)
              rw [← hreqP, ← hreqV]
              exact hol

private theorem decode_and_validate_inputs_w24_output_lane_eq
    {p : PK} {a : Slice AspisV2Pool.solana_account_info.AccountInfo}
    {req : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {master lane}
    (hDec : AspisV2Pool.pair_forest_w24.decode_and_validate_inputs_w24 p a req =
      .ok (.Ok (master, lane))) :
    ∃ nf,
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment =
        .ok nf ∧
      ∃ m0, nf.val[0]? = some m0 ∧ req.output_lane = (UScalar.cast .U8 m0) &&& 7#u8 := by
  unfold AspisV2Pool.pair_forest_w24.decode_and_validate_inputs_w24 at hDec
  dsimp only at hDec
  by_cases hlen : Slice.len a < 4#usize
  · rw [ite_eq_left hlen] at hDec
    exact False.elim (ok_err_ne_ok' hDec)
  · rw [ite_eq_right hlen] at hDec
    obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
    obtain ⟨b0, _, hDec⟩ := bind_ok_inv' hDec
    cases b0 with
    | true =>
      obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
      exact False.elim (ok_err_ne_ok' hDec)
    | false =>
      obtain ⟨nf, hnf, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨r0, hr0, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨r1, hr1, hDec⟩ := bind_ok_inv' hDec
      obtain ⟨expLane, hexpTry, hDec⟩ := try_branch_ok_inv hDec (fun _ => rfl)
      dsimp only at hDec
      have hLaneCalc : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.pair_forest_output_lane_24 nf =
          .ok (.Ok expLane) :=
        hr0.trans (congrArg Result.ok (map_err_ok_inv' (hr1.trans (congrArg Result.ok hexpTry))))
      by_cases hne : req.output_lane ≠ expLane
      · have hb : (req.output_lane != expLane) = true := bne_iff_ne.mpr hne
        rw [hb] at hDec
        obtain ⟨_, _, hDec⟩ := bind_ok_inv' hDec
        exact False.elim (ok_err_ne_ok' hDec)
      · push Not at hne
        unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.pair_forest_output_lane_24 at hLaneCalc
        obtain ⟨bc, _, hLaneCalc⟩ := bind_ok_inv' hLaneCalc
        cases bc with
        | false => exact False.elim (ok_err_ne_ok' hLaneCalc)
        | true =>
          obtain ⟨m0, hm0, hLaneCalc⟩ := bind_ok_inv' hLaneCalc
          simp only [lift, bind_ok] at hLaneCalc
          have hExpEq := core.result.Result.Ok.inj (Result.ok_injective hLaneCalc)
          have hm0_get : nf.val[0]? = some m0 := array_index_usize_eq_ok hm0
          exact ⟨nf, hnf, m0, hm0_get, hne.trans hExpEq.symm⟩

/-! ## 7. Headline Canonical Offer Theorem (`canonical_offer_of_acceptedOn`) and Uniqueness -/

/-- **Headline canonical-offer theorem (zero `replayOn`, zero `replayVisible`, unified
`V2-PIN-5` externals)**: for ANY settled spend `q` accepted by the Pool
(`AcceptedW24` with executed CPI `VerifiedAt c id accounts q.data vec`) whose verifier call
`c` is recorded on a consistent trace `z`, the constructive `offerOfCall c` automatically
satisfies ALL THREE conjuncts of `Experiment.matchesCall`:
1. `V2.Refine.Iff.CommonCaller c.pub (some c.slices) (payOfPub c.pub) (envOfPub c.pub)`,
2. `V2.Refine.bytes c.proof.val = (offerOfCall c).proof`,
3. `V2.Sound.IOP.Payment.validate (payOfPub c.pub) = some (payOfPub c.pub).toStatement`. -/
theorem canonical_offer_of_acceptedOn
    {p : PK} {q : Query} {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    {c : Call} {z : Trace}
    (hAcc : AcceptedW24 p q)
    (hInv : ∃ vec, AspisV2.r1_pool_adapter_w24.process_w24 id accounts q.data = .ok (.Ok vec) ∧
      alloc.vec.Vec.deref vec = q.ret ∧ VerifiedAt c id accounts q.data vec)
    (hCons : V2.Refine.Fwd8.TraceConsistent z)
    (hRec : c.recorded z) :
    V2.Refine.Iff.CommonCaller c.pub (some c.slices) (payOfPub c.pub) (envOfPub c.pub) ∧
    V2.Refine.bytes c.proof.val = (offerOfCall c).proof ∧
    V2.Sound.IOP.Payment.validate (payOfPub c.pub) = some (payOfPub c.pub).toStatement := by
  have htsVal := tree_state_24_bytes_eq
  have hStmtValid : StatementValid c.pub := statementValid_of_recorded hCons hRec
  rcases hAcc with ⟨_, _, _, reqP, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hDecP, hDecValP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hInv with ⟨vec, _, _, hver⟩
  rcases hver with ⟨_, a0, a1, a2, a3, a4, a5, a6, reqV, poolId, poolKey, clk, mh,
    v0, v3, b0, b3, sLane, sBuf, stmt, liveSeq, paySlice, payArr, treeBytes, proofBytes,
    liveTree, afterBytes, proofSlice,
    _, _, _, _, _, _, _, hDecV, _, _, _, _, _, _, hCkOk, _, _, _, _, hBuildOk,
    hPaySlice, hPayArrOk, hLiveTree, hTreeBytes, hAfterBytes, _, _, _, _, hcEq⟩
  have htbEq : treeBytes = 848#usize := Result.ok_injective (hTreeBytes.symm.trans htsVal)
  subst htbEq
  obtain ⟨hPayEq, hOutLaneEq, hCkSeqEq, hDecLive, hDecAfter⟩ :=
    build_stmt_boxed_w24_decodes hBuildOk hLiveTree hAfterBytes
  have hPayDecSlice := terminal_request_decode_payment_slice hDecV hPaySlice
  have hPayArrVal : payArr.val = paySlice.val := try_from_shared_slice_val hPayArrOk
  have hCkAnchor := check_checkpoint_w24_seq_eq hCkOk
  obtain ⟨hLiveLen, hLiveVal, hLiveBytes⟩ := incrementalMerkleTree24_decode_spec hDecLive
  obtain ⟨hAfterLen, hAfterVal, hAfterBytesEq⟩ := incrementalMerkleTree24_decode_spec hDecAfter
  obtain ⟨hLiveCan, _, hLiveFrontMatch⟩ := incrementalMerkleTree24_validate_spec hLiveVal
  obtain ⟨hAfterCan, hAfterRootMatch, hAfterFrontMatch⟩ := incrementalMerkleTree24_validate_spec hAfterVal
  rw [hcEq] at hStmtValid ⊢
  dsimp only [offerOfCall] at *
  obtain ⟨hPayVal, hPayMatch⟩ := paymentValid_of_validate hStmtValid.1
  have hTransVal : V2.Sound.IOP.Payment.transitionValid (payOfPub stmt) :=
    transitionValid_of_statementValid hStmtValid
  have hLiveCan' : V2.Sound.IOP.Payment.canonicalTree (payOfPub stmt).appendIndex
      (payOfPub stmt).current (payOfPub stmt).frontier := by
    cases hp : stmt.payment <;> simpa [payOfPub, hp] using hLiveCan
  have hAfterCan' : V2.Sound.IOP.Payment.canonicalTree (payOfPub stmt).next
      (payOfPub stmt).nextRoot (payOfPub stmt).after := by
    cases hp : stmt.payment <;> simpa [payOfPub, hp] using hAfterCan
  have hValidPublic : V2.Sound.IOP.Payment.validPublic (payOfPub stmt) :=
    ⟨hPayVal, hTransVal, hLiveCan', hAfterCan'⟩
  have hValidate : V2.Sound.IOP.Payment.validate (payOfPub stmt) =
      some (payOfPub stmt).toStatement :=
    (V2.Sound.IOP.Payment.validated (payOfPub stmt) (payOfPub stmt).toStatement).mpr
      ⟨hValidPublic, rfl⟩
  have hStmtMatch : StatementMatch stmt (payOfPub stmt).toStatement :=
    { payment_variant := by
        cases hp : stmt.payment with
        | PrivateTransfer p =>
          rw [hp] at hPayMatch
          obtain ⟨ha, hf, hanc, hnf, hrec, hchg⟩ := hPayMatch
          refine ⟨by simp [payOfPub, hp], ha, by simp [payOfPub, hp], hf, by simp [payOfPub, hp],
            by simpa [payOfPub, hp] using hanc, by simpa [payOfPub, hp] using hnf,
            by simpa [payOfPub, hp] using hrec, by simpa [payOfPub, hp] using hchg⟩
        | Withdrawal w =>
          rw [hp] at hPayMatch
          obtain ⟨ha, hf, ham, hanc, hnf, hchg⟩ := hPayMatch
          refine ⟨by simp [payOfPub, hp], ha, by simp [payOfPub, hp], hf, by simp [payOfPub, hp],
            ham, by simp [payOfPub, hp], by simpa [payOfPub, hp] using hanc,
            by simpa [payOfPub, hp] using hnf, by simpa [payOfPub, hp] using hchg⟩
      append_index := by cases hp : stmt.payment <;> simp [payOfPub, hp]
      next_root := by cases hp : stmt.payment <;> simpa [payOfPub, hp] using hAfterRootMatch
      frontier := by cases hp : stmt.payment <;> simpa [payOfPub, hp] using hLiveFrontMatch
      after := by cases hp : stmt.payment <;> simpa [payOfPub, hp] using hAfterFrontMatch }
  have hPaySliceDec : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.decode paySlice =
      .ok (.Ok stmt.payment) := by
    rwa [hPayEq]
  obtain ⟨_, hPayBytes⟩ := paymentPublic24_decode_bytes hPaySliceDec hStmtValid.1
  have hPayArrBytes : V2.Sound.RO.Exchange.Strict.Run.payment (payOfPub stmt) (envOfPub stmt) =
      V2.Refine.bytes (Array.to_slice payArr).val := by
    simpa [Array.val_to_slice, hPayArrVal] using hPayBytes
  have hSizes : SliceSizes ⟨Array.to_slice payArr, liveTree, afterBytes⟩ :=
    ⟨by rw [Array.val_to_slice, payArr.property]; rfl, hLiveLen, hAfterLen⟩
  have hOutLaneMatch :
      [((payOfPub stmt).nullifier 0).val.toUInt8 &&& 7] =
        V2.Refine.bytes [stmt.transition.output_lane] := by
    obtain ⟨nfP, hnfP, m0P, hm0P, hOutP⟩ := decode_and_validate_inputs_w24_output_lane_eq hDecValP
    have hOutPV := pool_verifier_request_output_lane_eq hDecP hDecV
    have hPayAgree := pool_verifier_request_payment_agree hDecP hDecV
    have hm0_eq : ((payOfPub stmt).nullifier 0).val = m0P.val := by
      cases hpP : reqP.payment with
      | PrivateTransfer pP =>
        rw [hpP] at hPayAgree hnfP
        cases hpV : reqV.payment with
        | PrivateTransfer pV =>
          rw [hpV] at hPayAgree
          have hnfP_eq : nfP = pP.nullifier := (Result.ok_injective hnfP).symm
          subst hnfP_eq
          have hnfArrEq : pP.nullifier = pV.nullifier := hPayAgree.2.2.2.1
          rw [hnfArrEq] at hm0P
          have hstP : stmt.payment = .PrivateTransfer pV := hPayEq.trans hpV
          rw [hstP] at hPayMatch
          obtain ⟨m0V, hm0V, hcanV, _⟩ := hPayMatch.2.2.2.1 0
          have hmEq : m0V = m0P := Option.some.inj (hm0V.symm.trans hm0P)
          subst hmEq
          simp only [payOfPub, hstP, digestOfArray, List.getD_eq_getElem?_getD, hm0V,
            Option.getD_some, absM31]
          exact ZMod.val_natCast_of_lt hcanV
        | Withdrawal wV => rw [hpV] at hPayAgree; exact False.elim hPayAgree
      | Withdrawal wP =>
        rw [hpP] at hPayAgree hnfP
        cases hpV : reqV.payment with
        | PrivateTransfer pV => rw [hpV] at hPayAgree; exact False.elim hPayAgree
        | Withdrawal wV =>
          rw [hpV] at hPayAgree
          have hnfP_eq : nfP = wP.nullifier := (Result.ok_injective hnfP).symm
          subst hnfP_eq
          have hnfArrEq : wP.nullifier = wV.nullifier := hPayAgree.2.2.2.2.1
          rw [hnfArrEq] at hm0P
          have hstP : stmt.payment = .Withdrawal wV := hPayEq.trans hpV
          rw [hstP] at hPayMatch
          obtain ⟨m0V, hm0V, hcanV, _⟩ := hPayMatch.2.2.2.2.1 0
          have hmEq : m0V = m0P := Option.some.inj (hm0V.symm.trans hm0P)
          subst hmEq
          simp only [payOfPub, hstP, digestOfArray, List.getD_eq_getElem?_getD, hm0V,
            Option.getD_some, absM31]
          exact ZMod.val_natCast_of_lt hcanV
    rw [hOutLaneEq, ← hOutPV, hOutP, hm0_eq]
    unfold V2.Refine.bytes V2.Refine.byte
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    apply UInt8.toNat_inj.mp
    have h1 : ((UScalar.cast .U8 m0P) &&& 7#u8).val = m0P.val % 256 &&& 7 := by
      have hbv : ((UScalar.cast .U8 m0P) &&& 7#u8).val =
          ((UScalar.cast .U8 m0P).bv &&& (7#u8).bv).toNat := rfl
      rw [hbv, BitVec.toNat_and]
      have hcast : (UScalar.cast .U8 m0P).val = m0P.val % 256 := by
        change (BitVec.ofNat 8 m0P.val).toNat = m0P.val % 256
        exact BitVec.toNat_ofNat m0P.val 8
      change (UScalar.cast .U8 m0P).val &&& 7 = _
      rw [hcast]
    have hlt : m0P.val % 256 &&& 7 < 256 := by
      have : m0P.val % 256 &&& 7 = (m0P.val % 256) % 8 := by
        rw [show (7 : ℕ) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hlhs : (m0P.val.toUInt8 &&& 7).toNat = m0P.val % 256 &&& 7 := by
      change ((BitVec.ofNat 8 m0P.val) &&& (BitVec.ofNat 8 7)).toNat = _
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [hlhs, V2.Refine.nat8, h1, Nat.mod_eq_of_lt hlt]
  have hCkSeqMatch : (envOfPub stmt).anchorSequence.val = stmt.transition.checkpoint_sequence.val := by
    rw [hCkSeqEq]
    cases hp : reqV.payment with
    | PrivateTransfer pV =>
      have hst : stmt.payment = .PrivateTransfer pV := hPayEq.trans hp
      rw [hp] at hCkAnchor
      have h := Result.ok_injective hCkAnchor
      simp [envOfPub, hst, h]
    | Withdrawal wV =>
      have hst : stmt.payment = .Withdrawal wV := hPayEq.trans hp
      rw [hp] at hCkAnchor
      have h := Result.ok_injective hCkAnchor
      simp [envOfPub, hst, h]
  have hIdBytes : ("ASF24V01".toUTF8.data.toList : V2.Sound.RO.Exchange.Bytes) =
      V2.Refine.bytes V2.Refine.identifier.val := by
    unfold V2.Refine.identifier V2.Refine.bytes; decide
  have hPubEq : V2.Sound.RO.Exchange.Strict.Run.publicBytes (payOfPub stmt) (envOfPub stmt) =
      V2.Refine.supplied stmt ⟨Array.to_slice payArr, liveTree, afterBytes⟩ := by
    unfold V2.Sound.RO.Exchange.Strict.Run.publicBytes V2.Refine.supplied V2.Refine.laneBytes
    have hSeqMatch : (payOfPub stmt).sequenceNumber = stmt.transition.live_snapshot.sequence.val := by
      cases hp : stmt.payment <;> simp [payOfPub, hp]
    have hLiveSt : V2.Sound.RO.Exchange.Strict.Run.state (payOfPub stmt).appendIndex
        (payOfPub stmt).current (payOfPub stmt).frontier = V2.Refine.bytes liveTree.val := by
      cases hp : stmt.payment <;> simpa [payOfPub, hp] using hLiveBytes
    have hAfterSt : V2.Sound.RO.Exchange.Strict.Run.state (payOfPub stmt).next
        (payOfPub stmt).nextRoot (payOfPub stmt).after = V2.Refine.bytes afterBytes.val := by
      cases hp : stmt.payment <;> simpa [payOfPub, hp] using hAfterBytesEq
    rw [hIdBytes, hPayArrBytes, hOutLaneMatch, hCkSeqMatch, u64_eq_to_le_bytes,
      hSeqMatch, u64_eq_to_le_bytes, hLiveSt, hAfterSt]
    simp [V2.Refine.bytes, List.map_append, List.append_assoc]
  exact ⟨⟨⟨hSizes, hPubEq⟩, hStmtValid, hStmtMatch⟩, rfl, hValidate⟩

/-- Any `(pay, env)` satisfying `CommonCaller c.pub (some c.slices) pay env` agrees with
`(payOfPub c.pub, envOfPub c.pub)` on `publicBytes` and `nullifier`. -/
theorem commonCaller_publicBytes_and_nullifier_eq
    {c : Call} {pay : V2.Sound.IOP.Payment.Public} {env : Envelope}
    (hCan : V2.Refine.Iff.CommonCaller c.pub (some c.slices) (payOfPub c.pub) (envOfPub c.pub))
    (hOther : V2.Refine.Iff.CommonCaller c.pub (some c.slices) pay env) :
    V2.Sound.RO.Exchange.Strict.Run.publicBytes pay env =
      V2.Sound.RO.Exchange.Strict.Run.publicBytes (payOfPub c.pub) (envOfPub c.pub) ∧
    pay.nullifier = (payOfPub c.pub).nullifier := by
  refine ⟨hOther.1.2.trans hCan.1.2.symm, ?_⟩
  have hm1 := hCan.2.2.payment_variant
  have hm2 := hOther.2.2.payment_variant
  cases hp : c.pub.payment with
  | PrivateTransfer p =>
    rw [hp] at hm1 hm2
    funext k
    obtain ⟨m1, hm1k, _, heq1⟩ := hm1.2.2.2.2.2.2.1 k
    obtain ⟨m2, hm2k, _, heq2⟩ := hm2.2.2.2.2.2.2.1 k
    have hm : m1 = m2 := Option.some.inj (hm1k.symm.trans hm2k)
    rw [← heq2, ← hm, heq1]
  | Withdrawal w =>
    rw [hp] at hm1 hm2
    funext k
    obtain ⟨m1, hm1k, _, heq1⟩ := hm1.2.2.2.2.2.2.2.2.1 k
    obtain ⟨m2, hm2k, _, heq2⟩ := hm2.2.2.2.2.2.2.2.2.1 k
    have hm : m1 = m2 := Option.some.inj (hm1k.symm.trans hm2k)
    rw [← heq2, ← hm, heq1]

/-- **Uniqueness of `Call` from its matched `Offer`**: any two accepted `VerifiedAt` calls
`c₁, c₂` matching the same `(a.pay, a.env, a.proof)` with `StatementValid` are literally
identical (`c₁ = c₂`), because `supplied c.pub c.slices` and `c.proof` uniquely determine
every byte of `c.slices`, `c.proof`, and every decoded field of `c.pub`. -/
theorem call_unique_of_matchesOffer
    {id₁ id₂ : PK} {acc₁ acc₂ : Slice AspisV2.solana_account_info.AccountInfo}
    {d₁ d₂ : V2.Funds10.Bytes} {v₁ v₂ : alloc.vec.Vec U8}
    {c₁ c₂ : Call} {a : Offer}
    (hv₁ : VerifiedAt c₁ id₁ acc₁ d₁ v₁)
    (hv₂ : VerifiedAt c₂ id₂ acc₂ d₂ v₂)
    (hm₁ : V2.Refine.Iff.CommonCaller c₁.pub (some c₁.slices) a.pay a.env ∧
      V2.Refine.bytes c₁.proof.val = a.proof)
    (hm₂ : V2.Refine.Iff.CommonCaller c₂.pub (some c₂.slices) a.pay a.env ∧
      V2.Refine.bytes c₂.proof.val = a.proof) :
    c₁ = c₂ := by
  have htsVal := tree_state_24_bytes_eq
  have hProof : c₁.proof = c₂.proof :=
    (Slice.eq_iff c₁.proof c₂.proof).mpr ((V2.Refine.equal_bytes _ _).mp (hm₁.2.trans hm₂.2.symm))
  have hSup : V2.Refine.supplied c₁.pub c₁.slices = V2.Refine.supplied c₂.pub c₂.slices :=
    hm₁.1.1.2.symm.trans hm₂.1.1.2
  have hs₁ := hm₁.1.1.1
  have hs₂ := hm₂.1.1.1
  unfold V2.Refine.supplied at hSup
  have hApp : ∀ {α : Type} {a₁ a₂ b₁ b₂ : List α},
      a₁ ++ b₁ = a₂ ++ b₂ → a₁.length = a₂.length → a₁ = a₂ ∧ b₁ = b₂ :=
    fun h hl => List.append_inj h hl
  simp only [List.append_assoc] at hSup
  have ⟨_, hSup1⟩ := hApp hSup rfl
  have ⟨hPayB, hSup2⟩ := hApp hSup1 (by simp [V2.Refine.bytes_length, hs₁.1, hs₂.1])
  have ⟨hLaneB, hSup3⟩ := hApp hSup2 (by simp [V2.Refine.bytes_length, V2.Refine.laneBytes])
  have ⟨hLiveB, hAfterB⟩ := hApp hSup3 (by simp [V2.Refine.bytes_length, hs₁.2.1, hs₂.2.1])
  have hPayVal : c₁.slices.pay_bytes.val = c₂.slices.pay_bytes.val :=
    (V2.Refine.equal_bytes _ _).mp hPayB
  have hLiveVal : c₁.slices.live_tree_bytes.val = c₂.slices.live_tree_bytes.val :=
    (V2.Refine.equal_bytes _ _).mp hLiveB
  have hAfterVal : c₁.slices.afterstate_bytes.val = c₂.slices.afterstate_bytes.val :=
    (V2.Refine.equal_bytes _ _).mp hAfterB
  have hLaneVal : V2.Refine.laneBytes c₁.pub = V2.Refine.laneBytes c₂.pub :=
    (V2.Refine.equal_bytes _ _).mp hLaneB
  have hSlices : c₁.slices = c₂.slices := by
    have e1 : c₁.slices.pay_bytes = c₂.slices.pay_bytes := (Slice.eq_iff _ _).mpr hPayVal
    have e2 : c₁.slices.live_tree_bytes = c₂.slices.live_tree_bytes := (Slice.eq_iff _ _).mpr hLiveVal
    have e3 : c₁.slices.afterstate_bytes = c₂.slices.afterstate_bytes := (Slice.eq_iff _ _).mpr hAfterVal
    rcases hs₁' : c₁.slices with ⟨p₁, l₁, a₁⟩
    rcases hs₂' : c₂.slices with ⟨p₂, l₂, a₂⟩
    rw [hs₁', hs₂'] at e1 e2 e3
    dsimp only at e1 e2 e3
    subst e1; subst e2; subst e3; rfl
  unfold V2.Refine.laneBytes at hLaneVal
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hLaneVal
  have hOutLane : c₁.pub.transition.output_lane = c₂.pub.transition.output_lane := hLaneVal.1
  have ⟨hCkBytes, hSeqBytes⟩ := hApp hLaneVal.2 (by
    rw [(core.num.U64.to_le_bytes _).property, (core.num.U64.to_le_bytes _).property])
  have hu64_inj : ∀ x y : U64,
      (core.num.U64.to_le_bytes x).val = (core.num.U64.to_le_bytes y).val → x = y := by
    intro x y hxy
    have h1 := u64_eq_to_le_bytes x
    have h2 := u64_eq_to_le_bytes y
    rw [hxy, ← h2] at h1
    apply UScalar.val_eq_imp
    have hx : x.val < 2 ^ 64 := x.hBounds
    have hy : y.val < 2 ^ 64 := y.hBounds
    unfold V2.Sound.RO.Exchange.Strict.Run.u64 V2.Sound.RO.Exchange.le32 at h1
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
    have hmod : ∀ n m : ℕ, n.toUInt8 = m.toUInt8 → n % 256 = m % 256 := fun n m he => by
      have := congrArg UInt8.toNat he; simpa [V2.Refine.nat8] using this
    have m0 := hmod _ _ h1.1
    have m1 := hmod _ _ h1.2.1
    have m2 := hmod _ _ h1.2.2.1
    have m3 := hmod _ _ h1.2.2.2.1
    have m4 := hmod _ _ h1.2.2.2.2.1
    have m5 := hmod _ _ h1.2.2.2.2.2.1
    have m6 := hmod _ _ h1.2.2.2.2.2.2.1
    have m7 := hmod _ _ h1.2.2.2.2.2.2.2.1
    omega
  have hCkSeq : c₁.pub.transition.checkpoint_sequence = c₂.pub.transition.checkpoint_sequence :=
    hu64_inj _ _ hCkBytes
  have hLiveSeq : c₁.pub.transition.live_snapshot.sequence =
      c₂.pub.transition.live_snapshot.sequence :=
    hu64_inj _ _ hSeqBytes
  have hDecodes : ∀ {id acc d v c}, VerifiedAt c id acc d v →
      AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.decode c.slices.pay_bytes =
        .ok (.Ok c.pub.payment) ∧
      AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode
        c.slices.live_tree_bytes = .ok (.Ok {
          next_leaf_index := c.pub.transition.live_snapshot.next_pair_index
          root := c.pub.transition.live_snapshot.current_root
          frontier := c.pub.transition.live_snapshot.frontier }) ∧
      AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.decode
        c.slices.afterstate_bytes = .ok (.Ok {
          next_leaf_index := c.pub.transition.candidate_afterstate.next_pair_index
          root := c.pub.transition.candidate_afterstate.next_root
          frontier := c.pub.transition.candidate_afterstate.next_frontier }) := by
    intro id acc d v c hv
    rcases hv with ⟨_, _, _, _, _, _, _, _, req, _, _, _, _,
      _, _, _, _, _, _, stmt, _, paySlice, payArr, treeBytes, _, liveTree, afterBytes, _,
      _, _, _, _, _, _, _, hDecV, _, _, _, _, _, _, _, _, _, _, _, hBuildOk,
      hPaySlice, hPayArrOk, hLiveTree, hTreeBytes, hAfterBytes, _, _, _, _, hcEq⟩
    have htbEq : treeBytes = 848#usize := Result.ok_injective (hTreeBytes.symm.trans htsVal)
    subst htbEq
    obtain ⟨hPayEq, _, _, hDecLive, hDecAfter⟩ :=
      build_stmt_boxed_w24_decodes hBuildOk hLiveTree hAfterBytes
    have hPayDecSlice := terminal_request_decode_payment_slice hDecV hPaySlice
    have hPayArrVal : (Array.to_slice payArr).val = paySlice.val := by
      rw [Array.val_to_slice]; exact try_from_shared_slice_val hPayArrOk
    have hSliceEq : Array.to_slice payArr = paySlice := (Slice.eq_iff _ _).mpr hPayArrVal
    rw [hcEq]
    refine ⟨?_, hDecLive, hDecAfter⟩
    rw [hSliceEq, hPayEq]
    exact hPayDecSlice
  obtain ⟨hDecPay₁, hDecLive₁, hDecAfter₁⟩ := hDecodes hv₁
  obtain ⟨hDecPay₂, hDecLive₂, hDecAfter₂⟩ := hDecodes hv₂
  rw [hSlices] at hDecPay₁ hDecLive₁ hDecAfter₁
  have hPay : c₁.pub.payment = c₂.pub.payment :=
    core.result.Result.Ok.inj (Result.ok_injective (hDecPay₁.symm.trans hDecPay₂))
  have hLiveTr := core.result.Result.Ok.inj (Result.ok_injective (hDecLive₁.symm.trans hDecLive₂))
  have hAfterTr := core.result.Result.Ok.inj (Result.ok_injective (hDecAfter₁.symm.trans hDecAfter₂))
  have hPoolDom : ∀ {pub}, StatementValid pub →
      AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool pub.payment =
        .ok pub.transition.live_snapshot.pool ∧
      AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain pub.payment =
        .ok pub.transition.live_snapshot.deployment_domain := by
    intro pub ⟨_, a, a1, ha, ha1, hvt⟩
    unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 at hvt
    obtain ⟨b, hb, hvt⟩ := bind_ok_inv' hvt
    cases b with
    | true => exact False.elim (ok_err_ne_ok' hvt)
    | false =>
      obtain ⟨b1, hb1, hvt⟩ := bind_ok_inv' hvt
      cases b1 with
      | true => exact False.elim (ok_err_ne_ok' hvt)
      | false =>
        rw [← (partialEqArray_u8_ne_false_iff _ _).mp hb] at ha
        rw [← (partialEqArray_u8_ne_false_iff _ _).mp hb1] at ha1
        exact ⟨ha, ha1⟩
  obtain ⟨hP1, hD1⟩ := hPoolDom hm₁.1.2.1
  obtain ⟨hP2, hD2⟩ := hPoolDom hm₂.1.2.1
  rw [hPay] at hP1 hD1
  have hLivePool : c₁.pub.transition.live_snapshot.pool = c₂.pub.transition.live_snapshot.pool :=
    Result.ok_injective (hP1.symm.trans hP2)
  have hLiveDom : c₁.pub.transition.live_snapshot.deployment_domain =
      c₂.pub.transition.live_snapshot.deployment_domain :=
    Result.ok_injective (hD1.symm.trans hD2)
  have hPub : c₁.pub = c₂.pub := by
    cases p₁ : c₁.pub with
    | mk pay₁ tr₁ =>
      cases p₂ : c₂.pub with
      | mk pay₂ tr₂ =>
        cases tr₁ with
        | mk ls₁ ca₁ ol₁ ck₁ =>
          cases tr₂ with
          | mk ls₂ ca₂ ol₂ ck₂ =>
            cases ls₁; cases ls₂; cases ca₁; cases ca₂
            rw [p₁, p₂] at hPay hLivePool hLiveDom hLiveSeq hOutLane hCkSeq hLiveTr hAfterTr
            simp only at hPay hLivePool hLiveDom hLiveSeq hOutLane hCkSeq hLiveTr hAfterTr
            cases hLiveTr; cases hAfterTr
            subst hPay; subst hLivePool; subst hLiveDom; subst hLiveSeq; subst hOutLane; subst hCkSeq
            rfl
  cases c₁; cases c₂
  simp only at hPub hSlices hProof
  subst hPub; subst hSlices; subst hProof
  rfl

#print axioms statementValid_of_recorded
#print axioms call_recorded_of_sublist
#print axioms canonical_offer_of_acceptedOn
#print axioms commonCaller_publicBytes_and_nullifier_eq
#print axioms call_unique_of_matchesOffer

end V2.Funds12
