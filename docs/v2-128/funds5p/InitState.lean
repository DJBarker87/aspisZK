import funds5p.Pin3Bridge

/-!
# Frozen V2-PIN-3 `AS2I` Initialised Pool State & Pure Codec Round-Trips (`InitState`)

Derives the genuinely initialised Pool genesis state `payout250_s0` directly from frozen
V2-PIN-3 `AspisV2Pool/Funs.lean` (`d9243c1d`), proving live symbolic `encode`/`decode`
round-trips with zero opaque SDK axioms (except `Pubkey.to_bytes` in `genesis_lane_images_24`):

1. **Pure byte-codec round-trips on frozen `d9243c1d`**:
   - `encode_digest24_canonical` / `decode_digest24_canonical` (`40` bytes);
   - `IncrementalMerkleTree24.empty`, `IncrementalMerkleTree24.validate`, and
     `IncrementalMerkleTree24.encode` / `decode` (`848` bytes);
   - `PairForestLaneState24.encode` / `decode` (`928` bytes) and `pair_forest_w24.genesis_lane_images_24`;
   - `encode_pool_identity_v1` / `decode_pool_identity_v1` (`144` bytes),
     `encode_verifier_policy_v1` / `decode_verifier_policy_v1` (`104` bytes), and
     `encode_pool_v1_pair_forest_master_v1` / `decode_pool_v1_pair_forest_master_v1` (`384` bytes);
   - `encode_checkpoint_24` / `PairForestCheckpoint24.decode` (`200` bytes) and injectivity on `sequence`.
2. **Genuinely initialised `payout250_s0`** matching `AS2I` (`finalize_initialize_w24`):
   - `vaultKey` holds `890,880` lamports, `0`-byte data, owned by `program_id` (`AllNativeVaultsSafe24`);
   - `masterKey` holds the exact `384`-byte master image from `encode_pool_v1_pair_forest_master_v1`,
     decoding via `d9243c1d` to `payout250_init_master`;
   - `laneKeys l` (`l : Fin 8`) hold the exact `928`-byte empty lane images from
     `genesis_lane_images_24`, each decoding via `d9243c1d` to `payout250_init_lane l`;
   - zero occupied `48`-byte nullifier markers (`∀ k, ¬ MarkerOccupied24 program_id s0 k`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace V2.Funds5P.InitState

open scoped Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open AspisV2Pool.aspis_statement.poseidon24
open AspisV2Pool.aspis_statement.pool_v1.format
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds3.Poseidon24Match V2.Funds3.WholeDispatch24
open V2.Funds5

/-! ## 1. Reusable Symbolic Byte-Array, Slice, and Little-Endian Codec Lemmas -/

private abbrev Digest24Arr := Array aspis_core.field.M31 10#usize
private abbrev LaneBytes928 := Array U8 928#usize

private theorem bind_pair_ok {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b :=
  bind_ok (a, b) (fun (x, y) => f x y)

private theorem map_err_ok {T E1 E2 F : Type} (inst : core.ops.function.FnOnce F E1 E2)
    (x : T) (f : F) : core.result.Result.map_err inst (.Ok x) f = .ok (.Ok x) := rfl

private theorem usize_max_succ_eq_size : Usize.max + 1 = UScalar.size .Usize := by
  rw [Usize.max_def, Usize.numBits_def, UScalar.size_def]
  have := Nat.one_le_two_pow (n := UScalarTy.Usize.numBits)
  omega

private theorem unwrap_ok {T E : Type} (inst : core.fmt.Debug E) (x : T) :
    core.result.Result.unwrap inst (.Ok x) = .ok x := rfl

private theorem vec_new_val {α : Type} : (alloc.vec.Vec.new α).val = [] := rfl

private theorem vec_with_capacity_val {α : Type} (n : Usize) :
    (alloc.vec.Vec.with_capacity α n).val = [] := rfl

private theorem array_repeat_getElem? {α : Type} (n : Usize) (x : α) (k : Nat) (hk : k < n.val) :
    (Array.repeat n x).val[k]? = some x := by
  rw [Array.repeat_val, List.getElem?_replicate, ite_eq_left hk]

private theorem listN_eq_of_toList_eq {α : Type} :
    ∀ {m : Nat} {a b : Data.ListN.ListN α m}, a.toList = b.toList → a = b
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons x xs, .cons y ys, h => by
    simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
    rw [h.1, listN_eq_of_toList_eq h.2]

theorem array_eq_of_val_eq {α : Type} {n : Usize} {a b : Array α n}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; congr; exact listN_eq_of_toList_eq h

theorem array_eq_of_getElem? {α : Type} {n : Usize} {a b : Array α n}
    (h : ∀ k < n.val, a.val[k]? = b.val[k]?) : a = b := by
  apply array_eq_of_val_eq
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n.val
  · exact h k hk
  · have ha : a.val.length ≤ k := by rw [a.property]; omega
    have hb : b.val.length ≤ k := by rw [b.property]; omega
    rw [List.getElem?_eq_none ha, List.getElem?_eq_none hb]

theorem array_index_usize_eq {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (h : a.val[i.val]? = some v) : Array.index_usize a i = .ok v := by
  unfold Array.index_usize
  have h1 : a[i]? = some v := h
  rw [h1]

theorem slice_index_usize_eq {α : Type} (s : Slice α) (i : Usize) (v : α)
    (h : s.val[i.val]? = some v) : Slice.index_usize s i = .ok v := by
  unfold Slice.index_usize
  have h1 : s[i]? = some v := h
  rw [h1]

theorem array_update_getElem?_spec {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a' : Array α n,
      Array.update a i v = .ok a' ∧
      ∀ k, a'.val[k]? = if k = i.val then some v else a.val[k]? := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Array.from (a.val.set i.val v) (by rw [List.length_set, a.property]), ?_, ?_⟩
  · unfold Array.update
    simp [hi]
  · intro k
    rw [Array.from_val]
    by_cases hk : k = i.val
    · subst hk
      rw [ite_eq_left rfl, List.getElem?_set_self hlen]
    · rw [ite_eq_right hk, List.getElem?_set_ne (Ne.symm hk)]

private theorem usize_size_ge : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def]
  change 2 ^ 32 ≤ 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem usize_wrapping_add_val (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le h usize_size_ge)

theorem usize_wrapping_mul_val (a b : Usize) (h : a.val * b.val < 2 ^ 32) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le h usize_size_ge)

theorem usize_add_ok (a b c : Usize) (h : a.val + b.val = c.val) :
    (a + b : Result Usize) = .ok c := by
  have hMax : a.val + b.val ≤ Usize.max := by rw [h]; scalar_tac
  have hSp := Usize.add_spec (x := a) (y := b) hMax
  cases hA : (a + b : Result Usize).match with
  | ok v =>
    have hEq : (a + b : Result Usize) = .ok v := Result.match.isOk.mp hA
    rw [hEq, WP.spec_ok] at hSp
    rw [hEq]; congr 1; exact UScalar.eq_of_val_eq (by omega)
  | vis e k =>
    have hEq : (a + b : Result Usize) = .vis e k := Result.match.isVis.mp hA
    rw [hEq] at hSp; simp at hSp
  | div =>
    have hEq : (a + b : Result Usize) = .div := Result.match.isDiv.mp hA
    rw [hEq] at hSp; simp at hSp

theorem usize_mul_ok (a b c : Usize) (h : a.val * b.val = c.val) :
    (a * b : Result Usize) = .ok c := by
  have hMax : a.val * b.val ≤ Usize.max := by rw [h]; scalar_tac
  have hSp := Usize.mul_spec (x := a) (y := b) hMax
  cases hM : (a * b : Result Usize).match with
  | ok v =>
    have hEq : (a * b : Result Usize) = .ok v := Result.match.isOk.mp hM
    rw [hEq, WP.spec_ok] at hSp
    rw [hEq]; congr 1; exact UScalar.eq_of_val_eq (by omega)
  | vis e k =>
    have hEq : (a * b : Result Usize) = .vis e k := Result.match.isVis.mp hM
    rw [hEq] at hSp; simp at hSp
  | div =>
    have hEq : (a * b : Result Usize) = .div := Result.match.isDiv.mp hM
    rw [hEq] at hSp; simp at hSp

theorem u32_from_to_le_bytes (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  cases x with
  | mk bv =>
    unfold core.num.U32.from_le_bytes core.num.U32.to_le_bytes
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_cast]
    have hV : (@Array.from U8 4#usize (List.map (@UScalar.mk UScalarTy.U8) bv.toLEBytes)
        (by simp [UScalarTy.U32_numBits_eq])).val = List.map (@UScalar.mk UScalarTy.U8) bv.toLEBytes :=
      Array.from_val _ _
    rw [hV, List.map_map]
    have hId : (U8.bv ∘ (@UScalar.mk UScalarTy.U8)) = id := rfl
    rw [hId, List.map_id, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

theorem u64_from_to_le_bytes (x : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  cases x with
  | mk bv =>
    unfold core.num.U64.from_le_bytes core.num.U64.to_le_bytes
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_cast]
    have hV : (@Array.from U8 8#usize (List.map (@UScalar.mk UScalarTy.U8) bv.toLEBytes)
        (by simp [UScalarTy.U64_numBits_eq])).val = List.map (@UScalar.mk UScalarTy.U8) bv.toLEBytes :=
      Array.from_val _ _
    rw [hV, List.map_map]
    have hId : (U8.bv ∘ (@UScalar.mk UScalarTy.U8)) = id := rfl
    rw [hId, List.map_id, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

private theorem list_slice_getElem? {α : Type} (l : List α) (st en k : Nat) :
    (l.slice st en)[k]? = if k < en - st then l[st + k]? else none := by
  unfold List.slice
  rw [List.getElem?_take, List.getElem?_drop]

private theorem list_slice_length {α : Type} (l : List α) (st en : Nat)
    (hst : st ≤ en) (hen : en ≤ l.length) :
    (l.slice st en).length = en - st := by
  unfold List.slice
  rw [List.length_take, List.length_drop]
  omega

private theorem list_setSlice_getElem? {α : Type} (l sub : List α) (st k : Nat)
    (hFit : st + sub.length ≤ l.length) :
    (l.setSlice! st sub)[k]? =
      if st ≤ k ∧ k < st + sub.length then sub[k - st]? else l[k]? := by
  unfold List.setSlice!
  dsimp only
  have hMin : min sub.length (l.length - st) = sub.length := Nat.min_eq_left (by omega)
  rw [hMin, List.take_of_length_le (le_refl _)]
  have hTakeLen : (l.take st).length = st := by rw [List.length_take]; omega
  by_cases h1 : k < st
  · rw [ite_eq_right (by scalar_tac)]
    rw [List.getElem?_append_left (by rw [List.length_append, hTakeLen]; omega)]
    rw [List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left h1]
  · by_cases h2 : k < st + sub.length
    · rw [ite_eq_left ⟨by omega, h2⟩]
      rw [List.getElem?_append_left (by rw [List.length_append, hTakeLen]; exact h2)]
      rw [List.getElem?_append_right (by omega), hTakeLen]
    · rw [ite_eq_right (by scalar_tac)]
      rw [List.getElem?_append_right (by rw [List.length_append, hTakeLen]; omega)]
      rw [List.length_append, hTakeLen, List.getElem?_drop]
      congr 1; omega

theorem array_splice_range_spec {N M : Usize} (a : Array U8 N) (src : Array U8 M)
    (st en : Usize) (hst : st.val ≤ en.val) (hen : en.val ≤ N.val) (hM : en.val - st.val = M.val) :
    ∃ (s : Slice U8) (back : Slice U8 → Array U8 N) (s2 : Slice U8),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        a { start := st, «end» := en } = .ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice src) = .ok s2 ∧
      ∀ k, (back s2).val[k]? =
        if st.val ≤ k ∧ k < en.val then src.val[k - st.val]? else a.val[k]? := by
  have haLen : a.val.length = N.val := a.property
  have hCond : st ≤ en ∧ en ≤ a.to_slice.length := by
    refine ⟨hst, ?_⟩
    simp only [Slice.length, Array.to_slice, Slice.from_val, haLen]
    exact hen
  refine ⟨Slice.from (a.to_slice.val.slice st.val en.val) (by scalar_tac),
    fun o => Array.from_slice a (Slice.from (List.setSlice! a.to_slice.val st.val o.val)
      (by rw [List.length_setSlice!]; exact a.to_slice.property)),
    Array.to_slice src, ?_, ?_, ?_⟩
  · unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeUsizeSlice
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    dsimp only
    rw [ite_eq_left hCond, bind_tc_ok]
  · unfold core.slice.Slice.copy_from_slice
    have hLenEq : (Slice.from (a.to_slice.val.slice st.val en.val) (by scalar_tac)).len =
        (Array.to_slice src).len := by
      apply UScalar.eq_of_val_eq
      have h1 : (Slice.from (a.to_slice.val.slice st.val en.val) (by scalar_tac)).len.val =
          (a.to_slice.val.slice st.val en.val).length := by
        simp [Slice.len]
      have h2 : (Array.to_slice src).len.val = M.val := by
        simp [Slice.len, Array.to_slice, src.property]
      rw [h1, h2]
      simp only [Array.to_slice, Slice.from_val]
      rw [list_slice_length a.val st.val en.val hst (by omega), hM]
    rw [ite_eq_left hLenEq]
  · intro k
    have hSrcLen : (Array.to_slice src).val.length = M.val := by
      simp only [Array.to_slice, Slice.from_val]; exact src.property
    have hSetLen : (Slice.from (List.setSlice! a.to_slice.val st.val (Array.to_slice src).val)
        (by rw [List.length_setSlice!]; exact a.to_slice.property)).val.length = N.val := by
      simp only [Slice.from_val, List.length_setSlice!, Array.to_slice]; exact haLen
    rw [Array.from_slice_val a _ hSetLen, Slice.from_val]
    simp only [Array.to_slice, Slice.from_val]
    have hFit : st.val + src.val.length ≤ a.val.length := by rw [src.property]; omega
    rw [list_setSlice_getElem? a.val src.val st.val k hFit, src.property]
    have hEn : st.val + M.val = en.val := by omega
    rw [hEn]

theorem array_splice_to_spec {N M : Usize} (a : Array U8 N) (src : Array U8 M)
    (en : Usize) (hen : en.val ≤ N.val) (hM : en.val = M.val) :
    ∃ (s : Slice U8) (back : Slice U8 → Array U8 N) (s2 : Slice U8),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        a { «end» := en } = .ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice src) = .ok s2 ∧
      ∀ k, (back s2).val[k]? =
        if k < en.val then src.val[k]? else a.val[k]? := by
  have haLen : a.val.length = N.val := a.property
  have hCond : en ≤ a.to_slice.length := by
    simp only [Slice.length, Array.to_slice, Slice.from_val, haLen]; exact hen
  refine ⟨Slice.from (a.to_slice.val.slice 0 en.val) (by scalar_tac),
    fun o => Array.from_slice a (Slice.from (List.setSlice! a.to_slice.val 0 o.val)
      (by rw [List.length_setSlice!]; exact a.to_slice.property)),
    Array.to_slice src, ?_, ?_, ?_⟩
  · unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    dsimp only
    rw [ite_eq_left hCond, bind_tc_ok]
  · unfold core.slice.Slice.copy_from_slice
    have hLenEq : (Slice.from (a.to_slice.val.slice 0 en.val) (by scalar_tac)).len =
        (Array.to_slice src).len := by
      apply UScalar.eq_of_val_eq
      have h1 : (Slice.from (a.to_slice.val.slice 0 en.val) (by scalar_tac)).len.val =
          (a.to_slice.val.slice 0 en.val).length := by simp [Slice.len]
      have h2 : (Array.to_slice src).len.val = M.val := by
        simp [Slice.len, Array.to_slice, src.property]
      rw [h1, h2]
      simp only [Array.to_slice, Slice.from_val]
      rw [list_slice_length a.val 0 en.val (Nat.zero_le _) (by omega), Nat.sub_zero, hM]
    rw [ite_eq_left hLenEq]
  · intro k
    have hSetLen : (Slice.from (List.setSlice! a.to_slice.val 0 (Array.to_slice src).val)
        (by rw [List.length_setSlice!]; exact a.to_slice.property)).val.length = N.val := by
      simp only [Slice.from_val, List.length_setSlice!, Array.to_slice]; exact haLen
    rw [Array.from_slice_val a _ hSetLen, Slice.from_val]
    simp only [Array.to_slice, Slice.from_val]
    have hFit : 0 + src.val.length ≤ a.val.length := by rw [src.property]; omega
    rw [list_setSlice_getElem? a.val src.val 0 k hFit, src.property]
    simp [hM]

theorem array_splice_from_spec {N M : Usize} (a : Array U8 N) (src : Array U8 M)
    (st : Usize) (hst : st.val ≤ N.val) (hM : N.val - st.val = M.val) :
    ∃ (s : Slice U8) (back : Slice U8 → Array U8 N) (s2 : Slice U8),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8))
        a { start := st } = .ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice src) = .ok s2 ∧
      ∀ k, (back s2).val[k]? =
        if st.val ≤ k ∧ k < N.val then src.val[k - st.val]? else a.val[k]? := by
  have haLen : a.val.length = N.val := a.property
  have hCond : st ≤ a.to_slice.length := by
    simp only [Slice.length, Array.to_slice, Slice.from_val, haLen]; exact hst
  refine ⟨a.to_slice.drop st,
    fun o => Array.from_slice a (Slice.from (List.setSlice! a.to_slice.val st.val o.val)
      (by rw [List.length_setSlice!]; exact a.to_slice.property)),
    Array.to_slice src, ?_, ?_, ?_⟩
  · unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeFromUsizeSlice
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    dsimp only
    rw [ite_eq_left hCond, bind_tc_ok]
  · unfold core.slice.Slice.copy_from_slice
    have hLenEq : (a.to_slice.drop st).len = (Array.to_slice src).len := by
      apply UScalar.eq_of_val_eq
      have h1 : (a.to_slice.drop st).len.val = N.val - st.val := by
        simp [Slice.len, Slice.drop, Array.to_slice, haLen]
      have h2 : (Array.to_slice src).len.val = M.val := by
        simp [Slice.len, Array.to_slice, src.property]
      rw [h1, h2, hM]
    rw [ite_eq_left hLenEq]
  · intro k
    have hSetLen : (Slice.from (List.setSlice! a.to_slice.val st.val (Array.to_slice src).val)
        (by rw [List.length_setSlice!]; exact a.to_slice.property)).val.length = N.val := by
      simp only [Slice.from_val, List.length_setSlice!, Array.to_slice]; exact haLen
    rw [Array.from_slice_val a _ hSetLen, Slice.from_val]
    simp only [Array.to_slice, Slice.from_val]
    have hFit : st.val + src.val.length ≤ a.val.length := by rw [src.property]; omega
    rw [list_setSlice_getElem? a.val src.val st.val k hFit, src.property]
    have hN : st.val + M.val = N.val := by omega
    rw [hN]

theorem slice_index_range_eq {N M : Usize} (a : Array U8 N) (src : Array U8 M)
    (st en : Usize) (hst : st.val ≤ en.val) (hen : en.val ≤ N.val) (hM : en.val - st.val = M.val)
    (hpt : ∀ k < M.val, a.val[st.val + k]? = src.val[k]?) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice a) { start := st, «end» := en } = .ok (Array.to_slice src) := by
  have haLen : a.val.length = N.val := a.property
  have hCond : st ≤ en ∧ en.val ≤ (Array.to_slice a).val.length :=
    ⟨hst, by simp only [Array.to_slice, Slice.from_val, haLen]; exact hen⟩
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index
  dsimp only
  rw [ite_eq_left hCond]
  congr 1
  apply Slice.ext
  apply List.ext_getElem?
  intro k
  simp only [Array.to_slice, Slice.from_val]
  rw [list_slice_getElem? a.val st.val en.val k]
  by_cases hk : k < en.val - st.val
  · rw [ite_eq_left hk]; exact hpt k (by omega)
  · rw [ite_eq_right hk]
    have hge : src.val.length ≤ k := by rw [src.property]; omega
    exact (List.getElem?_eq_none hge).symm

theorem slice_index_to_eq {N M : Usize} (a : Array U8 N) (src : Array U8 M)
    (en : Usize) (hen : en.val ≤ N.val) (hM : en.val = M.val)
    (hpt : ∀ k < M.val, a.val[k]? = src.val[k]?) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice a) { «end» := en } = .ok (Array.to_slice src) := by
  have haLen : a.val.length = N.val := a.property
  have hCond : en.val ≤ (Array.to_slice a).val.length := by
    simp only [Array.to_slice, Slice.from_val, haLen]; exact hen
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index
  dsimp only
  rw [ite_eq_left hCond]
  congr 1
  apply Slice.ext
  apply List.ext_getElem?
  intro k
  simp only [Array.to_slice, Slice.from_val]
  rw [list_slice_getElem? a.val 0 en.val k]
  by_cases hk : k < en.val - 0
  · rw [ite_eq_left hk, Nat.zero_add]; exact hpt k (by omega)
  · rw [ite_eq_right hk]
    have hge : src.val.length ≤ k := by rw [src.property]; omega
    exact (List.getElem?_eq_none hge).symm

theorem slice_index_from_eq {N M : Usize} (a : Array U8 N) (src : Array U8 M)
    (st : Usize) (hst : st.val ≤ N.val) (hM : N.val - st.val = M.val)
    (hpt : ∀ k < M.val, a.val[st.val + k]? = src.val[k]?) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (Array.to_slice a) { start := st } = .ok (Array.to_slice src) := by
  have haLen : a.val.length = N.val := a.property
  have hCond : st.val ≤ (Array.to_slice a).val.length := by
    simp only [Array.to_slice, Slice.from_val, haLen]; exact hst
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index
  dsimp only
  rw [ite_eq_left hCond]
  congr 1
  apply Slice.ext
  apply List.ext_getElem?
  intro k
  simp only [Array.to_slice, Slice.from_val, Slice.drop, List.getElem?_drop]
  by_cases hk : k < M.val
  · exact hpt k hk
  · have hge1 : a.val.length ≤ st.val + k := by omega
    have hge2 : src.val.length ≤ k := by rw [src.property]; omega
    rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

theorem try_from_array_to_slice {N : Usize} (a : Array U8 N) :
    core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 (Array.to_slice a) =
      .ok (.Ok a) := by
  unfold core.array.TryFromArrayCopySlice.try_from
  have hLen : (Array.to_slice a).length = N.val := by
    simp only [Array.to_slice, Slice.length, Slice.from_val]; exact a.property
  rw [dite_eq_left hLen]
  congr 2
  apply array_eq_of_val_eq
  simp only [Array.from_val, Array.to_slice, Slice.from_val]

theorem try_from_shared_array_to_slice {N : Usize} (a : Array U8 N) :
    core.array.TryFromSharedArraySlice.try_from N (Array.to_slice a) =
      .ok (.Ok a) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have hLen : (Array.to_slice a).len = N :=
    UScalar.eq_of_val_eq (by simp only [Slice.len, Array.to_slice, Slice.from_val]; exact a.property)
  rw [dite_eq_left hLen]
  congr 2
  apply array_eq_of_val_eq
  simp only [Array.from_val, Array.to_slice, Slice.from_val]

private theorem allM_zip_eq_decide {α : Type} [DecidableEq α]
    (inst : core.cmp.PartialEq α α)
    (hne : ∀ x y : α, inst.ne x y = .ok (decide (x ≠ y))) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      List.allM (fun (xy : α × α) => do let b ← inst.ne xy.1 xy.2; ok (¬ b)) (List.zip l1 l2) =
        .ok (decide (l1 = l2))
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have hLen : xs.length = ys.length := Nat.succ.inj h
    simp only [List.zip_cons_cons, List.allM]
    rw [hne x y, bind_tc_ok, bind_tc_ok]
    by_cases hxy : x = y
    · subst hxy
      simp only [ne_eq, not_true_eq_false, decide_false, List.cons.injEq, true_and]
      exact allM_zip_eq_decide inst hne xs ys hLen
    · simp [hxy]; rfl

private theorem anyM_zip_ne_refl {α : Type}
    (inst : core.cmp.PartialEq α α)
    (hne : ∀ x : α, inst.ne x x = .ok false) :
    ∀ (l : List α),
      List.anyM (fun (xy : α × α) => inst.ne xy.1 xy.2) (List.zip l l) = .ok false
  | [] => rfl
  | x :: xs => by
    simp only [List.zip_cons_cons, List.anyM]
    rw [hne x, bind_tc_ok]
    exact anyM_zip_ne_refl inst hne xs

theorem slice_eq_refl_u8 (s : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s = .ok true := by
  unfold core.slice.cmp.PartialEqSlice.eq
  rw [ite_eq_left rfl]
  have h := allM_zip_eq_decide core.cmp.PartialEqU8
    (fun x y => by simp [core.cmp.impls.PartialEqU8.ne]) s.val s.val rfl
  simpa using h

theorem slice_ne_refl_u8 (s : Slice U8) :
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s =
      .ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default Slice.Insts.CoreCmpPartialEqSlice
  dsimp only
  rw [slice_eq_refl_u8, bind_tc_ok]
  rfl

theorem slice_array_ne_refl_u8 {N : Usize} (a : Array U8 N) :
    AspisV2Pool.Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 (Array.to_slice a) a = .ok false := by
  unfold AspisV2Pool.Slice.Insts.CoreCmpPartialEqArray.ne core.slice.cmp.PartialEqSlice.ne
  rw [ite_eq_left rfl]
  exact anyM_zip_ne_refl core.cmp.PartialEqU8
    (fun x => by simp [core.cmp.impls.PartialEqU8.ne]) (Array.to_slice a).val

theorem array_eq_refl_m31 {N : Usize} (a : Array aspis_core.field.M31 N) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a =
      .ok false := by
  have hEq : core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a =
      .ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have h := allM_zip_eq_decide aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      (fun x y => by
        unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31 core.cmp.PartialEq.ne.default
          aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
        dsimp only
        rw [bind_tc_ok]
        by_cases hxy : x = y <;> simp [hxy]) a.val a.val rfl
    simpa using h
  unfold core.array.equality.PartialEqArray.ne
  rw [hEq, bind_tc_ok]; rfl

theorem array_eq_u8_iff {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hLen : a.length = b.length := by simp
  rw [ite_eq_left hLen]
  have h := allM_zip_eq_decide core.cmp.PartialEqU8
    (fun x y => by simp [core.cmp.impls.PartialEqU8.ne])
    a.val b.val (by rw [a.property, b.property])
  rw [h]; congr 1
  by_cases hab : a = b
  · subst hab; simp
  · have hne : a.val ≠ b.val := fun hv => hab (array_eq_of_val_eq hv)
    simp [hab, hne]

theorem array_ne_u64_iff {N : Usize} (a b : Array U64 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 a b = .ok (decide (a ≠ b)) := by
  have hEq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = .ok (decide (a = b)) := by
    unfold core.array.equality.PartialEqArray.eq
    have hLen : a.length = b.length := by simp
    rw [ite_eq_left hLen]
    have h := allM_zip_eq_decide core.cmp.PartialEqU64
      (fun x y => by simp [core.cmp.impls.PartialEqU64.ne])
      a.val b.val (by rw [a.property, b.property])
    rw [h]; congr 1
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.val ≠ b.val := fun hv => hab (array_eq_of_val_eq hv)
      simp [hab, hne]
  unfold core.array.equality.PartialEqArray.ne
  rw [hEq, bind_tc_ok]
  by_cases hab : a = b <;> simp [hab]

/-! ## 2. Digest-24 Canonical Encode / Decode Round-Trip on Frozen `d9243c1d` -/

theorem digest24_canonical_of_lt (d : Array aspis_core.field.M31 10#usize)
    (hCan : ∀ k : Nat, k < 10 → ∀ m, d.val[k]? = some m → m.val < P24) :
    digest24_canonical d = .ok true := by
  unfold digest24_canonical digest24_canonical_loop
  have hL := aeneas_loop_spec
    (fun i => digest24_canonical_loop.body d i)
    (fun rem i => rem + i.val = 10 ∧ i.val ≤ 10)
    (fun b => b = true)
    (fun rem i hP => by
      have hi : i.val < 10 := by omega
      unfold digest24_canonical_loop.body POSEIDON24_DIGEST_ELEMS
      have hLt : i < 10#usize := by scalar_tac
      rw [ite_eq_left hLt]
      obtain ⟨m, hm⟩ : ∃ m, d.val[i.val]? = some m :=
        ⟨d.val[i.val]'(by rw [d.property]; exact hi), List.getElem?_eq_getElem _⟩
      rw [array_index_usize_eq d i m hm, bind_ok]
      have hmLt : m.val < P24 := hCan i.val hi m hm
      have hNotGe : ¬ (m ≥ aspis_core.field.P) := by
        rw [← m31_P_val] at hmLt
        change ¬ (aspis_core.field.P.val ≤ m.val); omega
      rw [ite_eq_right hNotGe]
      refine ⟨Std.Usize.wrapping_add i 1#usize, by simp [lift, bind_ok], ?_⟩
      have hv : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_wrapping_add_val i 1#usize (by scalar_tac)
      omega)
    (fun i h0 => by
      have hi : i.val = 10 := by omega
      unfold digest24_canonical_loop.body POSEIDON24_DIGEST_ELEMS
      have hNot : ¬ (i < 10#usize) := by scalar_tac
      rw [ite_eq_right hNot]; exact ⟨true, rfl, rfl⟩)
    10 0#usize ⟨by simp, by decide⟩
  obtain ⟨b, hb, rfl⟩ := hL
  exact hb

theorem digest24_encode_decode_roundtrip (d : Array aspis_core.field.M31 10#usize)
    (hCan : ∀ k : Nat, k < 10 → ∀ m, d.val[k]? = some m → m.val < P24) :
    ∃ bs : Array U8 40#usize,
      encode_digest24_canonical d = .ok bs ∧
      decode_digest24_canonical bs = .ok (.Ok d) := by
  have hEnc := aeneas_loop_spec
    (fun (st : Array U8 40#usize × Usize) => encode_digest24_canonical_loop.body d st.1 st.2)
    (fun rem st => rem + st.2.val = 10 ∧ st.2.val ≤ 10 ∧
      ∀ j < st.2.val, ∀ m, d.val[j]? = some m →
        ∀ r < 4, st.1.val[4 * j + r]? = (core.num.U32.to_le_bytes m).val[r]?)
    (fun out => ∀ j < 10, ∀ m, d.val[j]? = some m →
      ∀ r < 4, out.val[4 * j + r]? = (core.num.U32.to_le_bytes m).val[r]?)
    (fun rem st hP => by
      obtain ⟨hRem, hLe, hInv⟩ := hP
      have hi : st.2.val < 10 := by omega
      unfold encode_digest24_canonical_loop.body POSEIDON24_DIGEST_ELEMS
      have hLt : st.2 < 10#usize := by scalar_tac
      rw [ite_eq_left hLt]
      obtain ⟨m, hm⟩ : ∃ m, d.val[st.2.val]? = some m :=
        ⟨d.val[st.2.val]'(by rw [d.property]; exact hi), List.getElem?_eq_getElem _⟩
      rw [array_index_usize_eq d st.2 m hm, bind_ok]
      set b := core.num.U32.to_le_bytes m
      have hbLen : b.val.length = 4 := b.property
      obtain ⟨b0, hb0⟩ : ∃ x, b.val[0]? = some x := ⟨b.val[0]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b1, hb1⟩ : ∃ x, b.val[1]? = some x := ⟨b.val[1]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b2, hb2⟩ : ∃ x, b.val[2]? = some x := ⟨b.val[2]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b3, hb3⟩ : ∃ x, b.val[3]? = some x := ⟨b.val[3]'(by omega), List.getElem?_eq_getElem _⟩
      have h0v : (Std.Usize.wrapping_mul 4#usize st.2).val = 4 * st.2.val :=
        usize_wrapping_mul_val 4#usize st.2 (by scalar_tac)
      have h1v : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize st.2) 1#usize).val = 4 * st.2.val + 1 := by
        rw [usize_wrapping_add_val _ 1#usize (by rw [h0v]; scalar_tac), h0v]; scalar_tac
      have h2v : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize st.2) 2#usize).val = 4 * st.2.val + 2 := by
        rw [usize_wrapping_add_val _ 2#usize (by rw [h0v]; scalar_tac), h0v]; scalar_tac
      have h3v : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize st.2) 3#usize).val = 4 * st.2.val + 3 := by
        rw [usize_wrapping_add_val _ 3#usize (by rw [h0v]; scalar_tac), h0v]; scalar_tac
      obtain ⟨o1, ho1, hget1⟩ := array_update_getElem?_spec st.1 _ b0 (by rw [h0v]; scalar_tac)
      obtain ⟨o2, ho2, hget2⟩ := array_update_getElem?_spec o1 _ b1 (by rw [h1v]; scalar_tac)
      obtain ⟨o3, ho3, hget3⟩ := array_update_getElem?_spec o2 _ b2 (by rw [h2v]; scalar_tac)
      obtain ⟨o4, ho4, hget4⟩ := array_update_getElem?_spec o3 _ b3 (by rw [h3v]; scalar_tac)
      have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 :=
        usize_wrapping_add_val st.2 1#usize (by scalar_tac)
      refine ⟨(o4, Std.Usize.wrapping_add st.2 1#usize), ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
      · simp only [lift, bind_ok]
        rw [array_index_usize_eq b 0#usize b0 hb0, bind_ok, ho1, bind_ok,
            array_index_usize_eq b 1#usize b1 hb1, bind_ok, ho2, bind_ok,
            array_index_usize_eq b 2#usize b2 hb2, bind_ok, ho3, bind_ok,
            array_index_usize_eq b 3#usize b3 hb3, bind_ok, ho4, bind_ok]
      intro j hj m' hm' r hr
      rw [hget4, hget3, hget2, hget1, h3v, h2v, h1v, h0v]
      by_cases hjeq : j = st.2.val
      · subst hjeq
        have hmEq : m' = m := Option.some.inj (hm'.symm.trans hm)
        subst hmEq
        interval_cases r
        · simpa [b] using hb0.symm
        · simpa [b] using hb1.symm
        · simpa [b] using hb2.symm
        · simpa [b] using hb3.symm
      · dsimp only at hj; have hjLt : j < st.2.val := by omega
        have hNe0 : 4 * j + r ≠ 4 * st.2.val := by omega
        have hNe1 : 4 * j + r ≠ 4 * st.2.val + 1 := by omega
        have hNe2 : 4 * j + r ≠ 4 * st.2.val + 2 := by omega
        have hNe3 : 4 * j + r ≠ 4 * st.2.val + 3 := by omega
        simp only [hNe0, hNe1, hNe2, hNe3, ↓reduceIte]
        exact hInv j hjLt m' hm' r hr)
    (fun st h0 => by
      have hi : st.2.val = 10 := by omega
      unfold encode_digest24_canonical_loop.body POSEIDON24_DIGEST_ELEMS
      have hNot : ¬ (st.2 < 10#usize) := by scalar_tac
      rw [ite_eq_right hNot]
      exact ⟨st.1, rfl, by simpa [hi] using h0.2.2⟩)
    10 (Array.repeat 40#usize 0#u8, 0#usize) ⟨by simp, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨bs, hBsLoop, hBsSpec⟩ := hEnc
  have hEncEq : encode_digest24_canonical d = .ok bs := by
    unfold encode_digest24_canonical encode_digest24_canonical_loop
    exact hBsLoop
  have hDec := aeneas_loop_spec
    (fun (st : Array aspis_core.field.M31 10#usize × Usize) =>
      decode_digest24_canonical_loop.body bs st.1 st.2)
    (fun rem st => rem + st.2.val = 10 ∧ st.2.val ≤ 10 ∧
      ∀ j < st.2.val, st.1.val[j]? = d.val[j]?)
    (fun res => res = .Ok d)
    (fun rem st hP => by
      obtain ⟨hRem, hLe, hInv⟩ := hP
      have hi : st.2.val < 10 := by omega
      unfold decode_digest24_canonical_loop.body POSEIDON24_DIGEST_ELEMS
      have hLt : st.2 < 10#usize := by scalar_tac
      rw [ite_eq_left hLt]
      obtain ⟨m, hm⟩ : ∃ m, d.val[st.2.val]? = some m :=
        ⟨d.val[st.2.val]'(by rw [d.property]; exact hi), List.getElem?_eq_getElem _⟩
      set b := core.num.U32.to_le_bytes m
      have hbLen : b.val.length = 4 := b.property
      obtain ⟨b0, hb0⟩ : ∃ x, b.val[0]? = some x := ⟨b.val[0]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b1, hb1⟩ : ∃ x, b.val[1]? = some x := ⟨b.val[1]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b2, hb2⟩ : ∃ x, b.val[2]? = some x := ⟨b.val[2]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨b3, hb3⟩ : ∃ x, b.val[3]? = some x := ⟨b.val[3]'(by omega), List.getElem?_eq_getElem _⟩
      have h0v : (Std.Usize.wrapping_mul 4#usize st.2).val = 4 * st.2.val :=
        usize_wrapping_mul_val 4#usize st.2 (by scalar_tac)
      have h1v : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize st.2) 1#usize).val = 4 * st.2.val + 1 := by
        rw [usize_wrapping_add_val _ 1#usize (by rw [h0v]; scalar_tac), h0v]; scalar_tac
      have h2v : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize st.2) 2#usize).val = 4 * st.2.val + 2 := by
        rw [usize_wrapping_add_val _ 2#usize (by rw [h0v]; scalar_tac), h0v]; scalar_tac
      have h3v : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize st.2) 3#usize).val = 4 * st.2.val + 3 := by
        rw [usize_wrapping_add_val _ 3#usize (by rw [h0v]; scalar_tac), h0v]; scalar_tac
      have hIdx0 : bs.val[(Std.Usize.wrapping_mul 4#usize st.2).val]? = some b0 := by
        rw [h0v]; exact (hBsSpec st.2.val hi m hm 0 (by decide)).trans hb0
      have hIdx1 : bs.val[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize st.2) 1#usize).val]? = some b1 := by
        rw [h1v]; exact (hBsSpec st.2.val hi m hm 1 (by decide)).trans hb1
      have hIdx2 : bs.val[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize st.2) 2#usize).val]? = some b2 := by
        rw [h2v]; exact (hBsSpec st.2.val hi m hm 2 (by decide)).trans hb2
      have hIdx3 : bs.val[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize st.2) 3#usize).val]? = some b3 := by
        rw [h3v]; exact (hBsSpec st.2.val hi m hm 3 (by decide)).trans hb3
      have hArrEq : Array.make 4#usize [b0, b1, b2, b3] = b := by
        apply array_eq_of_getElem?
        intro r hr
        have hr4 : r < 4 := by scalar_tac
        interval_cases r
        · simpa using hb0.symm
        · simpa using hb1.symm
        · simpa using hb2.symm
        · simpa using hb3.symm
      have hWordEq : core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = m := by
        rw [hArrEq]; exact u32_from_to_le_bytes m
      have hmLt : m.val < P24 := hCan st.2.val hi m hm
      have hNotGe : ¬ (m ≥ aspis_core.field.P) := by
        rw [← m31_P_val] at hmLt
        change ¬ (aspis_core.field.P.val ≤ m.val); omega
      obtain ⟨out', hout', hget'⟩ := array_update_getElem?_spec st.1 st.2 m (by scalar_tac)
      have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 :=
        usize_wrapping_add_val st.2 1#usize (by scalar_tac)
      refine ⟨(out', Std.Usize.wrapping_add st.2 1#usize), ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
      · simp only [lift, bind_ok]
        rw [array_index_usize_eq bs _ b0 hIdx0, bind_ok,
            array_index_usize_eq bs _ b1 hIdx1, bind_ok,
            array_index_usize_eq bs _ b2 hIdx2, bind_ok,
            array_index_usize_eq bs _ b3 hIdx3, bind_ok,
            hWordEq, ite_eq_right hNotGe, hout', bind_ok]
      · intro j hj
        rw [hget']
        by_cases hjeq : j = st.2.val
        · subst hjeq; simp [hm]
        · dsimp only at hj; rw [ite_eq_right hjeq]; exact hInv j (by omega))
    (fun st h0 => by
      have hi : st.2.val = 10 := by omega
      unfold decode_digest24_canonical_loop.body POSEIDON24_DIGEST_ELEMS
      have hNot : ¬ (st.2 < 10#usize) := by scalar_tac
      rw [ite_eq_right hNot]
      refine ⟨.Ok st.1, rfl, ?_⟩
      congr 1
      apply array_eq_of_getElem?
      intro k hk
      exact h0.2.2 k (by scalar_tac))
    10 (Array.repeat 10#usize aspis_core.field.M31.ZERO, 0#usize) ⟨by simp, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨res, hResLoop, rfl⟩ := hDec
  refine ⟨bs, hEncEq, ?_⟩
  unfold decode_digest24_canonical decode_digest24_canonical_loop
  exact hResLoop

/-! ## 3. Empty `IncrementalMerkleTree24`, Lane-24 Codec, and `AS2I` Genesis Lane Images -/

private theorem pair_empty_roots_24_all_lt :
    PAIR_EMPTY_ROOTS_24.val.all (fun d => d.val.all (fun m => decide (m.val < 2147483647))) = true := by
  unfold PAIR_EMPTY_ROOTS_24; decide

theorem pair_empty_roots_24_canonical (k : Nat) (_hk : k < 21) :
    ∀ d, PAIR_EMPTY_ROOTS_24.val[k]? = some d →
      ∀ j < 10, ∀ m, d.val[j]? = some m → m.val < P24 := by
  intro d hd j hj m hm
  have h1 := List.all_eq_true.mp pair_empty_roots_24_all_lt d (List.mem_of_getElem? hd)
  have h2 := List.all_eq_true.mp h1 m (List.mem_of_getElem? hm)
  exact of_decide_eq_true h2

private theorem empty_tree_24_frontier :
    ∃ f : Array Digest24Arr 20#usize,
      core.array.from_fn 20#usize
        IncrementalMerkleTree24.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110 () = .ok f ∧
      ∀ k < 20, f.val[k]? = PAIR_EMPTY_ROOTS_24.val[k]? := by
  have hSpec := core.array.from_fn.spec_stateless 20#usize
    IncrementalMerkleTree24.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110 ()
    (post := fun (k : Nat) (r : Array aspis_core.field.M31 10#usize × Unit) =>
      PAIR_EMPTY_ROOTS_24.val[k]? = some r.1 ∧ r.2 = ())
    (by
      intro i hi
      unfold IncrementalMerkleTree24.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110
        IncrementalMerkleTree24.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110.call_mut
      dsimp only
      have hlt : i.val < 21 := by scalar_tac
      obtain ⟨d, hd⟩ : ∃ d, PAIR_EMPTY_ROOTS_24.val[i.val]? = some d :=
        ⟨PAIR_EMPTY_ROOTS_24.val[i.val]'(by rw [PAIR_EMPTY_ROOTS_24.property]; exact hlt),
          List.getElem?_eq_getElem _⟩
      rw [array_index_usize_eq PAIR_EMPTY_ROOTS_24 i d hd, bind_ok]
      simp [WP.spec_ok, hd])
    (fun _ _ hr => hr.2)
  cases h : (core.array.from_fn 20#usize
      IncrementalMerkleTree24.empty.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM3110 ()).match with
  | ok f =>
    have hEq := Result.match.isOk.mp h
    rw [hEq, WP.spec_ok] at hSpec
    refine ⟨f, hEq, fun k hk => ?_⟩
    have hkF : k < f.val.length := by rw [f.property]; exact hk
    have hAt := (hSpec k hkF).1
    rw [List.getElem?_eq_getElem hkF, hAt]
  | vis e k =>
    have hEq := Result.match.isVis.mp h
    rw [hEq] at hSpec; simp at hSpec
  | div =>
    have hEq := Result.match.isDiv.mp h
    rw [hEq] at hSpec; simp at hSpec

theorem empty_tree_24_valid :
    ∃ t : IncrementalMerkleTree24,
      IncrementalMerkleTree24.empty = .ok t ∧
      IncrementalMerkleTree24.validate t = .ok (.Ok ()) ∧
      t.next_leaf_index = 0#u64 ∧
      (∀ k < 20, t.frontier.val[k]? = PAIR_EMPTY_ROOTS_24.val[k]?) ∧
      t.root = PAIR_EMPTY_ROOTS_24.val[20]'(by rw [PAIR_EMPTY_ROOTS_24.property]; decide) := by
  obtain ⟨f, hf, hfEq⟩ := empty_tree_24_frontier
  let r20 := PAIR_EMPTY_ROOTS_24.val[20]'(by rw [PAIR_EMPTY_ROOTS_24.property]; decide)
  have hr20 : PAIR_EMPTY_ROOTS_24.val[20]? = some r20 := List.getElem?_eq_getElem _
  let t : IncrementalMerkleTree24 := { next_leaf_index := 0#u64, root := r20, frontier := f }
  have hEmp : IncrementalMerkleTree24.empty = .ok t := by
    unfold IncrementalMerkleTree24.empty TREE_DEPTH_24
    rw [array_index_usize_eq PAIR_EMPTY_ROOTS_24 20#usize r20 hr20, bind_ok, hf, bind_ok]
  have hVal : IncrementalMerkleTree24.validate t = .ok (.Ok ()) := by
    unfold IncrementalMerkleTree24.validate
    have hCap : PAIR_CAPACITY_24 = .ok 1048576#u64 := by
      unfold PAIR_CAPACITY_24 TREE_DEPTH_24
      have hLt : (20#usize).val < (UScalarTy.U64).numBits := by rw [UScalarTy.U64_numBits_eq]; decide
      simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hLt, ↓reduceIte]
      rfl
    rw [hCap, bind_ok, ite_eq_right (by change ¬ ((0#u64 : U64) > 1048576#u64); decide)]
    have hRootCan : digest24_canonical r20 = .ok true :=
      digest24_canonical_of_lt r20 (pair_empty_roots_24_canonical 20 (by decide) r20 hr20)
    rw [hRootCan, bind_ok, ite_eq_left rfl]
    unfold IncrementalMerkleTree24.validate_loop
    have hVL := aeneas_loop_spec
      (fun l => IncrementalMerkleTree24.validate_loop.body 0#u64 r20 f l)
      (fun rem l => rem + l.val = 20 ∧ l.val ≤ 20)
      (fun r => r = .Ok ())
      (fun rem l hP => by
        have hl : l.val < 20 := by omega
        unfold IncrementalMerkleTree24.validate_loop.body TREE_DEPTH_24
        have hLt : l < 20#usize := by scalar_tac
        rw [ite_eq_left hLt]
        obtain ⟨d, hd⟩ : ∃ d, PAIR_EMPTY_ROOTS_24.val[l.val]? = some d :=
          ⟨PAIR_EMPTY_ROOTS_24.val[l.val]'(by rw [PAIR_EMPTY_ROOTS_24.property]; scalar_tac),
            List.getElem?_eq_getElem _⟩
        have hfL : f.val[l.val]? = some d := (hfEq l.val hl).trans hd
        rw [array_index_usize_eq f l d hfL, bind_ok]
        have hdCan : digest24_canonical d = .ok true :=
          digest24_canonical_of_lt d (pair_empty_roots_24_canonical l.val (by omega) d hd)
        rw [hdCan, bind_ok, ite_eq_left rfl]
        simp only [lift, bind_ok]
        have hShr : (Std.U64.wrapping_shr 0#u64 (UScalar.cast .U32 l) &&& 1#u64) = 0#u64 := by
          apply UScalar.eq_of_val_eq
          change ((BitVec.ushiftRight (0#u64).bv ((UScalar.cast .U32 l).val % 64)) &&& (1#u64).bv).toNat = 0
          simp
        rw [ite_eq_left hShr, array_index_usize_eq PAIR_EMPTY_ROOTS_24 l d hd, bind_ok,
            array_eq_refl_m31 d, bind_ok, ite_eq_right (by decide)]
        refine ⟨Std.Usize.wrapping_add l 1#usize, rfl, ?_⟩
        have hInc : (Std.Usize.wrapping_add l 1#usize).val = l.val + 1 :=
          usize_wrapping_add_val l 1#usize (by scalar_tac)
        omega)
      (fun l h0 => by
        have hl : l.val = 20 := by omega
        unfold IncrementalMerkleTree24.validate_loop.body TREE_DEPTH_24
        have hNot : ¬ (l < 20#usize) := by scalar_tac
        rw [ite_eq_right hNot, ite_eq_left rfl,
            array_index_usize_eq PAIR_EMPTY_ROOTS_24 20#usize r20 hr20, bind_ok,
            array_eq_refl_m31 r20, bind_ok, ite_eq_right (by decide)]
        exact ⟨.Ok (), rfl, rfl⟩)
      20 0#usize ⟨by simp, by decide⟩
    obtain ⟨res, hRes, rfl⟩ := hVL
    exact hRes
  exact ⟨t, hEmp, hVal, rfl, hfEq, rfl⟩

theorem tree_state_24_bytes_eq : TREE_STATE_24_BYTES = .ok 848#usize := by
  unfold TREE_STATE_24_BYTES TREE_DEPTH_24 POSEIDON24_DIGEST_BYTES
  rw [usize_add_ok 1#usize 20#usize 21#usize (by decide), bind_ok,
      usize_mul_ok 40#usize 21#usize 840#usize (by decide), bind_ok,
      usize_add_ok 8#usize 840#usize 848#usize (by decide)]

theorem lane_account_24_bytes_eq : LANE_ACCOUNT_24_BYTES = .ok 928#usize := by
  unfold LANE_ACCOUNT_24_BYTES
  rw [tree_state_24_bytes_eq, bind_ok]
  unfold LANE_HEADER_24_BYTES
  exact usize_add_ok 80#usize 848#usize 928#usize (by decide)

theorem master_policy_offset_eq : MASTER_POLICY_OFFSET = .ok 208#usize := by
  unfold MASTER_POLICY_OFFSET MASTER_IDENTITY_OFFSET POOL_V1_IDENTITY_BYTES
  exact usize_add_ok 64#usize 144#usize 208#usize (by decide)

theorem tree24_encode_decode_roundtrip (t : IncrementalMerkleTree24)
    (hVal : IncrementalMerkleTree24.validate t = .ok (.Ok ()))
    (hRootCan : ∀ j < 10, ∀ m, t.root.val[j]? = some m → m.val < P24)
    (hFrontCan : ∀ l < 20, ∀ d, t.frontier.val[l]? = some d →
      ∀ j < 10, ∀ m, d.val[j]? = some m → m.val < P24) :
    ∃ bs : Array U8 848#usize,
      IncrementalMerkleTree24.encode t = .ok bs ∧
      IncrementalMerkleTree24.decode (Array.to_slice bs) = .ok (.Ok t) := by
  obtain ⟨rootBs, hRootEnc, hRootDec⟩ := digest24_encode_decode_roundtrip t.root hRootCan
  have hFrontEnc : ∀ l < 20, ∀ d, t.frontier.val[l]? = some d →
      ∃ dBs : Array U8 40#usize,
        encode_digest24_canonical d = .ok dBs ∧
        decode_digest24_canonical dBs = .ok (.Ok d) :=
    fun l hl d hd => digest24_encode_decode_roundtrip d (hFrontCan l hl d hd)
  obtain ⟨s0, b0, s02, hIdx0, hCp0, hGet0⟩ :=
    array_splice_range_spec (Array.repeat 848#usize 0#u8) (core.num.U64.to_le_bytes t.next_leaf_index)
      0#usize 8#usize (by decide) (by decide) (by decide)
  obtain ⟨s1, b1, s12, hIdx1, hCp1, hGet1⟩ :=
    array_splice_range_spec (b0 s02) rootBs 8#usize 48#usize (by decide) (by decide) (by decide)
  have hLoop := aeneas_loop_spec
    (fun (st : Array U8 848#usize × Usize) =>
      IncrementalMerkleTree24.encode_loop.body t.frontier st.1 st.2)
    (fun rem st => rem + st.2.val = 20 ∧ st.2.val ≤ 20 ∧
      (∀ k < 8, st.1.val[k]? = (core.num.U64.to_le_bytes t.next_leaf_index).val[k]?) ∧
      (∀ k < 40, st.1.val[8 + k]? = rootBs.val[k]?) ∧
      (∀ j < st.2.val, ∀ d, t.frontier.val[j]? = some d →
        ∃ dBs : Array U8 40#usize,
          decode_digest24_canonical dBs = .ok (.Ok d) ∧
          ∀ k < 40, st.1.val[48 + 40 * j + k]? = dBs.val[k]?))
    (fun out =>
      (∀ k < 8, out.val[k]? = (core.num.U64.to_le_bytes t.next_leaf_index).val[k]?) ∧
      (∀ k < 40, out.val[8 + k]? = rootBs.val[k]?) ∧
      (∀ j < 20, ∀ d, t.frontier.val[j]? = some d →
        ∃ dBs : Array U8 40#usize,
          decode_digest24_canonical dBs = .ok (.Ok d) ∧
          ∀ k < 40, out.val[48 + 40 * j + k]? = dBs.val[k]?))
    (fun rem st hP => by
      obtain ⟨hRem, hLe, hN, hR, hF⟩ := hP
      have hl : st.2.val < 20 := by omega
      unfold IncrementalMerkleTree24.encode_loop.body TREE_DEPTH_24
      have hLt : st.2 < 20#usize := by scalar_tac
      rw [ite_eq_left hLt]
      obtain ⟨d, hd⟩ : ∃ d, t.frontier.val[st.2.val]? = some d :=
        ⟨t.frontier.val[st.2.val]'(by rw [t.frontier.property]; exact hl), List.getElem?_eq_getElem _⟩
      obtain ⟨dBs, hdEnc, hdDec⟩ := hFrontEnc st.2.val hl d hd
      set stOff := Std.Usize.wrapping_add 48#usize (Std.Usize.wrapping_mul 40#usize st.2)
      set enOff := Std.Usize.wrapping_add stOff 40#usize
      have hMulV : (Std.Usize.wrapping_mul 40#usize st.2).val = 40 * st.2.val := usize_wrapping_mul_val 40#usize st.2 (by scalar_tac)
      have hStV : stOff.val = 48 + 40 * st.2.val := by rw [usize_wrapping_add_val 48#usize _ (by rw [hMulV]; scalar_tac), hMulV]; scalar_tac
      have hEnV : enOff.val = 48 + 40 * st.2.val + 40 := by rw [usize_wrapping_add_val stOff 40#usize (by rw [hStV]; scalar_tac), hStV]; scalar_tac
      obtain ⟨sl, bl, sl2, hIdxL, hCpL, hGetL⟩ :=
        array_splice_range_spec st.1 dBs stOff enOff (by scalar_tac) (by scalar_tac) (by scalar_tac)
      refine ⟨(bl sl2, Std.Usize.wrapping_add st.2 1#usize), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [lift, bind_ok]
        change (do
          let (s1, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) st.1 { start := stOff, «end» := enOff }
          let a1 ← Array.index_usize t.frontier st.2
          let a2 ← encode_digest24_canonical a1
          let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Array.to_slice a2)
          ok (ControlFlow.cont (index_mut_back s3, Std.Usize.wrapping_add st.2 1#usize))) = _
        rw [hIdxL, bind_tc_ok]; dsimp only; rw [array_index_usize_eq t.frontier st.2 d hd, bind_tc_ok, hdEnc, bind_tc_ok, hCpL, bind_tc_ok]
      · dsimp only; have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := usize_wrapping_add_val st.2 1#usize (by scalar_tac)
        omega
      · dsimp only; have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := usize_wrapping_add_val st.2 1#usize (by scalar_tac)
        omega
      · intro k hk
        rw [hGetL, ite_eq_right (by scalar_tac)]; exact hN k hk
      · intro k hk
        rw [hGetL, ite_eq_right (by scalar_tac)]; exact hR k hk
      · intro j hj d' hd'
        dsimp only at hj; have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := usize_wrapping_add_val st.2 1#usize (by scalar_tac)
        by_cases hjeq : j = st.2.val
        · subst hjeq
          have hdEq : d' = d := Option.some.inj (hd'.symm.trans hd)
          subst hdEq
          refine ⟨dBs, hdDec, fun k hk => ?_⟩
          rw [hGetL, ite_eq_left (by scalar_tac)]
          have hSub : 48 + 40 * st.2.val + k - stOff.val = k := by omega
          rw [hSub]
        · obtain ⟨dBs', hDec', hAt'⟩ := hF j (by omega) d' hd'
          refine ⟨dBs', hDec', fun k hk => ?_⟩
          rw [hGetL, ite_eq_right (by scalar_tac)]
          exact hAt' k hk)
    (fun st h0 => by
      have hl : st.2.val = 20 := by omega
      unfold IncrementalMerkleTree24.encode_loop.body TREE_DEPTH_24
      have hNot : ¬ (st.2 < 20#usize) := by scalar_tac
      rw [ite_eq_right hNot]
      exact ⟨st.1, rfl, h0.2.2.1, h0.2.2.2.1, by simpa [hl] using h0.2.2.2.2⟩)
    20 (b1 s12, 0#usize)
    ⟨by simp, by scalar_tac,
     fun k hk => by rw [hGet1, ite_eq_right (by scalar_tac), hGet0, ite_eq_left (by scalar_tac)]; simp,
     fun k hk => by rw [hGet1, ite_eq_left (by scalar_tac)]; simp,
     fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨bs, hEncLoop, hBsN, hBsR, hBsF⟩ := hLoop
  have hEncEq : IncrementalMerkleTree24.encode t = .ok bs := by
    unfold IncrementalMerkleTree24.encode IncrementalMerkleTree24.encode_loop
    simp only [lift, bind_ok]; rw [hIdx0, bind_pair_ok, hCp0, bind_ok, hIdx1, bind_pair_ok, hRootEnc, bind_ok, hCp1, bind_ok]
    exact hEncLoop
  have hDecFront : decode_frontier (Array.to_slice bs) = .ok (.Ok t.frontier) := by
    unfold decode_frontier decode_frontier_loop
    have hFL := aeneas_loop_spec
      (fun (st : Array (Array aspis_core.field.M31 10#usize) 20#usize × Usize) =>
        decode_frontier_loop.body (Array.to_slice bs) st.1 st.2)
      (fun rem st => rem + st.2.val = 20 ∧ st.2.val ≤ 20 ∧
        ∀ j < st.2.val, st.1.val[j]? = t.frontier.val[j]?)
      (fun out => out = (t.frontier, 20#usize))
      (fun rem st hP => by
        obtain ⟨hRem, hLe, hInv⟩ := hP
        have hl : st.2.val < 20 := by omega
        unfold decode_frontier_loop.body TREE_DEPTH_24
        have hLt : st.2 < 20#usize := by scalar_tac
        rw [ite_eq_left hLt]
        obtain ⟨d, hd⟩ : ∃ d, t.frontier.val[st.2.val]? = some d :=
          ⟨t.frontier.val[st.2.val]'(by rw [t.frontier.property]; exact hl), List.getElem?_eq_getElem _⟩
        obtain ⟨dBs, hdDec, hdAt⟩ := hBsF st.2.val hl d hd
        set stOff := Std.Usize.wrapping_add 48#usize (Std.Usize.wrapping_mul 40#usize st.2)
        set enOff := Std.Usize.wrapping_add stOff 40#usize
        have hMulV : (Std.Usize.wrapping_mul 40#usize st.2).val = 40 * st.2.val := usize_wrapping_mul_val 40#usize st.2 (by scalar_tac)
        have hStV : stOff.val = 48 + 40 * st.2.val := by rw [usize_wrapping_add_val 48#usize _ (by rw [hMulV]; scalar_tac), hMulV]; scalar_tac
        have hEnV : enOff.val = 48 + 40 * st.2.val + 40 := by rw [usize_wrapping_add_val stOff 40#usize (by rw [hStV]; scalar_tac), hStV]; scalar_tac
        have hSliceEq : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
            (Array.to_slice bs) { start := stOff, «end» := enOff } = .ok (Array.to_slice dBs) :=
          slice_index_range_eq bs dBs stOff enOff (by scalar_tac) (by scalar_tac) (by scalar_tac)
            (fun k hk => by rw [hStV]; exact hdAt k hk)
        have hRawCp :
            core.slice.Slice.copy_from_slice core.marker.CopyU8
              (Array.to_slice_mut (Array.repeat 40#usize 0#u8)).1 (Array.to_slice dBs) =
              .ok (Array.to_slice dBs) := by
          unfold core.slice.Slice.copy_from_slice Array.to_slice_mut
          have hL : (Array.to_slice (Array.repeat 40#usize 0#u8)).len = (Array.to_slice dBs).len := by
            apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice]
          rw [ite_eq_left hL]
        have hBackEq : (Array.to_slice_mut (Array.repeat 40#usize 0#u8)).2 (Array.to_slice dBs) = dBs := by
          unfold Array.to_slice_mut
          apply array_eq_of_val_eq
          simp [Array.to_slice]
        obtain ⟨fr', hfr', hgetFr⟩ := array_update_getElem?_spec st.1 st.2 d hl
        refine ⟨(fr', Std.Usize.wrapping_add st.2 1#usize), ?_, ?_, ?_, ?_⟩
        · simp only [lift, bind_ok]
          change (do
            let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
              (Array.to_slice bs) { start := stOff, «end» := enOff }
            let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8
              (Array.to_slice_mut (Array.repeat 40#usize 0#u8)).1 s2
            let raw1 := (Array.to_slice_mut (Array.repeat 40#usize 0#u8)).2 s3
            let r ← decode_digest24_canonical raw1
            match r with
            | .Ok d0 =>
              let a ← Array.update st.1 st.2 d0
              ok (ControlFlow.cont (a, Std.Usize.wrapping_add st.2 1#usize))
            | .Err _ => ok (ControlFlow.done (st.1, st.2))) = _
          rw [hSliceEq, bind_tc_ok, hRawCp, bind_tc_ok]; dsimp only; rw [hBackEq, hdDec, bind_tc_ok]; dsimp only; rw [hfr', bind_tc_ok]
        · dsimp only; have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := usize_wrapping_add_val st.2 1#usize (by scalar_tac)
          omega
        · dsimp only; have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := usize_wrapping_add_val st.2 1#usize (by scalar_tac)
          omega
        · intro j hj
          have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := usize_wrapping_add_val st.2 1#usize (by scalar_tac)
          rw [hgetFr]
          by_cases hjeq : j = st.2.val
          · subst hjeq; simp [hd]
          · dsimp only at hj; rw [ite_eq_right hjeq]; exact hInv j (by omega))
      (fun st h0 => by
        have hl : st.2.val = 20 := by omega
        unfold decode_frontier_loop.body TREE_DEPTH_24
        have hNot : ¬ (st.2 < 20#usize) := by scalar_tac
        rw [ite_eq_right hNot]
        refine ⟨(st.1, st.2), rfl, ?_⟩
        ext1
        · apply array_eq_of_getElem?; intro k hk; exact h0.2.2 k (by scalar_tac)
        · exact UScalar.eq_of_val_eq hl)
      20 (Array.repeat 20#usize (Array.repeat 10#usize aspis_core.field.M31.ZERO), 0#usize)
      ⟨by simp, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain ⟨out, hOut, rfl⟩ := hFL
    dsimp only; rw [hOut, bind_ok]
    unfold TREE_DEPTH_24
    simp
  refine ⟨bs, hEncEq, ?_⟩
  unfold IncrementalMerkleTree24.decode
  have hTreeLen : TREE_STATE_24_BYTES = .ok 848#usize := tree_state_24_bytes_eq
  rw [hTreeLen, bind_ok]
  have hSLen : (Array.to_slice bs).len = 848#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice]
  rw [ite_eq_right (by simp [hSLen])]
  have hS0 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 0#usize, «end» := 8#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes t.next_leaf_index)) :=
    slice_index_range_eq bs (core.num.U64.to_le_bytes t.next_leaf_index) 0#usize 8#usize
      (by decide) (by decide) (by decide) (fun k hk => by simpa using hBsN k hk)
  have hS1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 8#usize, «end» := 48#usize } = .ok (Array.to_slice rootBs) :=
    slice_index_range_eq bs rootBs 8#usize 48#usize (by decide) (by decide) (by decide) hBsR
  rw [hS0, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [core.result.Result.map_err, try_branch_ok, bind_ok, lift, u64_from_to_le_bytes]
  rw [hS1, bind_ok, try_from_shared_array_to_slice, bind_ok]
  simp only [try_branch_ok, bind_ok]
  rw [hRootDec, bind_ok, try_branch_ok, bind_ok]; dsimp only; rw [hDecFront, bind_ok, try_branch_ok, bind_ok]; dsimp only
  have hEqT : ({ next_leaf_index := t.next_leaf_index, root := t.root, frontier := t.frontier } :
      IncrementalMerkleTree24) = t := by cases t; rfl
  rw [hEqT, hVal, bind_ok, try_branch_ok, bind_ok]

theorem lane24_encode_decode_roundtrip (lane : PairForestLaneState24)
    (hId : lane.lane_id.val < 8)
    (hMasterNe : lane.master ≠ Array.repeat 32#usize 0#u8)
    (hVal : IncrementalMerkleTree24.validate lane.tree = .ok (.Ok ()))
    (hRootCan : ∀ j < 10, ∀ m, lane.tree.root.val[j]? = some m → m.val < P24)
    (hFrontCan : ∀ l < 20, ∀ d, lane.tree.frontier.val[l]? = some d →
      ∀ j < 10, ∀ m, d.val[j]? = some m → m.val < P24) :
    ∃ bs : Array U8 928#usize,
      PairForestLaneState24.encode lane = .ok bs ∧
      PairForestLaneState24.decode (Array.to_slice bs) = .ok (.Ok lane) := by
  obtain ⟨tBs, htEnc, htDec⟩ := tree24_encode_decode_roundtrip lane.tree hVal hRootCan hFrontCan
  obtain ⟨s0, b0, s02, hIdx0, hCp0, hGet0⟩ :=
    array_splice_range_spec (Array.repeat 928#usize 0#u8) MAGIC_LANE_24 0#usize 8#usize
      (by decide) (by decide) (by decide)
  obtain ⟨o2, ho2, hGet2⟩ := array_update_getElem?_spec (b0 s02) 8#usize LANE_ACCOUNT_24_VERSION (by decide)
  obtain ⟨o3, ho3, hGet3⟩ := array_update_getElem?_spec o2 9#usize lane.lane_id (by decide)
  obtain ⟨o4, ho4, hGet4⟩ := array_update_getElem?_spec o3 10#usize lane.bump (by decide)
  obtain ⟨s3, b3, s32, hIdx3, hCp3, hGet5⟩ :=
    array_splice_range_spec o4 lane.master 40#usize 72#usize (by decide) (by decide) (by decide)
  obtain ⟨s6, b6, s62, hIdx6, hCp6, hGet6⟩ :=
    array_splice_from_spec (b3 s32) tBs LANE_HEADER_24_BYTES (by unfold LANE_HEADER_24_BYTES; scalar_tac) (by unfold LANE_HEADER_24_BYTES; scalar_tac)
  set bs := b6 s62
  have hEncEq : PairForestLaneState24.encode lane = .ok bs := by
    unfold PairForestLaneState24.encode
    simp only [lift, bind_ok]; rw [hIdx0, bind_pair_ok, hCp0, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok, hIdx3, bind_pair_ok, hCp3, bind_ok, hIdx6, bind_pair_ok, htEnc, bind_ok, hCp6, bind_ok]
  have hZero29 : ∀ k < 29, bs.val[11 + k]? = (Array.repeat 29#usize 0#u8).val[k]? := by
    intro k hk
    rw [hGet6, ite_eq_right (by unfold LANE_HEADER_24_BYTES; scalar_tac),
        hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
        hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac),
        hGet0, ite_eq_right (by scalar_tac)]
    rw [array_repeat_getElem? 928#usize 0#u8 (11 + k) (by scalar_tac), array_repeat_getElem? 29#usize 0#u8 k (by scalar_tac)]
  have hZero8 : ∀ k < 8, bs.val[72 + k]? = (Array.repeat 8#usize 0#u8).val[k]? := by
    intro k hk
    rw [hGet6, ite_eq_right (by unfold LANE_HEADER_24_BYTES; scalar_tac),
        hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
        hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac),
        hGet0, ite_eq_right (by scalar_tac)]
    rw [array_repeat_getElem? 928#usize 0#u8 (72 + k) (by scalar_tac), array_repeat_getElem? 8#usize 0#u8 k (by scalar_tac)]
  refine ⟨bs, hEncEq, ?_⟩
  unfold PairForestLaneState24.decode
  have hLaneLen : LANE_ACCOUNT_24_BYTES = .ok 928#usize := lane_account_24_bytes_eq
  rw [hLaneLen, bind_ok]
  have hSLen : (Array.to_slice bs).len = 928#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice]
  rw [ite_eq_right (by simp [hSLen])]
  have hSMagic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 0#usize, «end» := 8#usize } = .ok (Array.to_slice MAGIC_LANE_24) :=
    slice_index_range_eq bs MAGIC_LANE_24 0#usize 8#usize (by decide) (by decide) (by decide)
      (fun k hk => by
        rw [show (0#usize).val + k = k by scalar_tac, hGet6, ite_eq_right (by unfold LANE_HEADER_24_BYTES; scalar_tac),
            hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
            hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac),
            hGet0, ite_eq_left (by scalar_tac)]; simp)
  rw [hSMagic, bind_ok]
  have hMagicNe : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqArray 8#usize core.cmp.PartialEqU8)
      (Array.to_slice MAGIC_LANE_24) MAGIC_LANE_24 = .ok false :=
    slice_array_ne_refl_u8 MAGIC_LANE_24
  rw [hMagicNe, bind_ok, ite_eq_right (by decide)]
  have hB8 : bs.val[8]? = some LANE_ACCOUNT_24_VERSION := by
    rw [hGet6, ite_eq_right (by unfold LANE_HEADER_24_BYTES; scalar_tac),
        hGet5, ite_eq_right (by decide), hGet4, ite_eq_right (by decide),
        hGet3, ite_eq_right (by decide), hGet2, ite_eq_left (by scalar_tac)]
  rw [slice_index_usize_eq (Array.to_slice bs) 8#usize LANE_ACCOUNT_24_VERSION (by simpa [Array.to_slice] using hB8), bind_ok, ite_eq_right (by simp)]
  have hS1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 11#usize, «end» := 40#usize } =
      .ok (Array.to_slice (Array.repeat 29#usize 0#u8)) :=
    slice_index_range_eq bs (Array.repeat 29#usize 0#u8) 11#usize 40#usize
      (by decide) (by decide) (by decide) hZero29
  rw [hS1, bind_ok]; dsimp only; rw [slice_array_ne_refl_u8, bind_ok, ite_eq_right (by decide)]
  have hS2 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 72#usize, «end» := 80#usize } =
      .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) :=
    slice_index_range_eq bs (Array.repeat 8#usize 0#u8) 72#usize 80#usize
      (by decide) (by decide) (by decide) hZero8
  rw [hS2, bind_ok, slice_array_ne_refl_u8, bind_ok, ite_eq_right (by decide)]
  have hB9 : bs.val[9]? = some lane.lane_id := by
    rw [hGet6, ite_eq_right (by unfold LANE_HEADER_24_BYTES; scalar_tac),
        hGet5, ite_eq_right (by decide), hGet4, ite_eq_right (by decide),
        hGet3, ite_eq_left (by scalar_tac)]
  have hB10 : bs.val[10]? = some lane.bump := by
    rw [hGet6, ite_eq_right (by unfold LANE_HEADER_24_BYTES; scalar_tac),
        hGet5, ite_eq_right (by decide), hGet4, ite_eq_left (by scalar_tac)]
  rw [slice_index_usize_eq (Array.to_slice bs) 9#usize lane.lane_id (by simpa [Array.to_slice] using hB9), bind_ok,
      slice_index_usize_eq (Array.to_slice bs) 10#usize lane.bump (by simpa [Array.to_slice] using hB10), bind_ok]
  simp only [lift, bind_ok]
  have hNotGe : ¬ (core.convert.num.FromUsizeU8.from lane.lane_id ≥ LANE_COUNT_24) := by
    unfold LANE_COUNT_24
    have hv : (core.convert.num.FromUsizeU8.from lane.lane_id).val = lane.lane_id.val := by scalar_tac
    change ¬ (8 ≤ (core.convert.num.FromUsizeU8.from lane.lane_id).val); omega
  rw [ite_eq_right hNotGe]
  have hS3 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice lane.master) :=
    slice_index_range_eq bs lane.master 40#usize 72#usize (by decide) (by decide) (by decide)
      (fun k hk => by
        rw [hGet6, ite_eq_right (by unfold LANE_HEADER_24_BYTES; scalar_tac),
            hGet5, ite_eq_left (by scalar_tac)]; simp)
  have hS4 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (Array.to_slice bs) { start := LANE_HEADER_24_BYTES } = .ok (Array.to_slice tBs) :=
    slice_index_from_eq bs tBs LANE_HEADER_24_BYTES (by unfold LANE_HEADER_24_BYTES; scalar_tac) (by unfold LANE_HEADER_24_BYTES; scalar_tac)
      (fun k hk => by rw [hGet6, ite_eq_left (by unfold LANE_HEADER_24_BYTES; scalar_tac)]; simp)
  rw [hS3, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok]
  rw [array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact hMasterNe),
      hS4, bind_ok, htDec, bind_ok]
  simp only [try_branch_ok, bind_ok]

/-! ## 4. Master-v1 Encode / Decode Round-Trip on Frozen `d9243c1d` -/

theorem pool_identity_v1_encode_decode_roundtrip (id : PoolIdentityV1)
    (hAsset : id.asset_id.val < P24) :
    ∃ bs : Array U8 144#usize,
      encode_pool_identity_v1 id = .ok bs ∧
      decode_pool_identity_v1 (Array.to_slice bs) = .ok (.Ok id) := by
  obtain ⟨s0, b0, s02, hIdx0, hCp0, hGet0⟩ :=
    array_splice_to_spec (Array.repeat 144#usize 0#u8) POOL_V1_IDENTITY_MAGIC 4#usize (by decide) (by decide)
  obtain ⟨o2, ho2, hGet2⟩ := array_update_getElem?_spec (b0 s02) 4#usize POOL_V1_IDENTITY_VERSION (by decide)
  obtain ⟨s3, b3, s32, hIdx3, hCp3, hGet3⟩ :=
    array_splice_range_spec o2 id.pool 8#usize 40#usize (by decide) (by decide) (by decide)
  obtain ⟨s6, b6, s62, hIdx6, hCp6, hGet4⟩ :=
    array_splice_range_spec (b3 s32) id.asset_mint 40#usize 72#usize (by decide) (by decide) (by decide)
  obtain ⟨s9, b9, s92, hIdx9, hCp9, hGet5⟩ :=
    array_splice_range_spec (b6 s62) id.token_program 72#usize 104#usize (by decide) (by decide) (by decide)
  have hAssetLe : aspis_core.field.M31.to_le_bytes id.asset_id = .ok (core.num.U32.to_le_bytes id.asset_id) := by
    unfold aspis_core.field.M31.to_le_bytes; rfl
  obtain ⟨s12, b12, s122, hIdx12, hCp12, hGet6⟩ :=
    array_splice_range_spec (b9 s92) (core.num.U32.to_le_bytes id.asset_id) 104#usize 108#usize
      (by decide) (by decide) (by decide)
  obtain ⟨s15, b15, s152, hIdx15, hCp15, hGet7⟩ :=
    array_splice_range_spec (b12 s122) id.deployment_domain 112#usize 144#usize
      (by decide) (by decide) (by decide)
  set bs := b15 s152
  have hEnc : encode_pool_identity_v1 id = .ok bs := by
    unfold encode_pool_identity_v1
    simp only [lift, bind_ok]; rw [hIdx0, bind_pair_ok, hCp0, bind_ok, ho2, bind_ok, hIdx3, bind_pair_ok, hCp3, bind_ok, hIdx6, bind_pair_ok, hCp6, bind_ok, hIdx9, bind_pair_ok, hCp9, bind_ok, hIdx12, bind_pair_ok, hAssetLe, bind_ok, hCp12, bind_ok, hIdx15, bind_pair_ok, hCp15, bind_ok]
  refine ⟨bs, hEnc, ?_⟩
  unfold decode_pool_identity_v1
  have hLen : (Array.to_slice bs).len = POOL_V1_IDENTITY_BYTES := by
    apply UScalar.eq_of_val_eq; unfold POOL_V1_IDENTITY_BYTES; simp [Slice.len, Array.to_slice]
  rw [ite_eq_right (by simp [hLen])]
  have hMagicS : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice bs) { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_IDENTITY_MAGIC) :=
    slice_index_to_eq bs POOL_V1_IDENTITY_MAGIC 4#usize (by decide) (by decide) (fun k hk => by
      rw [hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac),
          hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac),
          hGet0, ite_eq_left (by scalar_tac)])
  have hMagicFull : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      POOL_V1_IDENTITY_MAGIC () = .ok (Array.to_slice POOL_V1_IDENTITY_MAGIC) := rfl
  rw [hMagicS, bind_ok, hMagicFull, bind_ok, slice_ne_refl_u8, bind_ok, ite_eq_right (by decide)]
  have hV4 : bs.val[4]? = some POOL_V1_IDENTITY_VERSION := by
    rw [hGet7, ite_eq_right (by decide), hGet6, ite_eq_right (by decide), hGet5, ite_eq_right (by decide),
        hGet4, ite_eq_right (by decide), hGet3, ite_eq_right (by decide), hGet2, ite_eq_left (by scalar_tac)]
  rw [slice_index_usize_eq (Array.to_slice bs) 4#usize POOL_V1_IDENTITY_VERSION (by simpa [Array.to_slice] using hV4), bind_ok, ite_eq_right (by simp)]
  have hZ3 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 5#usize, «end» := 8#usize } =
      .ok (Array.to_slice (Array.repeat 3#usize 0#u8)) :=
    slice_index_range_eq bs (Array.repeat 3#usize 0#u8) 5#usize 8#usize (by decide) (by decide) (by decide)
      (fun k hk => by
        rw [hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac),
            hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac),
            hGet0, ite_eq_right (by scalar_tac)]
        rw [array_repeat_getElem? 144#usize 0#u8 _ (by scalar_tac), array_repeat_getElem? 3#usize 0#u8 k (by scalar_tac)])
  have hZ4 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 108#usize, «end» := 112#usize } =
      .ok (Array.to_slice (Array.repeat 4#usize 0#u8)) :=
    slice_index_range_eq bs (Array.repeat 4#usize 0#u8) 108#usize 112#usize (by decide) (by decide) (by decide)
      (fun k hk => by
        rw [hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac),
            hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac),
            hGet0, ite_eq_right (by scalar_tac)]
        rw [array_repeat_getElem? 144#usize 0#u8 _ (by scalar_tac), array_repeat_getElem? 4#usize 0#u8 k (by scalar_tac)])
  have hZ3Full : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      (Array.repeat 3#usize 0#u8) () = .ok (Array.to_slice (Array.repeat 3#usize 0#u8)) := rfl
  have hZ4Full : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      (Array.repeat 4#usize 0#u8) () = .ok (Array.to_slice (Array.repeat 4#usize 0#u8)) := rfl
  rw [hZ3, bind_ok]; dsimp only; rw [hZ3Full, bind_ok, slice_ne_refl_u8, bind_ok, ite_eq_right (by decide), hZ4, bind_ok, hZ4Full, bind_ok, slice_ne_refl_u8, bind_ok, ite_eq_right (by decide)]
  have hSAsset : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 104#usize, «end» := 108#usize } =
      .ok (Array.to_slice (core.num.U32.to_le_bytes id.asset_id)) :=
    slice_index_range_eq bs (core.num.U32.to_le_bytes id.asset_id) 104#usize 108#usize
      (by decide) (by decide) (by decide) (fun k hk => by
        rw [hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_left (by scalar_tac)]; simp)
  have hSPool : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice id.pool) :=
    slice_index_range_eq bs id.pool 8#usize 40#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac),
          hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_left (by scalar_tac)]; simp)
  have hSMint : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice id.asset_mint) :=
    slice_index_range_eq bs id.asset_mint 40#usize 72#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac),
          hGet4, ite_eq_left (by scalar_tac)]; simp)
  have hSTok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 72#usize, «end» := 104#usize } = .ok (Array.to_slice id.token_program) :=
    slice_index_range_eq bs id.token_program 72#usize 104#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_left (by scalar_tac)]; simp)
  have hSDom : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 112#usize, «end» := 144#usize } = .ok (Array.to_slice id.deployment_domain) :=
    slice_index_range_eq bs id.deployment_domain 112#usize 144#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet7, ite_eq_left (by scalar_tac)]; simp)
  have hNotGe : ¬ (id.asset_id ≥ aspis_core.field.P) := by
    rw [← m31_P_val] at hAsset
    change ¬ (aspis_core.field.P.val ≤ id.asset_id.val); omega
  rw [hSAsset, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [core.result.Result.unwrap, lift, bind_ok, u32_from_to_le_bytes]
  rw [ite_eq_right hNotGe, hSPool, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [bind_ok]
  rw [hSMint, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [bind_ok]
  rw [hSTok, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [bind_ok]
  rw [hSDom, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [bind_ok]

theorem verifier_policy_v1_encode_decode_roundtrip (pol : VerifierPolicyV1)
    (hVal : validate_verifier_policy_v1 pol = .ok (.Ok ())) :
    ∃ bs : Array U8 104#usize,
      encode_verifier_policy_v1 pol = .ok (.Ok bs) ∧
      decode_verifier_policy_v1 (Array.to_slice bs) = .ok (.Ok pol) := by
  obtain ⟨s0, b0, s02, hIdx0, hCp0, hGet0⟩ :=
    array_splice_to_spec (Array.repeat 104#usize 0#u8) POOL_V1_VERIFIER_POLICY_MAGIC 4#usize (by decide) (by decide)
  obtain ⟨o2, ho2, hGet2⟩ := array_update_getElem?_spec (b0 s02) 4#usize POOL_V1_VERIFIER_POLICY_VERSION (by decide)
  obtain ⟨o3, ho3, hGet3⟩ := array_update_getElem?_spec o2 5#usize pol.flags (by decide)
  obtain ⟨s3, b3, s32, hIdx3, hCp3, hGet4⟩ :=
    array_splice_range_spec o3 pol.registry_program 8#usize 40#usize (by decide) (by decide) (by decide)
  obtain ⟨s6, b6, s62, hIdx6, hCp6, hGet5⟩ :=
    array_splice_range_spec (b3 s32) pol.registry_authority 40#usize 72#usize (by decide) (by decide) (by decide)
  obtain ⟨s9, b9, s92, hIdx9, hCp9, hGet6⟩ :=
    array_splice_range_spec (b6 s62) pol.policy_binding 72#usize 104#usize (by decide) (by decide) (by decide)
  set bs := b9 s92
  have hEnc : encode_verifier_policy_v1 pol = .ok (.Ok bs) := by
    unfold encode_verifier_policy_v1
    rw [hVal, bind_ok, try_branch_ok, bind_ok]
    simp only [lift, bind_ok]; rw [hIdx0, bind_pair_ok, hCp0, bind_ok, ho2, bind_ok, ho3, bind_ok, hIdx3, bind_pair_ok, hCp3, bind_ok, hIdx6, bind_pair_ok, hCp6, bind_ok, hIdx9, bind_pair_ok, hCp9, bind_ok]
  refine ⟨bs, hEnc, ?_⟩
  unfold decode_verifier_policy_v1
  have hLen : (Array.to_slice bs).len = POOL_V1_VERIFIER_POLICY_BYTES := by
    apply UScalar.eq_of_val_eq; unfold POOL_V1_VERIFIER_POLICY_BYTES; simp [Slice.len, Array.to_slice]
  rw [ite_eq_right (by simp [hLen])]
  have hMagicS : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice bs) { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_VERIFIER_POLICY_MAGIC) :=
    slice_index_to_eq bs POOL_V1_VERIFIER_POLICY_MAGIC 4#usize (by decide) (by decide) (fun k hk => by
      rw [hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
          hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac), hGet0, ite_eq_left (by scalar_tac)])
  have hMagicFull : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      POOL_V1_VERIFIER_POLICY_MAGIC () = .ok (Array.to_slice POOL_V1_VERIFIER_POLICY_MAGIC) := rfl
  rw [hMagicS, bind_ok, hMagicFull, bind_ok, slice_ne_refl_u8, bind_ok, ite_eq_right (by decide)]
  have hV4 : bs.val[4]? = some POOL_V1_VERIFIER_POLICY_VERSION := by
    rw [hGet6, ite_eq_right (by decide), hGet5, ite_eq_right (by decide), hGet4, ite_eq_right (by decide),
        hGet3, ite_eq_right (by decide), hGet2, ite_eq_left (by scalar_tac)]
  rw [slice_index_usize_eq (Array.to_slice bs) 4#usize POOL_V1_VERIFIER_POLICY_VERSION (by simpa [Array.to_slice] using hV4), bind_ok, ite_eq_right (by simp)]
  have hZ2 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 6#usize, «end» := 8#usize } =
      .ok (Array.to_slice (Array.repeat 2#usize 0#u8)) :=
    slice_index_range_eq bs (Array.repeat 2#usize 0#u8) 6#usize 8#usize (by decide) (by decide) (by decide)
      (fun k hk => by
        rw [hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
            hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac), hGet0, ite_eq_right (by scalar_tac)]
        rw [array_repeat_getElem? 104#usize 0#u8 _ (by scalar_tac), array_repeat_getElem? 2#usize 0#u8 k (by scalar_tac)])
  have hZ2Full : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      (Array.repeat 2#usize 0#u8) () = .ok (Array.to_slice (Array.repeat 2#usize 0#u8)) := rfl
  rw [hZ2, bind_ok]; dsimp only; rw [hZ2Full, bind_ok, slice_ne_refl_u8, bind_ok, ite_eq_right (by decide)]
  have hF5 : bs.val[5]? = some pol.flags := by
    rw [hGet6, ite_eq_right (by decide), hGet5, ite_eq_right (by decide), hGet4, ite_eq_right (by decide),
        hGet3, ite_eq_left (by scalar_tac)]
  have hSReg : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice pol.registry_program) :=
    slice_index_range_eq bs pol.registry_program 8#usize 40#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_left (by scalar_tac)]; simp)
  have hSAuth : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice pol.registry_authority) :=
    slice_index_range_eq bs pol.registry_authority 40#usize 72#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_left (by scalar_tac)]; simp)
  have hSBind : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 72#usize, «end» := 104#usize } = .ok (Array.to_slice pol.policy_binding) :=
    slice_index_range_eq bs pol.policy_binding 72#usize 104#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet6, ite_eq_left (by scalar_tac)]; simp)
  rw [slice_index_usize_eq (Array.to_slice bs) 5#usize pol.flags (by simpa [Array.to_slice] using hF5), bind_ok,
      hSReg, bind_ok, try_from_array_to_slice, bind_ok, unwrap_ok, bind_ok,
      hSAuth, bind_ok, try_from_array_to_slice, bind_ok, unwrap_ok, bind_ok,
      hSBind, bind_ok, try_from_array_to_slice, bind_ok, unwrap_ok, bind_ok]
  have hPolEq : VerifierPolicyV1.mk pol.flags pol.registry_program
      pol.registry_authority pol.policy_binding = pol := by cases pol; rfl
  rw [hPolEq, hVal, bind_ok, try_branch_ok, bind_ok]

private theorem any_nonzero_byte_of_zeros (s : Slice U8)
    (hZ : ∀ k < s.val.length, s.val[k]? = some 0#u8) :
    any_nonzero_byte s = .ok false := by
  unfold any_nonzero_byte any_nonzero_byte_loop
  have hL := aeneas_loop_spec
    (fun idx => any_nonzero_byte_loop.body s idx)
    (fun rem idx => rem + idx.val = s.val.length ∧ idx.val ≤ s.val.length)
    (fun b => b = false)
    (fun rem idx hP => by
      have hi : idx.val < s.val.length := by omega
      unfold any_nonzero_byte_loop.body
      have hLt : idx < s.len := by change idx.val < s.val.length; exact hi
      rw [ite_eq_left hLt, slice_index_usize_eq s idx 0#u8 (hZ idx.val hi), bind_ok, ite_eq_right (by decide)]
      refine ⟨Std.Usize.wrapping_add idx 1#usize, by simp [lift, bind_ok], ?_⟩
      have hBnd : s.val.length ≤ Usize.max := s.property
      have hInc : (Std.Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        have hSz : Usize.max + 1 = UScalar.size .Usize := usize_max_succ_eq_size
        exact Nat.mod_eq_of_lt (by scalar_tac)
      omega)
    (fun idx h0 => by
      have hi : idx.val = s.val.length := by omega
      unfold any_nonzero_byte_loop.body
      have hNot : ¬ (idx < s.len) := by change ¬ (idx.val < s.val.length); omega
      rw [ite_eq_right hNot]; exact ⟨false, rfl, rfl⟩)
    s.val.length 0#usize ⟨by simp, Nat.zero_le _⟩
  obtain ⟨b, hb, rfl⟩ := hL
  exact hb

theorem master_v1_encode_decode_roundtrip (m : PoolV1PairForestMasterV1)
    (hVal : validate_master m = .ok (.Ok ()))
    (hPolVal : validate_verifier_policy_v1 m.verifier_policy = .ok (.Ok ()))
    (hAsset : m.identity.asset_id.val < P24) :
    ∃ bs : Array U8 384#usize,
      encode_pool_v1_pair_forest_master_v1 m = .ok (.Ok bs) ∧
      decode_pool_v1_pair_forest_master_v1 (Array.to_slice bs) = .ok (.Ok m) := by
  obtain ⟨idBs, hIdEnc, hIdDec⟩ := pool_identity_v1_encode_decode_roundtrip m.identity hAsset
  obtain ⟨polBs, hPolEnc, hPolDec⟩ := verifier_policy_v1_encode_decode_roundtrip m.verifier_policy hPolVal
  have hFmt : ∃ fmt : Array U8 32#usize, POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING = .ok fmt := by
    unfold POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING
    exact ⟨_, by simp only [lift, bind_ok]; rfl⟩
  obtain ⟨fmt, hFmtEq⟩ := hFmt
  have hPolOff : MASTER_POLICY_OFFSET = .ok 208#usize := master_policy_offset_eq
  obtain ⟨s0, b0, s02, hIdx0, hCp0, hGet0⟩ :=
    array_splice_to_spec (Array.repeat 384#usize 0#u8) POOL_V1_PAIR_FOREST_MASTER_MAGIC 4#usize (by decide) (by decide)
  obtain ⟨o2, ho2, hGet2⟩ := array_update_getElem?_spec (b0 s02) 4#usize POOL_V1_PAIR_FOREST_MASTER_VERSION (by decide)
  obtain ⟨o3, ho3, hGet3⟩ := array_update_getElem?_spec o2 5#usize
    (UScalar.cast .U8 POOL_V1_PAIR_FOREST_LANE_COUNT) (by decide)
  obtain ⟨o4, ho4, hGet4⟩ := array_update_getElem?_spec o3 6#usize POOL_V1_DIGEST_ENCODING_VERSION (by decide)
  obtain ⟨o5, ho5, hGet5⟩ := array_update_getElem?_spec o4 7#usize m.bump (by decide)
  obtain ⟨s3, b3, s32, hIdx3, hCp3, hGet6⟩ :=
    array_splice_range_spec o5 fmt 8#usize 40#usize (by decide) (by decide) (by decide)
  obtain ⟨s6, b6, s62, hIdx6, hCp6, hGet7⟩ :=
    array_splice_range_spec (b3 s32) (core.num.U64.to_le_bytes m.next_checkpoint_sequence)
      MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET; scalar_tac) (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac) (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET; scalar_tac)
  obtain ⟨o8, ho8, hGet8⟩ := array_update_getElem?_spec (b6 s62) MASTER_INITIALIZED_MASK_OFFSET
    m.initialized_lane_mask (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac)
  obtain ⟨o9, ho9, hGet9⟩ := array_update_getElem?_spec o8 MASTER_HAS_CHECKPOINT_OFFSET
    (core.convert.num.FromU8Bool.from m.has_checkpoint) (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac)
  obtain ⟨s9, b9, s92, hIdx9, hCp9, hGet10⟩ :=
    array_splice_range_spec o9 idBs MASTER_IDENTITY_OFFSET 208#usize (by unfold MASTER_IDENTITY_OFFSET; scalar_tac) (by scalar_tac) (by unfold MASTER_IDENTITY_OFFSET; scalar_tac)
  obtain ⟨s12, b12, s122, hIdx12, hCp12, hGet11⟩ :=
    array_splice_range_spec (b9 s92) polBs 208#usize 312#usize (by decide) (by decide) (by decide)
  set o11 := b12 s122
  have hIterInit :
      ∃ iter0,
        (do
          let i3 ← core.slice.Slice.iter (Array.to_slice m.last_checkpoint_lane_sequences)
          core.iter.traits.iterator.Iterator.enumerate.trait_default
            (core.iter.traits.iterator.IteratorSliceIter U64) i3) = .ok iter0 ∧
        iter0.count = 0#usize ∧
        iter0.iter = ⟨Array.to_slice m.last_checkpoint_lane_sequences, 0⟩ := by
    refine ⟨{ iter := ⟨Array.to_slice m.last_checkpoint_lane_sequences, 0⟩, count := 0#usize }, ?_, rfl, rfl⟩
    unfold core.slice.Slice.iter core.iter.traits.iterator.Iterator.enumerate.trait_default; rw [bind_tc_ok]; rfl
  obtain ⟨iter0, hIter0, hCnt0, hIt0⟩ := hIterInit
  have hSeqLoop := aeneas_loop_spec
    (fun (st : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U64) × Array U8 384#usize) =>
      encode_pool_v1_pair_forest_master_v1_loop.body st.1 st.2)
    (fun rem st =>
      rem + st.1.count.val = 8 ∧ st.1.count.val ≤ 8 ∧
      st.1.iter = ⟨Array.to_slice m.last_checkpoint_lane_sequences, st.1.count.val⟩ ∧
      (∀ k < 320, st.2.val[k]? = o11.val[k]?) ∧
      (∀ l < st.1.count.val, ∀ seq, m.last_checkpoint_lane_sequences.val[l]? = some seq →
        ∀ r < 8, st.2.val[320 + 8 * l + r]? = (core.num.U64.to_le_bytes seq).val[r]?))
    (fun out =>
      (∀ k < 320, out.val[k]? = o11.val[k]?) ∧
      (∀ l < 8, ∀ seq, m.last_checkpoint_lane_sequences.val[l]? = some seq →
        ∀ r < 8, out.val[320 + 8 * l + r]? = (core.num.U64.to_le_bytes seq).val[r]?))
    (fun rem st hP => by
      obtain ⟨hRem, hLe, hIt, hLow, hSeqInv⟩ := hP
      have hc : st.1.count.val < 8 := by omega
      obtain ⟨seq, hseq⟩ : ∃ seq, m.last_checkpoint_lane_sequences.val[st.1.count.val]? = some seq :=
        ⟨m.last_checkpoint_lane_sequences.val[st.1.count.val]'(by rw [m.last_checkpoint_lane_sequences.property]; exact hc),
          List.getElem?_eq_getElem _⟩
      have hIncCnt : (Std.Usize.wrapping_add st.1.count 1#usize).val = st.1.count.val + 1 :=
        usize_wrapping_add_val st.1.count 1#usize (by scalar_tac)
      have hNext : ∃ iter1,
          core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter U64) st.1 = .ok (some (st.1.count, seq), iter1) ∧
          iter1.count.val = st.1.count.val + 1 ∧
          iter1.iter = ⟨Array.to_slice m.last_checkpoint_lane_sequences, iter1.count.val⟩ := by
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
          core.iter.traits.iterator.IteratorSliceIter core.slice.iter.IteratorSliceIter.next
        dsimp only
        rw [hIt]
        have hLtLen : st.1.count.val < (Array.to_slice m.last_checkpoint_lane_sequences).len.val := by
          simp [Slice.len, Array.to_slice, m.last_checkpoint_lane_sequences.property]; exact hc
        rw [dite_eq_left hLtLen, bind_pair_ok]
        dsimp only
        have hAdd : (st.1.count + 1#usize : Result Usize) = .ok (Std.Usize.wrapping_add st.1.count 1#usize) :=
          usize_add_ok st.1.count 1#usize (Std.Usize.wrapping_add st.1.count 1#usize) (by rw [hIncCnt]; scalar_tac)
        rw [hAdd, bind_ok]
        have hElemEq : (Array.to_slice m.last_checkpoint_lane_sequences)[st.1.count.val] = seq := by
          have h1 : (Array.to_slice m.last_checkpoint_lane_sequences).val[st.1.count.val]? = some seq := by
            simpa [Array.to_slice] using hseq
          have h2 : (Array.to_slice m.last_checkpoint_lane_sequences).val[st.1.count.val]? =
              some ((Array.to_slice m.last_checkpoint_lane_sequences)[st.1.count.val]) :=
            List.getElem?_eq_getElem _
          exact Option.some.inj (h2.symm.trans h1)
        rw [hElemEq]
        refine ⟨{ iter := ⟨Array.to_slice m.last_checkpoint_lane_sequences, st.1.count.val + 1⟩,
                  count := Std.Usize.wrapping_add st.1.count 1#usize }, rfl, hIncCnt, ?_⟩
        simp [hIncCnt]
      obtain ⟨iter1, hNextEq, hCnt1, hIt1⟩ := hNext
      set stOff := Std.Usize.wrapping_add MASTER_LAST_SEQUENCES_OFFSET (Std.Usize.wrapping_mul 8#usize st.1.count)
      set enOff := Std.Usize.wrapping_add stOff 8#usize
      have hMulV : (Std.Usize.wrapping_mul 8#usize st.1.count).val = 8 * st.1.count.val := usize_wrapping_mul_val 8#usize st.1.count (by scalar_tac)
      have hStV : stOff.val = 320 + 8 * st.1.count.val := by rw [usize_wrapping_add_val MASTER_LAST_SEQUENCES_OFFSET _ (by unfold MASTER_LAST_SEQUENCES_OFFSET; rw [hMulV]; scalar_tac), hMulV]; unfold MASTER_LAST_SEQUENCES_OFFSET; scalar_tac
      have hEnV : enOff.val = 320 + 8 * st.1.count.val + 8 := by rw [usize_wrapping_add_val stOff 8#usize (by rw [hStV]; scalar_tac), hStV]; scalar_tac
      obtain ⟨sL, bL, sL2, hIdxL, hCpL, hGetL⟩ :=
        array_splice_range_spec st.2 (core.num.U64.to_le_bytes seq) stOff enOff (by scalar_tac) (by scalar_tac) (by scalar_tac)
      refine ⟨(iter1, bL sL2), ?_, by dsimp only; omega, by dsimp only; omega, hIt1, ?_, ?_⟩
      · unfold encode_pool_v1_pair_forest_master_v1_loop.body
        rw [hNextEq, bind_ok]
        simp only [lift, bind_ok]
        change (do
          let (s, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) st.2 { start := stOff, «end» := enOff }
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s
            (Array.to_slice (core.num.U64.to_le_bytes seq))
          ok (ControlFlow.cont (iter1, index_mut_back s2))) = _
        rw [hIdxL, bind_tc_ok]; dsimp only; rw [hCpL, bind_tc_ok]
      · intro k hk; rw [hGetL, ite_eq_right (by scalar_tac)]; exact hLow k hk
      · intro l hl seq' hseq' r hr
        rw [hGetL]
        by_cases hleq : l = st.1.count.val
        · subst hleq
          have hEq : seq' = seq := Option.some.inj (hseq'.symm.trans hseq)
          subst hEq
          rw [ite_eq_left (by scalar_tac)]
          have hSub : 320 + 8 * st.1.count.val + r - stOff.val = r := by omega
          rw [hSub]
        · dsimp only at hl; rw [ite_eq_right (by scalar_tac)]
          exact hSeqInv l (by omega) seq' hseq' r hr)
    (fun st h0 => by
      have hc : st.1.count.val = 8 := by omega
      unfold encode_pool_v1_pair_forest_master_v1_loop.body
      have hNext : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorSliceIter U64) st.1 = .ok (none, st.1) := by
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
          core.iter.traits.iterator.IteratorSliceIter core.slice.iter.IteratorSliceIter.next
        dsimp only
        rw [h0.2.2.1]
        have hNotLt : ¬ (st.1.count.val < (Array.to_slice m.last_checkpoint_lane_sequences).len.val) := by
          simp [Slice.len, Array.to_slice, m.last_checkpoint_lane_sequences.property, hc]
        rw [dite_eq_right hNotLt, bind_pair_ok]
        dsimp only
        congr 2; rcases st with ⟨⟨it, cnt⟩, arr⟩; exact congrArg (fun x => core.iter.adapters.enumerate.Enumerate.mk x cnt) h0.2.2.1.symm
      rw [hNext, bind_ok]
      exact ⟨st.2, rfl, h0.2.2.2.1, by simpa [hc] using h0.2.2.2.2⟩)
    8 (iter0, o11) ⟨by rw [hCnt0]; scalar_tac, by rw [hCnt0]; scalar_tac, by rw [hIt0, hCnt0]; rfl, fun _ _ => rfl, fun l hl => by rw [hCnt0] at hl; scalar_tac⟩
  obtain ⟨bs, hSeqLoopEq, hBsLow, hBsSeq⟩ := hSeqLoop
  have hEnc : encode_pool_v1_pair_forest_master_v1 m = .ok (.Ok bs) := by
    unfold encode_pool_v1_pair_forest_master_v1 encode_pool_v1_pair_forest_master_v1_loop
    rw [hVal, bind_ok, try_branch_ok, bind_ok]
    simp only [lift, bind_ok]; rw [hIdx0, bind_pair_ok, hCp0, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok, ho5, bind_ok, hIdx3, bind_pair_ok, hFmtEq, bind_ok, hCp3, bind_ok, hIdx6, bind_pair_ok, hCp6, bind_ok, ho8, bind_ok, ho9, bind_ok, hPolOff, bind_ok, hIdx9, bind_pair_ok, hIdEnc, bind_ok, hCp9, bind_ok, hIdx12, bind_pair_ok, hPolEnc, bind_ok]
    simp only [map_err_ok, try_branch_ok, bind_ok]
    rw [hCp12, bind_ok]
    have h1 : core.slice.Slice.iter (Array.to_slice m.last_checkpoint_lane_sequences) =
        .ok ⟨Array.to_slice m.last_checkpoint_lane_sequences, 0⟩ := rfl
    have h2 : core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter U64)
        ⟨Array.to_slice m.last_checkpoint_lane_sequences, 0⟩ = .ok iter0 := by
      simpa [h1, bind_tc_ok] using hIter0
    rw [h1, bind_ok, h2, bind_ok, hSeqLoopEq, bind_ok]
  have hDecSeqs : lane_sequences_at (Array.to_slice bs) MASTER_LAST_SEQUENCES_OFFSET =
      .ok m.last_checkpoint_lane_sequences := by
    unfold lane_sequences_at lane_sequences_at_loop
    have hL := aeneas_loop_spec
      (fun (st : Array U64 8#usize × Usize) =>
        lane_sequences_at_loop.body (Array.to_slice bs) MASTER_LAST_SEQUENCES_OFFSET st.1 st.2)
      (fun rem st => rem + st.2.val = 8 ∧ st.2.val ≤ 8 ∧
        ∀ l < st.2.val, st.1.val[l]? = m.last_checkpoint_lane_sequences.val[l]?)
      (fun out => out = m.last_checkpoint_lane_sequences)
      (fun rem st hP => by
        obtain ⟨hRem, hLe, hInv⟩ := hP
        have hl : st.2.val < 8 := by omega
        unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
        have hLt : st.2 < 8#usize := by scalar_tac
        rw [ite_eq_left hLt]
        obtain ⟨seq, hseq⟩ : ∃ seq, m.last_checkpoint_lane_sequences.val[st.2.val]? = some seq :=
          ⟨m.last_checkpoint_lane_sequences.val[st.2.val]'(by rw [m.last_checkpoint_lane_sequences.property]; exact hl),
            List.getElem?_eq_getElem _⟩
        set stOff := Std.Usize.wrapping_add MASTER_LAST_SEQUENCES_OFFSET (Std.Usize.wrapping_mul 8#usize st.2)
        set enOff := Std.Usize.wrapping_add stOff 8#usize
        have hMulV : (Std.Usize.wrapping_mul 8#usize st.2).val = 8 * st.2.val := usize_wrapping_mul_val 8#usize st.2 (by scalar_tac)
        have hStV : stOff.val = 320 + 8 * st.2.val := by rw [usize_wrapping_add_val MASTER_LAST_SEQUENCES_OFFSET _ (by unfold MASTER_LAST_SEQUENCES_OFFSET; rw [hMulV]; scalar_tac), hMulV]; unfold MASTER_LAST_SEQUENCES_OFFSET; scalar_tac
        have hEnV : enOff.val = 320 + 8 * st.2.val + 8 := by rw [usize_wrapping_add_val stOff 8#usize (by rw [hStV]; scalar_tac), hStV]; scalar_tac
        have hSl : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
            (Array.to_slice bs) { start := stOff, «end» := enOff } =
            .ok (Array.to_slice (core.num.U64.to_le_bytes seq)) :=
          slice_index_range_eq bs (core.num.U64.to_le_bytes seq) stOff enOff (by scalar_tac) (by scalar_tac) (by scalar_tac)
            (fun r hr => by rw [hStV]; exact hBsSeq st.2.val hl seq hseq r hr)
        obtain ⟨arr', harr', hget'⟩ := array_update_getElem?_spec st.1 st.2 seq hl
        refine ⟨(arr', Std.Usize.wrapping_add st.2 1#usize), ?_, ?_, ?_, ?_⟩
        · simp only [lift, bind_ok]
          change (do
            let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
              (Array.to_slice bs) { start := stOff, «end» := enOff }
            let r ← core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s
            let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
            let i2 := core.num.U64.from_le_bytes a
            let a1 ← Array.update st.1 st.2 i2
            ok (ControlFlow.cont (a1, Std.Usize.wrapping_add st.2 1#usize))) = _
          rw [hSl, bind_tc_ok, try_from_array_to_slice, bind_tc_ok]
          simp only [core.result.Result.unwrap, bind_tc_ok, u64_from_to_le_bytes]
          rw [harr', bind_tc_ok]
        · dsimp only; have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := usize_wrapping_add_val st.2 1#usize (by scalar_tac)
          omega
        · dsimp only; have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := usize_wrapping_add_val st.2 1#usize (by scalar_tac)
          omega
        · intro l hl'
          have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 := usize_wrapping_add_val st.2 1#usize (by scalar_tac)
          rw [hget']
          by_cases hleq : l = st.2.val
          · subst hleq; simp [hseq]
          · dsimp only at hl'; rw [ite_eq_right hleq]; exact hInv l (by omega))
      (fun st h0 => by
        have hc : st.2.val = 8 := by omega
        unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
        have hNot : ¬ (st.2 < 8#usize) := by scalar_tac
        rw [ite_eq_right hNot]
        refine ⟨st.1, rfl, ?_⟩
        apply array_eq_of_getElem?; intro k hk; exact h0.2.2 k (by scalar_tac))
      8 (Array.repeat 8#usize 0#u64, 0#usize) ⟨by simp, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain ⟨out, hOut, rfl⟩ := hL
    exact hOut
  refine ⟨bs, hEnc, ?_⟩
  unfold decode_pool_v1_pair_forest_master_v1
  have hSLen : (Array.to_slice bs).len = POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES := by
    apply UScalar.eq_of_val_eq; unfold POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES; simp [Slice.len, Array.to_slice]
  rw [ite_eq_right (by simp [hSLen])]
  have hMagicS : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice bs) { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_PAIR_FOREST_MASTER_MAGIC) :=
    slice_index_to_eq bs POOL_V1_PAIR_FOREST_MASTER_MAGIC 4#usize (by decide) (by decide) (fun k hk => by
      rw [hBsLow k (by scalar_tac), hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
          hGet9, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
          hGet8, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
          hGet7, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET; scalar_tac),
          hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
          hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac), hGet0, ite_eq_left (by scalar_tac)])
  have hMagicFull : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      POOL_V1_PAIR_FOREST_MASTER_MAGIC () = .ok (Array.to_slice POOL_V1_PAIR_FOREST_MASTER_MAGIC) := rfl
  rw [hMagicS, bind_ok, hMagicFull, bind_ok, slice_ne_refl_u8, bind_ok, ite_eq_right (by decide)]
  have hB4 : bs.val[4]? = some POOL_V1_PAIR_FOREST_MASTER_VERSION := by
    rw [hBsLow 4 (by decide), hGet11, ite_eq_right (by decide),
        hGet10, ite_eq_right (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
        hGet9, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
        hGet8, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
        hGet7, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET; scalar_tac),
        hGet6, ite_eq_right (by decide), hGet5, ite_eq_right (by decide), hGet4, ite_eq_right (by decide),
        hGet3, ite_eq_right (by decide), hGet2, ite_eq_left (by scalar_tac)]
  have hB5 : bs.val[5]? = some (UScalar.cast .U8 POOL_V1_PAIR_FOREST_LANE_COUNT) := by
    rw [hBsLow 5 (by decide), hGet11, ite_eq_right (by decide),
        hGet10, ite_eq_right (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
        hGet9, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
        hGet8, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
        hGet7, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET; scalar_tac),
        hGet6, ite_eq_right (by decide), hGet5, ite_eq_right (by decide), hGet4, ite_eq_right (by decide),
        hGet3, ite_eq_left (by scalar_tac)]
  have hB6 : bs.val[6]? = some POOL_V1_DIGEST_ENCODING_VERSION := by
    rw [hBsLow 6 (by decide), hGet11, ite_eq_right (by decide),
        hGet10, ite_eq_right (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
        hGet9, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
        hGet8, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
        hGet7, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET; scalar_tac),
        hGet6, ite_eq_right (by decide), hGet5, ite_eq_right (by decide), hGet4, ite_eq_left (by scalar_tac)]
  have hB7 : bs.val[7]? = some m.bump := by
    rw [hBsLow 7 (by decide), hGet11, ite_eq_right (by decide),
        hGet10, ite_eq_right (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
        hGet9, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
        hGet8, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
        hGet7, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET; scalar_tac),
        hGet6, ite_eq_right (by decide), hGet5, ite_eq_left (by scalar_tac)]
  rw [slice_index_usize_eq (Array.to_slice bs) 4#usize _ (by simpa [Array.to_slice] using hB4), bind_ok, ite_eq_right (by simp),
      slice_index_usize_eq (Array.to_slice bs) 5#usize _ (by simpa [Array.to_slice] using hB5), bind_ok]
  simp only [lift, bind_ok]
  rw [ite_eq_right (by simp),
      slice_index_usize_eq (Array.to_slice bs) 6#usize _ (by simpa [Array.to_slice] using hB6), bind_ok, ite_eq_right (by simp)]
  have hS50 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 50#usize, «end» := 64#usize } =
      .ok (Array.to_slice (Array.repeat 14#usize 0#u8)) :=
    slice_index_range_eq bs (Array.repeat 14#usize 0#u8) 50#usize 64#usize (by decide) (by decide) (by decide)
      (fun k hk => by
        rw [hBsLow _ (by scalar_tac), hGet11, ite_eq_right (by scalar_tac),
            hGet10, ite_eq_right (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
            hGet9, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
            hGet8, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
            hGet7, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
            hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
            hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac), hGet0, ite_eq_right (by scalar_tac)]
        rw [array_repeat_getElem? 384#usize 0#u8 _ (by scalar_tac), array_repeat_getElem? 14#usize 0#u8 k (by scalar_tac)])
  have hAnyZ : any_nonzero_byte (Array.to_slice (Array.repeat 14#usize 0#u8)) = .ok false :=
    any_nonzero_byte_of_zeros _ (fun k hk => by
      simp only [Array.to_slice, Slice.from_val] at hk ⊢
      exact array_repeat_getElem? 14#usize 0#u8 k (by rw [(Array.repeat 14#usize 0#u8).property] at hk; exact hk))
  have hS312 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 312#usize, «end» := 320#usize } =
      .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) :=
    slice_index_range_eq bs (Array.repeat 8#usize 0#u8) 312#usize 320#usize (by decide) (by decide) (by decide)
      (fun k hk => by
        rw [hBsLow _ (by scalar_tac), hGet11, ite_eq_right (by scalar_tac),
            hGet10, ite_eq_right (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
            hGet9, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
            hGet8, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
            hGet7, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
            hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
            hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac), hGet0, ite_eq_right (by scalar_tac)]
        rw [array_repeat_getElem? 384#usize 0#u8 _ (by scalar_tac), array_repeat_getElem? 8#usize 0#u8 k (by scalar_tac)])
  have hS312Full : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      (Array.repeat 8#usize 0#u8) () = .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) := rfl
  have hSFmt : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice fmt) :=
    slice_index_range_eq bs fmt 8#usize 40#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hBsLow _ (by scalar_tac), hGet11, ite_eq_right (by scalar_tac),
          hGet10, ite_eq_right (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
          hGet9, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
          hGet8, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
          hGet7, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
          hGet6, ite_eq_left (by scalar_tac)]; simp)
  have hFmtFull : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      fmt () = .ok (Array.to_slice fmt) := rfl
  rw [hS50, bind_ok, hAnyZ, bind_ok, ite_eq_right (by decide), hS312, bind_ok, hS312Full, bind_ok, slice_ne_refl_u8, bind_ok, ite_eq_right (by decide), hSFmt, bind_ok, hFmtEq, bind_ok, hFmtFull, bind_ok, slice_ne_refl_u8, bind_ok, ite_eq_right (by decide)]
  have hBHas : bs.val[MASTER_HAS_CHECKPOINT_OFFSET.val]? =
      some (core.convert.num.FromU8Bool.from m.has_checkpoint) := by
    rw [hBsLow _ (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
        hGet11, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
        hGet10, ite_eq_right (by unfold MASTER_HAS_CHECKPOINT_OFFSET MASTER_IDENTITY_OFFSET; scalar_tac),
        hGet9, ite_eq_left rfl]
  have hBMask : bs.val[MASTER_INITIALIZED_MASK_OFFSET.val]? = some m.initialized_lane_mask := by
    rw [hBsLow _ (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
        hGet11, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
        hGet10, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET MASTER_IDENTITY_OFFSET; scalar_tac),
        hGet9, ite_eq_right (by unfold MASTER_INITIALIZED_MASK_OFFSET MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
        hGet8, ite_eq_left rfl]
  have hSId : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := MASTER_IDENTITY_OFFSET, «end» := 208#usize } =
      .ok (Array.to_slice idBs) :=
    slice_index_range_eq bs idBs MASTER_IDENTITY_OFFSET 208#usize (by unfold MASTER_IDENTITY_OFFSET; scalar_tac) (by scalar_tac) (by unfold MASTER_IDENTITY_OFFSET; scalar_tac)
      (fun k hk => by
        rw [hBsLow _ (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
            hGet11, ite_eq_right (by unfold MASTER_IDENTITY_OFFSET; scalar_tac),
            hGet10, ite_eq_left (by unfold MASTER_IDENTITY_OFFSET; scalar_tac)]; simp)
  have hSPol : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 208#usize, «end» := 312#usize } =
      .ok (Array.to_slice polBs) :=
    slice_index_range_eq bs polBs 208#usize 312#usize (by decide) (by decide) (by decide)
      (fun k hk => by
        rw [hBsLow _ (by scalar_tac), hGet11, ite_eq_left (by scalar_tac)]; simp)
  have hSNext : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := MASTER_NEXT_CHECKPOINT_OFFSET, «end» := MASTER_INITIALIZED_MASK_OFFSET } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes m.next_checkpoint_sequence)) :=
    slice_index_range_eq bs (core.num.U64.to_le_bytes m.next_checkpoint_sequence)
      MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET; scalar_tac) (by unfold MASTER_INITIALIZED_MASK_OFFSET; scalar_tac) (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET; scalar_tac)
      (fun k hk => by
        rw [hBsLow _ (by unfold MASTER_NEXT_CHECKPOINT_OFFSET; scalar_tac),
            hGet11, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET; scalar_tac),
            hGet10, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_IDENTITY_OFFSET; scalar_tac),
            hGet9, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_HAS_CHECKPOINT_OFFSET; scalar_tac),
            hGet8, ite_eq_right (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET; scalar_tac),
            hGet7, ite_eq_left (by unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET; scalar_tac)]; simp)
  rw [slice_index_usize_eq (Array.to_slice bs) MASTER_HAS_CHECKPOINT_OFFSET _ (by simpa [Array.to_slice] using hBHas), bind_ok]
  cases hHas : m.has_checkpoint
  · have hFromF : core.convert.num.FromU8Bool.from false = ⟨0#8⟩ := rfl
    rw [hFromF]
    simp only [hPolOff, hSId, hIdDec, hSPol, hPolDec, hDecSeqs,
      slice_index_usize_eq (Array.to_slice bs) 7#usize m.bump (by simpa [Array.to_slice] using hB7),
      slice_index_usize_eq (Array.to_slice bs) MASTER_INITIALIZED_MASK_OFFSET m.initialized_lane_mask (by simpa [Array.to_slice] using hBMask),
      hSNext, try_from_array_to_slice, map_err_ok, unwrap_ok, try_branch_ok, bind_ok, u64_from_to_le_bytes]
    have hEqM : PoolV1PairForestMasterV1.mk m.bump m.identity m.verifier_policy
        m.initialized_lane_mask false m.next_checkpoint_sequence
        m.last_checkpoint_lane_sequences = m := by cases m; simp at hHas; subst hHas; rfl
    rw [hEqM, hVal]
    simp only [try_branch_ok, bind_ok]
  · have hFromT : core.convert.num.FromU8Bool.from true = ⟨1#8⟩ := rfl
    rw [hFromT]
    simp only [hPolOff, hSId, hIdDec, hSPol, hPolDec, hDecSeqs,
      slice_index_usize_eq (Array.to_slice bs) 7#usize m.bump (by simpa [Array.to_slice] using hB7),
      slice_index_usize_eq (Array.to_slice bs) MASTER_INITIALIZED_MASK_OFFSET m.initialized_lane_mask (by simpa [Array.to_slice] using hBMask),
      hSNext, try_from_array_to_slice, map_err_ok, unwrap_ok, try_branch_ok, bind_ok, u64_from_to_le_bytes]
    have hEqM : PoolV1PairForestMasterV1.mk m.bump m.identity m.verifier_policy
        m.initialized_lane_mask true m.next_checkpoint_sequence
        m.last_checkpoint_lane_sequences = m := by cases m; simp at hHas; subst hHas; rfl
    rw [hEqM, hVal]
    simp only [try_branch_ok, bind_ok]

/-! ## 5. Concrete `AS2I` Genesis Master, 8 Genesis Lanes, and Initialised `payout250_s0` -/

def payout250_master_id_bytes : Array U8 32#usize := Array.repeat 32#usize 17#u8
def payout250_native_mint_bytes : Array U8 32#usize :=
  Array.make 32#usize [
    97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 45#u8, 112#u8, 111#u8, 111#u8,
    108#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8,
    115#u8, 111#u8, 108#u8, 45#u8, 97#u8, 115#u8, 115#u8, 101#u8, 116#u8,
    45#u8, 118#u8, 49#u8, 0#u8, 0#u8 ]
def payout250_native_tok_prog_bytes : Array U8 32#usize :=
  Array.make 32#usize [
    97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 45#u8, 112#u8, 111#u8, 111#u8,
    108#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8,
    115#u8, 111#u8, 108#u8, 45#u8, 112#u8, 114#u8, 111#u8, 103#u8, 114#u8,
    97#u8, 109#u8, 45#u8, 118#u8, 49#u8 ]
def payout250_dep_domain : Array U8 32#usize := Array.repeat 32#usize 1#u8
def payout250_ver_policy : VerifierPolicyV1 := {
  flags := 0#u8,
  registry_program := Array.repeat 32#usize 2#u8,
  registry_authority := Array.repeat 32#usize 3#u8,
  policy_binding := Array.repeat 32#usize 4#u8 }
def payout250_master_bump : U8 := 255#u8
def payout250_lane_bumps : Array U8 8#usize :=
  Array.make 8#usize [254#u8, 253#u8, 252#u8, 251#u8, 250#u8, 249#u8, 248#u8, 247#u8]

def payout250_init_identity : PoolIdentityV1 := {
  pool := payout250_master_id_bytes,
  asset_mint := payout250_native_mint_bytes,
  token_program := payout250_native_tok_prog_bytes,
  asset_id := 1#u32,
  deployment_domain := payout250_dep_domain }

/-- Exact `AS2I` (`finalize_initialize_w24`) genesis master struct for the `250 + 37` native SOL pool. -/
def payout250_init_master : PoolV1PairForestMasterV1 := {
  bump := payout250_master_bump,
  identity := payout250_init_identity,
  verifier_policy := payout250_ver_policy,
  initialized_lane_mask := POOL_V1_PAIR_FOREST_ALL_LANES_MASK,
  has_checkpoint := false,
  next_checkpoint_sequence := 0#u64,
  last_checkpoint_lane_sequences := Array.repeat 8#usize 0#u64 }

/-- Exact post-`AS2C #0` master struct (`has_checkpoint = true`, `next_checkpoint_sequence = 1`). -/
def payout250_master1 : PoolV1PairForestMasterV1 := {
  payout250_init_master with
  has_checkpoint := true,
  next_checkpoint_sequence := 1#u64,
  last_checkpoint_lane_sequences :=
    Array.make 8#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64] }

/-- Exact post-`AS2C #1` master struct (`has_checkpoint = true`, `next_checkpoint_sequence = 2`). -/
def payout250_master2 : PoolV1PairForestMasterV1 := {
  payout250_init_master with
  has_checkpoint := true,
  next_checkpoint_sequence := 2#u64,
  last_checkpoint_lane_sequences :=
    Array.make 8#usize [2#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64] }

private theorem array32_ne_zero (a : Array U8 32#usize) (h0 : a.val[0]? ≠ some 0#u8) :
    a ≠ Array.repeat 32#usize 0#u8 := by
  intro h; apply h0
  have := congrArg (fun x : Array U8 32#usize => x.val[0]?) h
  simpa [Array.repeat] using this

theorem payout250_ver_policy_valid :
    validate_verifier_policy_v1 payout250_ver_policy = .ok (.Ok ()) := by
  unfold validate_verifier_policy_v1 payout250_ver_policy
  have hF1 : POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY = .ok 1#u8 := by
    unfold POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
    have hLt : (0#i32).val < (UScalarTy.U8).numBits := by rw [UScalarTy.U8_numBits_eq]; decide
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
    rfl
  have hF2 : POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT = .ok 2#u8 := by
    unfold POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
    have hLt : (1#i32).val < (UScalarTy.U8).numBits := by rw [UScalarTy.U8_numBits_eq]; decide
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
    rfl
  have hMask : POOL_V1_VERIFIER_POLICY_FLAGS_MASK = .ok 3#u8 := by
    unfold POOL_V1_VERIFIER_POLICY_FLAGS_MASK
    rw [hF1, bind_ok, hF2, bind_ok]; rfl
  rw [hMask, bind_ok]
  simp only [lift, bind_ok]
  rw [ite_eq_right (by decide),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero (Array.repeat 32#usize 2#u8) (by decide)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero (Array.repeat 32#usize 4#u8) (by decide)),
      hF1, bind_ok, hF2, bind_ok]
  rw [ite_eq_right (by decide), array_eq_u8_iff, bind_ok]
  have hNe3 := array32_ne_zero (Array.repeat 32#usize 3#u8) (by decide)
  simp only [hNe3, decide_false]
  rw [ite_eq_right (by decide)]

private theorem any_lane_seq_above_cap_false (seqs : Array U64 8#usize)
    (hBnd : ∀ l < 8, ∀ s, seqs.val[l]? = some s → s.val ≤ 1048576) :
    any_lane_sequence_above_capacity seqs = .ok false := by
  unfold any_lane_sequence_above_capacity any_lane_sequence_above_capacity_loop
  have hL := aeneas_loop_spec
    (fun idx => any_lane_sequence_above_capacity_loop.body seqs idx)
    (fun rem idx => rem + idx.val = 8 ∧ idx.val ≤ 8)
    (fun b => b = false)
    (fun rem idx hP => by
      have hi : idx.val < 8 := by omega
      unfold any_lane_sequence_above_capacity_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
      rw [ite_eq_left (by scalar_tac)]
      obtain ⟨s, hs⟩ : ∃ s, seqs.val[idx.val]? = some s :=
        ⟨seqs.val[idx.val]'(by rw [seqs.property]; exact hi), List.getElem?_eq_getElem _⟩
      rw [array_index_usize_eq seqs idx s hs, bind_ok]
      have hCap : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
        unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
          aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
        have hLt : (20#usize).val < (UScalarTy.U64).numBits := by rw [UScalarTy.U64_numBits_eq]; decide
        simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hLt, ↓reduceIte]
        rfl
      rw [hCap, bind_ok]
      have hsLe := hBnd idx.val hi s hs
      rw [ite_eq_right (by change ¬ (1048576 < s.val); omega)]
      refine ⟨Std.Usize.wrapping_add idx 1#usize, by simp [lift, bind_ok], ?_⟩
      have hInc : (Std.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
        usize_wrapping_add_val idx 1#usize (by scalar_tac)
      omega)
    (fun idx h0 => by
      have hi : idx.val = 8 := by omega
      unfold any_lane_sequence_above_capacity_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
      rw [ite_eq_right (by scalar_tac)]; exact ⟨false, rfl, rfl⟩)
    8 0#usize ⟨by simp, by decide⟩
  obtain ⟨b, hb, rfl⟩ := hL
  exact hb

theorem payout250_init_master_valid :
    validate_master payout250_init_master = .ok (.Ok ()) := by
  unfold validate_master payout250_init_master payout250_init_identity
    payout250_master_id_bytes payout250_native_mint_bytes payout250_native_tok_prog_bytes payout250_dep_domain
  dsimp only
  rw [array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero (Array.repeat 32#usize 17#u8) (by decide)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero _ (by decide : (Array.make 32#usize [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 45#u8, 112#u8, 111#u8, 111#u8, 108#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8, 115#u8, 111#u8, 108#u8, 45#u8, 97#u8, 115#u8, 115#u8, 101#u8, 116#u8, 45#u8, 118#u8, 49#u8, 0#u8, 0#u8]).val[0]? ≠ some 0#u8)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero _ (by decide : (Array.make 32#usize [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 45#u8, 112#u8, 111#u8, 111#u8, 108#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8, 115#u8, 111#u8, 108#u8, 45#u8, 112#u8, 114#u8, 111#u8, 103#u8, 114#u8, 97#u8, 109#u8, 45#u8, 118#u8, 49#u8]).val[0]? ≠ some 0#u8)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero (Array.repeat 32#usize 1#u8) (by decide)),
      payout250_ver_policy_valid, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok]
  rw [any_lane_seq_above_cap_false _ (fun l hl s hs => by
        rw [array_repeat_getElem? 8#usize 0#u64 l (by scalar_tac)] at hs
        cases hs; decide),
      bind_ok, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      array_ne_u64_iff, bind_ok, ite_eq_right (by decide), ite_eq_right (by decide)]

theorem payout250_master1_valid :
    validate_master payout250_master1 = .ok (.Ok ()) := by
  unfold validate_master payout250_master1 payout250_init_master payout250_init_identity
    payout250_master_id_bytes payout250_native_mint_bytes payout250_native_tok_prog_bytes payout250_dep_domain
  dsimp only
  rw [array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero (Array.repeat 32#usize 17#u8) (by decide)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero _ (by decide : (Array.make 32#usize [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 45#u8, 112#u8, 111#u8, 111#u8, 108#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8, 115#u8, 111#u8, 108#u8, 45#u8, 97#u8, 115#u8, 115#u8, 101#u8, 116#u8, 45#u8, 118#u8, 49#u8, 0#u8, 0#u8]).val[0]? ≠ some 0#u8)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero _ (by decide : (Array.make 32#usize [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 45#u8, 112#u8, 111#u8, 111#u8, 108#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8, 115#u8, 111#u8, 108#u8, 45#u8, 112#u8, 114#u8, 111#u8, 103#u8, 114#u8, 97#u8, 109#u8, 45#u8, 118#u8, 49#u8]).val[0]? ≠ some 0#u8)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero (Array.repeat 32#usize 1#u8) (by decide)),
      payout250_ver_policy_valid, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok]
  have hAll1 : (Array.make 8#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]).val.all
      (fun s => decide (s.val ≤ 1048576)) = true := by decide
  rw [any_lane_seq_above_cap_false _ (fun _ _ s hs =>
        of_decide_eq_true (List.all_eq_true.mp hAll1 s (List.mem_of_getElem? hs))),
      bind_ok, ite_eq_right (by decide), ite_eq_left trivial, ite_eq_left trivial, ite_eq_right (by decide)]

theorem payout250_master2_valid :
    validate_master payout250_master2 = .ok (.Ok ()) := by
  unfold validate_master payout250_master2 payout250_init_master payout250_init_identity
    payout250_master_id_bytes payout250_native_mint_bytes payout250_native_tok_prog_bytes payout250_dep_domain
  dsimp only
  rw [array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero (Array.repeat 32#usize 17#u8) (by decide)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero _ (by decide : (Array.make 32#usize [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 45#u8, 112#u8, 111#u8, 111#u8, 108#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8, 115#u8, 111#u8, 108#u8, 45#u8, 97#u8, 115#u8, 115#u8, 101#u8, 116#u8, 45#u8, 118#u8, 49#u8, 0#u8, 0#u8]).val[0]? ≠ some 0#u8)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero _ (by decide : (Array.make 32#usize [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 45#u8, 112#u8, 111#u8, 111#u8, 108#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8, 115#u8, 111#u8, 108#u8, 45#u8, 112#u8, 114#u8, 111#u8, 103#u8, 114#u8, 97#u8, 109#u8, 45#u8, 118#u8, 49#u8]).val[0]? ≠ some 0#u8)),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact array32_ne_zero (Array.repeat 32#usize 1#u8) (by decide)),
      payout250_ver_policy_valid, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok]
  have hAll2 : (Array.make 8#usize [2#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]).val.all
      (fun s => decide (s.val ≤ 1048576)) = true := by decide
  rw [any_lane_seq_above_cap_false _ (fun _ _ s hs =>
        of_decide_eq_true (List.all_eq_true.mp hAll2 s (List.mem_of_getElem? hs))),
      bind_ok, ite_eq_right (by decide), ite_eq_left trivial, ite_eq_left trivial, ite_eq_right (by decide)]

/-- Exact `384`-byte master image produced by frozen `d9243c1d` `encode_pool_v1_pair_forest_master_v1`
for `payout250_init_master`. -/
noncomputable def payout250_master0_bytes : Array U8 384#usize :=
  Classical.choose (master_v1_encode_decode_roundtrip payout250_init_master
    payout250_init_master_valid payout250_ver_policy_valid (by decide))

theorem payout250_master0_encode_decode :
    encode_pool_v1_pair_forest_master_v1 payout250_init_master = .ok (.Ok payout250_master0_bytes) ∧
    decode_pool_v1_pair_forest_master_v1 (Array.to_slice payout250_master0_bytes) =
      .ok (.Ok payout250_init_master) :=
  Classical.choose_spec (master_v1_encode_decode_roundtrip payout250_init_master
    payout250_init_master_valid payout250_ver_policy_valid (by decide))

/-- Exact `384`-byte post-`AS2C #0` master image produced by frozen `d9243c1d`. -/
noncomputable def payout250_master1_bytes : Array U8 384#usize :=
  Classical.choose (master_v1_encode_decode_roundtrip payout250_master1
    payout250_master1_valid payout250_ver_policy_valid (by decide))

theorem payout250_master1_encode_decode :
    encode_pool_v1_pair_forest_master_v1 payout250_master1 = .ok (.Ok payout250_master1_bytes) ∧
    decode_pool_v1_pair_forest_master_v1 (Array.to_slice payout250_master1_bytes) =
      .ok (.Ok payout250_master1) :=
  Classical.choose_spec (master_v1_encode_decode_roundtrip payout250_master1
    payout250_master1_valid payout250_ver_policy_valid (by decide))

/-- Exact `384`-byte post-`AS2C #1` master image produced by frozen `d9243c1d`. -/
noncomputable def payout250_master2_bytes : Array U8 384#usize :=
  Classical.choose (master_v1_encode_decode_roundtrip payout250_master2
    payout250_master2_valid payout250_ver_policy_valid (by decide))

theorem payout250_master2_encode_decode :
    encode_pool_v1_pair_forest_master_v1 payout250_master2 = .ok (.Ok payout250_master2_bytes) ∧
    decode_pool_v1_pair_forest_master_v1 (Array.to_slice payout250_master2_bytes) =
      .ok (.Ok payout250_master2) :=
  Classical.choose_spec (master_v1_encode_decode_roundtrip payout250_master2
    payout250_master2_valid payout250_ver_policy_valid (by decide))

/-- Exact empty `IncrementalMerkleTree24` returned by frozen `d9243c1d` `IncrementalMerkleTree24.empty`. -/
noncomputable def payout250_empty_tree : IncrementalMerkleTree24 :=
  Classical.choose empty_tree_24_valid

theorem payout250_empty_tree_spec :
    IncrementalMerkleTree24.empty = .ok payout250_empty_tree ∧
    IncrementalMerkleTree24.validate payout250_empty_tree = .ok (.Ok ()) ∧
    payout250_empty_tree.next_leaf_index = 0#u64 ∧
    (∀ k < 20, payout250_empty_tree.frontier.val[k]? = PAIR_EMPTY_ROOTS_24.val[k]?) ∧
    payout250_empty_tree.root = PAIR_EMPTY_ROOTS_24.val[20]'(by rw [PAIR_EMPTY_ROOTS_24.property]; decide) :=
  Classical.choose_spec empty_tree_24_valid

/-- Exact `AS2I` genesis lane state for lane `l : Fin 8`. -/
noncomputable def payout250_init_lane (l : Fin 8) : PairForestLaneState24 := {
  master := payout250_master_id_bytes,
  lane_id := U8.ofNatCore l.val (by have := l.isLt; scalar_tac),
  bump := payout250_lane_bumps.val[l.val]'(by rw [payout250_lane_bumps.property]; exact l.isLt),
  tree := payout250_empty_tree }

private theorem payout250_init_lane_rt (l : Fin 8) :
    ∃ bs : Array U8 928#usize,
      PairForestLaneState24.encode (payout250_init_lane l) = .ok bs ∧
      PairForestLaneState24.decode (Array.to_slice bs) = .ok (.Ok (payout250_init_lane l)) := by
  have hSpec := payout250_empty_tree_spec
  refine lane24_encode_decode_roundtrip (payout250_init_lane l) ?_ ?_ hSpec.2.1 ?_ ?_
  · change (U8.ofNatCore l.val (by have := l.isLt; scalar_tac)).val < 8
    have hl := l.isLt; scalar_tac
  · exact array32_ne_zero (Array.repeat 32#usize 17#u8) (by decide)
  · intro j hj m hm
    have hR : payout250_empty_tree.root = PAIR_EMPTY_ROOTS_24.val[20]'(by rw [PAIR_EMPTY_ROOTS_24.property]; decide) := hSpec.2.2.2.2
    have hAt : PAIR_EMPTY_ROOTS_24.val[20]? = some payout250_empty_tree.root := by
      rw [hR]; exact List.getElem?_eq_getElem _
    exact pair_empty_roots_24_canonical 20 (by decide) payout250_empty_tree.root hAt j hj m hm
  · intro k hk d hd j hj m hm
    have hAt : PAIR_EMPTY_ROOTS_24.val[k]? = some d := (hSpec.2.2.2.1 k hk).symm.trans hd
    exact pair_empty_roots_24_canonical k (by omega) d hAt j hj m hm

/-- Exact `928`-byte empty lane image produced by frozen `d9243c1d` `PairForestLaneState24.encode`
(and `genesis_lane_images_24`) for lane `l : Fin 8`. -/
noncomputable def payout250_lane0_bytes (l : Fin 8) : Array U8 928#usize :=
  Classical.choose (payout250_init_lane_rt l)

theorem payout250_lane0_encode_decode (l : Fin 8) :
    PairForestLaneState24.encode (payout250_init_lane l) = .ok (payout250_lane0_bytes l) ∧
    PairForestLaneState24.decode (Array.to_slice (payout250_lane0_bytes l)) =
      .ok (.Ok (payout250_init_lane l)) :=
  Classical.choose_spec (payout250_init_lane_rt l)

/-- Proves that frozen `d9243c1d` `pair_forest_w24.genesis_lane_images_24` (called directly by
`AS2I` `finalize_initialize_w24`) emits the exact eight `928`-byte lane images `payout250_lane0_bytes 0..7`. -/
theorem payout250_as2i_genesis_lane_images_exact
    (masterKey : solana_pubkey.Pubkey)
    (hMasterBytes : AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok payout250_master_id_bytes) :
    ∃ vec : alloc.vec.Vec (Array U8 928#usize),
      pair_forest_w24.genesis_lane_images_24 masterKey payout250_lane_bumps = .ok vec ∧
      ∀ l : Fin 8, vec.val[l.val]? = some (payout250_lane0_bytes l) := by
  have hBox : ∀ (l : Fin 8) (lu : U8), lu.val = l.val →
      pair_forest_w24.genesis_lane_image_box_24 masterKey lu
        (payout250_lane_bumps.val[l.val]'(by rw [payout250_lane_bumps.property]; exact l.isLt)) =
      .ok (payout250_lane0_bytes l) := by
    intro l lu hlu
    have hEqU : lu = U8.ofNatCore l.val (by have := l.isLt; scalar_tac) :=
      UScalar.eq_of_val_eq (by simpa using hlu)
    rw [hEqU]
    unfold pair_forest_w24.genesis_lane_image_box_24
    rw [hMasterBytes, bind_ok, payout250_empty_tree_spec.1, bind_ok]
    exact (payout250_lane0_encode_decode l).1
  unfold pair_forest_w24.genesis_lane_images_24
  dsimp only
  have hB : ∀ (l : Fin 8) (iU : Usize), iU.val = l.val →
      Array.index_usize payout250_lane_bumps iU =
        .ok (payout250_lane_bumps.val[l.val]'(by rw [payout250_lane_bumps.property]; exact l.isLt)) := by
    intro l iU hiU
    apply array_index_usize_eq
    rw [hiU]; exact List.getElem?_eq_getElem _
  have hPush : ∀ (v : alloc.vec.Vec LaneBytes928) (x : LaneBytes928),
      v.val.length < 8 →
      ∃ v' : alloc.vec.Vec LaneBytes928,
        alloc.vec.Vec.push v x = .ok v' ∧ v'.val = v.val ++ [x] := by
    intro v x hv
    have hGuard : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true := by
      have : v.val.length + 1 ≤ U32.max := by scalar_tac
      simp [this]
    unfold alloc.vec.Vec.push
    rw [dite_eq_left hGuard]
    exact ⟨_, rfl, by simp [alloc.vec.Vec.from_val, List.concat_eq_append]⟩
  obtain ⟨v1, hv1, hv1Val⟩ := hPush (alloc.vec.Vec.with_capacity (Array U8 928#usize) 8#usize) (payout250_lane0_bytes 0) (by simp [vec_with_capacity_val])
  obtain ⟨v2, hv2, hv2Val⟩ := hPush v1 (payout250_lane0_bytes 1) (by rw [hv1Val]; simp [vec_with_capacity_val])
  obtain ⟨v3, hv3, hv3Val⟩ := hPush v2 (payout250_lane0_bytes 2) (by rw [hv2Val, hv1Val]; simp [vec_with_capacity_val])
  obtain ⟨v4, hv4, hv4Val⟩ := hPush v3 (payout250_lane0_bytes 3) (by rw [hv3Val, hv2Val, hv1Val]; simp [vec_with_capacity_val])
  obtain ⟨v5, hv5, hv5Val⟩ := hPush v4 (payout250_lane0_bytes 4) (by rw [hv4Val, hv3Val, hv2Val, hv1Val]; simp [vec_with_capacity_val])
  obtain ⟨v6, hv6, hv6Val⟩ := hPush v5 (payout250_lane0_bytes 5) (by rw [hv5Val, hv4Val, hv3Val, hv2Val, hv1Val]; simp [vec_with_capacity_val])
  obtain ⟨v7, hv7, hv7Val⟩ := hPush v6 (payout250_lane0_bytes 6) (by rw [hv6Val, hv5Val, hv4Val, hv3Val, hv2Val, hv1Val]; simp [vec_with_capacity_val])
  obtain ⟨v8, hv8, hv8Val⟩ := hPush v7 (payout250_lane0_bytes 7) (by rw [hv7Val, hv6Val, hv5Val, hv4Val, hv3Val, hv2Val, hv1Val]; simp [vec_with_capacity_val])
  rw [hB 0 0#usize rfl, bind_ok, hBox 0 0#u8 rfl, bind_ok, hv1, bind_ok,
      hB 1 1#usize rfl, bind_ok, hBox 1 1#u8 rfl, bind_ok, hv2, bind_ok,
      hB 2 2#usize rfl, bind_ok, hBox 2 2#u8 rfl, bind_ok, hv3, bind_ok,
      hB 3 3#usize rfl, bind_ok, hBox 3 3#u8 rfl, bind_ok, hv4, bind_ok,
      hB 4 4#usize rfl, bind_ok, hBox 4 4#u8 rfl, bind_ok, hv5, bind_ok,
      hB 5 5#usize rfl, bind_ok, hBox 5 5#u8 rfl, bind_ok, hv6, bind_ok,
      hB 6 6#usize rfl, bind_ok, hBox 6 6#u8 rfl, bind_ok, hv7, bind_ok,
      hB 7 7#usize rfl, bind_ok, hBox 7 7#u8 rfl, bind_ok, hv8]
  refine ⟨v8, rfl, fun l => ?_⟩
  rw [hv8Val, hv7Val, hv6Val, hv5Val, hv4Val, hv3Val, hv2Val, hv1Val]
  simp only [vec_with_capacity_val, List.nil_append, List.cons_append]
  fin_cases l <;> rfl


/-- **Genuinely initialised Pool genesis physical state (`payout250_s0`)**:
- `vaultKey`: owned by `program_id`, `890,880` lamports, `0`-byte data (`AllNativeVaultsSafe24`);
- `masterKey`: owned by `program_id`, `3,562,560` lamports, exact `384`-byte `AS2I` master image
  `payout250_master0_bytes` (decodes live on frozen `d9243c1d` to `payout250_init_master`);
- `laneKeys 0..7`: owned by `program_id`, `7,346,880` lamports, exact `928`-byte `AS2I` empty lane
  images `payout250_lane0_bytes 0..7` (each decodes live on frozen `d9243c1d` to `payout250_init_lane l`);
- `depositorKey`: owned by `system`, `100,000,000,000` lamports (`100` SOL, funding the `1` SOL deposit
  plus root-page/checkpoint/marker rent), `0`-byte data;
- all other accounts (including fresh root page 0, checkpoints, and markers): owned by `system`,
  `0` lamports, empty data. -/
noncomputable def payout250_s0
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) : PhysicalAccountState24 :=
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.new U8
  fun key =>
    if key = vaultKey then
      { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := emptyVec }
    else if key = masterKey then
      { copied_owner := program_id, copied_lamports := 3562560#u64,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice payout250_master0_bytes) }
    else if key = laneKeys 0 then
      { copied_owner := program_id, copied_lamports := 7346880#u64,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice (payout250_lane0_bytes 0)) }
    else if key = laneKeys 1 then
      { copied_owner := program_id, copied_lamports := 7346880#u64,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice (payout250_lane0_bytes 1)) }
    else if key = laneKeys 2 then
      { copied_owner := program_id, copied_lamports := 7346880#u64,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice (payout250_lane0_bytes 2)) }
    else if key = laneKeys 3 then
      { copied_owner := program_id, copied_lamports := 7346880#u64,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice (payout250_lane0_bytes 3)) }
    else if key = laneKeys 4 then
      { copied_owner := program_id, copied_lamports := 7346880#u64,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice (payout250_lane0_bytes 4)) }
    else if key = laneKeys 5 then
      { copied_owner := program_id, copied_lamports := 7346880#u64,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice (payout250_lane0_bytes 5)) }
    else if key = laneKeys 6 then
      { copied_owner := program_id, copied_lamports := 7346880#u64,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice (payout250_lane0_bytes 6)) }
    else if key = laneKeys 7 then
      { copied_owner := program_id, copied_lamports := 7346880#u64,
        copied_data := alloc.slice.Slice.into_vec (Array.to_slice (payout250_lane0_bytes 7)) }
    else if key = depositorKey then
      { copied_owner := system, copied_lamports := 100000000000#u64, copied_data := emptyVec }
    else
      { copied_owner := system, copied_lamports := 0#u64, copied_data := emptyVec }

/-- Pairwise distinctness of the 11 genesis account keys (`vaultKey`, `masterKey`, `depositorKey`,
`laneKeys 0..7`). -/
structure Payout250GenesisKeysDistinct
    (masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) : Prop where
  masterNeVault : masterKey ≠ vaultKey
  depositorNeVault : depositorKey ≠ vaultKey
  depositorNeMaster : depositorKey ≠ masterKey
  laneNeVault : ∀ l : Fin 8, laneKeys l ≠ vaultKey
  laneNeMaster : ∀ l : Fin 8, laneKeys l ≠ masterKey
  laneNeDepositor : ∀ l : Fin 8, laneKeys l ≠ depositorKey
  lanesInj : Function.Injective laneKeys

theorem payout250_s0_vault_safe
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) :
    let nv : NativeVaultSpec24 := ⟨vaultKey, 890880, by decide⟩
    AllNativeVaultsSafe24 program_id [nv]
      (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) := by
  intro nv x hx
  simp only [List.mem_singleton] at hx; subst hx
  exact ⟨by simp [payout250_s0, nv], by simp [payout250_s0, nv], by simp [payout250_s0, nv]⟩

theorem payout250_s0_master_bytes
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (hDist : Payout250GenesisKeysDistinct masterKey vaultKey depositorKey laneKeys) :
    bytesAt (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) masterKey =
      Array.to_slice payout250_master0_bytes := by
  apply Slice.ext
  simp [bytesAt, payout250_s0, hDist.masterNeVault, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice]

theorem payout250_s0_master_owner
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (hDist : Payout250GenesisKeysDistinct masterKey vaultKey depositorKey laneKeys) :
    (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys masterKey).copied_owner =
      program_id := by
  simp [payout250_s0, hDist.masterNeVault]

theorem payout250_s0_master_decodes
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (hDist : Payout250GenesisKeysDistinct masterKey vaultKey depositorKey laneKeys) :
    decode_pool_v1_pair_forest_master_v1
      (bytesAt (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) masterKey) =
      .ok (.Ok payout250_init_master) := by
  rw [payout250_s0_master_bytes program_id system masterKey vaultKey depositorKey laneKeys hDist]
  exact payout250_master0_encode_decode.2

theorem payout250_s0_lane_bytes
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (hDist : Payout250GenesisKeysDistinct masterKey vaultKey depositorKey laneKeys) (l : Fin 8) :
    bytesAt (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) (laneKeys l) =
      Array.to_slice (payout250_lane0_bytes l) := by
  apply Slice.ext
  have hInj : ∀ (a b : Fin 8), a ≠ b → laneKeys a ≠ laneKeys b :=
    fun a b hab hEq => hab (hDist.lanesInj hEq)
  fin_cases l <;>
    simp [bytesAt, payout250_s0, hDist.laneNeVault, hDist.laneNeMaster,
      hInj, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice]

theorem payout250_s0_lane_owner
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (hDist : Payout250GenesisKeysDistinct masterKey vaultKey depositorKey laneKeys) (l : Fin 8) :
    (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys (laneKeys l)).copied_owner =
      program_id := by
  have hInj : ∀ (a b : Fin 8), a ≠ b → laneKeys a ≠ laneKeys b :=
    fun a b hab hEq => hab (hDist.lanesInj hEq)
  fin_cases l <;>
    simp [payout250_s0, hDist.laneNeVault, hDist.laneNeMaster, hInj]

theorem payout250_s0_lanes_decode
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (hDist : Payout250GenesisKeysDistinct masterKey vaultKey depositorKey laneKeys) (l : Fin 8) :
    PairForestLaneState24.decode
      (bytesAt (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) (laneKeys l)) =
      .ok (.Ok (payout250_init_lane l)) := by
  rw [payout250_s0_lane_bytes program_id system masterKey vaultKey depositorKey laneKeys hDist l]
  exact (payout250_lane0_encode_decode l).2

theorem payout250_s0_depositor_funded
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (hDist : Payout250GenesisKeysDistinct masterKey vaultKey depositorKey laneKeys) :
    (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys depositorKey).copied_owner = system ∧
    (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys depositorKey).copied_lamports = 100000000000#u64 := by
  have hNeL : ∀ l : Fin 8, depositorKey ≠ laneKeys l := fun l h => hDist.laneNeDepositor l h.symm
  exact ⟨by simp [payout250_s0, hDist.depositorNeVault, hDist.depositorNeMaster, hNeL],
         by simp [payout250_s0, hDist.depositorNeVault, hDist.depositorNeMaster, hNeL]⟩

theorem payout250_s0_no_markers
    (program_id system masterKey vaultKey depositorKey : solana_pubkey.Pubkey)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (hNe : program_id ≠ system) :
    ∀ k, ¬ MarkerOccupied24 program_id
      (payout250_s0 program_id system masterKey vaultKey depositorKey laneKeys) k := by
  intro k ⟨hOwn, hLen48, _⟩
  simp only [payout250_s0] at hOwn hLen48
  split_ifs at hOwn hLen48
  · rw [vec_new_val] at hLen48; simp at hLen48
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] at hLen48
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] at hLen48
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] at hLen48
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] at hLen48
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] at hLen48
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] at hLen48
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] at hLen48
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] at hLen48
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] at hLen48
  · exact hNe hOwn.symm
  · exact hNe hOwn.symm

/-! ## 6. Checkpoint-24 Encode / Decode Round-Trip, Sequence Injectivity, and Deposit-24 Live Decoder -/

theorem checkpoint24_encode_decode_roundtrip (ck : PairForestCheckpoint24)
    (hMasterNe : ck.master ≠ Array.repeat 32#usize 0#u8)
    (hDomNe : ck.deployment_domain ≠ Array.repeat 32#usize 0#u8)
    (hRootCan : ∀ j < 10, ∀ m, ck.global_root.val[j]? = some m → m.val < P24) :
    ∃ bs : Array U8 200#usize,
      pair_forest_w24.encode_checkpoint_24 ck = .ok bs ∧
      PairForestCheckpoint24.decode (Array.to_slice bs) = .ok (.Ok ck) := by
  obtain ⟨rootBs, hRootEnc, hRootDec⟩ := digest24_encode_decode_roundtrip ck.global_root hRootCan
  have hSeqAt : ∀ l : Fin 8, ∃ v : U64, ck.lane_sequences.val[l.val]? = some v := fun l =>
    ⟨ck.lane_sequences.val[l.val]'(by rw [ck.lane_sequences.property]; exact l.isLt), List.getElem?_eq_getElem _⟩
  obtain ⟨q0, hq0⟩ := hSeqAt 0
  obtain ⟨q1, hq1⟩ := hSeqAt 1
  obtain ⟨q2, hq2⟩ := hSeqAt 2
  obtain ⟨q3, hq3⟩ := hSeqAt 3
  obtain ⟨q4, hq4⟩ := hSeqAt 4
  obtain ⟨q5, hq5⟩ := hSeqAt 5
  obtain ⟨q6, hq6⟩ := hSeqAt 6
  obtain ⟨q7, hq7⟩ := hSeqAt 7
  obtain ⟨s0, b0, s02, hIdx0, hCp0, hGet0⟩ :=
    array_splice_range_spec (Array.repeat 200#usize 0#u8) MAGIC_CHECKPOINT_24 0#usize 8#usize (by decide) (by decide) (by decide)
  obtain ⟨s1, b1, s12, hIdx1, hCp1, hGet1⟩ :=
    array_splice_range_spec (b0 s02) ck.master 8#usize 40#usize (by decide) (by decide) (by decide)
  obtain ⟨s2, b2, s22, hIdx2, hCp2, hGet2⟩ :=
    array_splice_range_spec (b1 s12) ck.deployment_domain 40#usize 72#usize (by decide) (by decide) (by decide)
  obtain ⟨s3, b3, s32, hIdx3, hCp3, hGet3⟩ :=
    array_splice_range_spec (b2 s22) (core.num.U64.to_le_bytes ck.sequence) 72#usize 80#usize (by decide) (by decide) (by decide)
  obtain ⟨s4, b4, s42, hIdx4, hCp4, hGet4⟩ :=
    array_splice_range_spec (b3 s32) rootBs 80#usize 120#usize (by decide) (by decide) (by decide)
  obtain ⟨s5, b5, s52, hIdx5, hCp5, hGet5⟩ :=
    array_splice_range_spec (b4 s42) (core.num.U64.to_le_bytes q0) 120#usize 128#usize (by decide) (by decide) (by decide)
  obtain ⟨s6, b6, s62, hIdx6, hCp6, hGet6⟩ :=
    array_splice_range_spec (b5 s52) (core.num.U64.to_le_bytes q1) 128#usize 136#usize (by decide) (by decide) (by decide)
  obtain ⟨s7, b7, s72, hIdx7, hCp7, hGet7⟩ :=
    array_splice_range_spec (b6 s62) (core.num.U64.to_le_bytes q2) 136#usize 144#usize (by decide) (by decide) (by decide)
  obtain ⟨s8, b8, s82, hIdx8, hCp8, hGet8⟩ :=
    array_splice_range_spec (b7 s72) (core.num.U64.to_le_bytes q3) 144#usize 152#usize (by decide) (by decide) (by decide)
  obtain ⟨s9, b9, s92, hIdx9, hCp9, hGet9⟩ :=
    array_splice_range_spec (b8 s82) (core.num.U64.to_le_bytes q4) 152#usize 160#usize (by decide) (by decide) (by decide)
  obtain ⟨s10, b10, s102, hIdx10, hCp10, hGet10⟩ :=
    array_splice_range_spec (b9 s92) (core.num.U64.to_le_bytes q5) 160#usize 168#usize (by decide) (by decide) (by decide)
  obtain ⟨s11, b11, s112, hIdx11, hCp11, hGet11⟩ :=
    array_splice_range_spec (b10 s102) (core.num.U64.to_le_bytes q6) 168#usize 176#usize (by decide) (by decide) (by decide)
  obtain ⟨s12, b12, s122, hIdx12, hCp12, hGet12⟩ :=
    array_splice_range_spec (b11 s112) (core.num.U64.to_le_bytes q7) 176#usize 184#usize (by decide) (by decide) (by decide)
  obtain ⟨bs, hbsUpd, hGet13⟩ := array_update_getElem?_spec (b12 s122) 184#usize ck.bump (by decide)
  have hEncEq : pair_forest_w24.encode_checkpoint_24 ck = .ok bs := by
    unfold pair_forest_w24.encode_checkpoint_24
    simp only [lift, bind_ok]
    rw [hIdx0, bind_pair_ok, hCp0, bind_ok,
        hIdx1, bind_pair_ok, hCp1, bind_ok,
        hIdx2, bind_pair_ok, hCp2, bind_ok,
        hIdx3, bind_pair_ok, hCp3, bind_ok,
        hIdx4, bind_pair_ok, hRootEnc, bind_ok, hCp4, bind_ok,
        hIdx5, bind_pair_ok, array_index_usize_eq ck.lane_sequences 0#usize q0 hq0, bind_ok, hCp5, bind_ok,
        hIdx6, bind_pair_ok, array_index_usize_eq ck.lane_sequences 1#usize q1 hq1, bind_ok, hCp6, bind_ok,
        hIdx7, bind_pair_ok, array_index_usize_eq ck.lane_sequences 2#usize q2 hq2, bind_ok, hCp7, bind_ok,
        hIdx8, bind_pair_ok, array_index_usize_eq ck.lane_sequences 3#usize q3 hq3, bind_ok, hCp8, bind_ok,
        hIdx9, bind_pair_ok, array_index_usize_eq ck.lane_sequences 4#usize q4 hq4, bind_ok, hCp9, bind_ok,
        hIdx10, bind_pair_ok, array_index_usize_eq ck.lane_sequences 5#usize q5 hq5, bind_ok, hCp10, bind_ok,
        hIdx11, bind_pair_ok, array_index_usize_eq ck.lane_sequences 6#usize q6 hq6, bind_ok, hCp11, bind_ok,
        hIdx12, bind_pair_ok, array_index_usize_eq ck.lane_sequences 7#usize q7 hq7, bind_ok, hCp12, bind_ok,
        hbsUpd]
  have hSeqBytes : ∀ l < 8, ∀ seq, ck.lane_sequences.val[l]? = some seq →
      ∀ r < 8, bs.val[120 + 8 * l + r]? = (core.num.U64.to_le_bytes seq).val[r]? := by
    intro l hl seq hseq r hr
    interval_cases l
    · cases hq0.symm.trans hseq
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_right (by scalar_tac), hGet8, ite_eq_right (by scalar_tac),
          hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac),
          hGet5, ite_eq_left (by scalar_tac)]; simp
    · cases hq1.symm.trans hseq
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_right (by scalar_tac), hGet8, ite_eq_right (by scalar_tac),
          hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_left (by scalar_tac)]; simp
    · cases hq2.symm.trans hseq
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_right (by scalar_tac), hGet8, ite_eq_right (by scalar_tac),
          hGet7, ite_eq_left (by scalar_tac)]; simp
    · cases hq3.symm.trans hseq
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_right (by scalar_tac), hGet8, ite_eq_left (by scalar_tac)]; simp
    · cases hq4.symm.trans hseq
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_left (by scalar_tac)]; simp
    · cases hq5.symm.trans hseq
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_left (by scalar_tac)]; simp
    · cases hq6.symm.trans hseq
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_left (by scalar_tac)]; simp
    · cases hq7.symm.trans hseq
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_left (by scalar_tac)]; simp
  have hDecSeqs : decode_lane_sequences (Array.to_slice bs) = .ok (.Ok ck.lane_sequences) := by
    unfold decode_lane_sequences decode_lane_sequences_loop
    have hL := aeneas_loop_spec
      (fun (st : Array U64 8#usize × Usize) => decode_lane_sequences_loop.body (Array.to_slice bs) st.1 st.2)
      (fun rem st => rem + st.2.val = 8 ∧ st.2.val ≤ 8 ∧
        ∀ l < st.2.val, st.1.val[l]? = ck.lane_sequences.val[l]?)
      (fun out => out = ck.lane_sequences)
      (fun rem st hP => by
        obtain ⟨hRem, hLe, hInv⟩ := hP
        have hl : st.2.val < 8 := by omega
        unfold decode_lane_sequences_loop.body LANE_COUNT_24
        rw [ite_eq_left (by scalar_tac)]
        obtain ⟨seq, hseq⟩ : ∃ seq, ck.lane_sequences.val[st.2.val]? = some seq :=
          ⟨ck.lane_sequences.val[st.2.val]'(by rw [ck.lane_sequences.property]; exact hl), List.getElem?_eq_getElem _⟩
        set stOff := Std.Usize.wrapping_add 120#usize (Std.Usize.wrapping_mul 8#usize st.2)
        set enOff := Std.Usize.wrapping_add stOff 8#usize
        have hMulV : (Std.Usize.wrapping_mul 8#usize st.2).val = 8 * st.2.val :=
          usize_wrapping_mul_val 8#usize st.2 (by scalar_tac)
        have hStV : stOff.val = 120 + 8 * st.2.val := by
          rw [usize_wrapping_add_val 120#usize _ (by rw [hMulV]; scalar_tac), hMulV]; scalar_tac
        have hEnV : enOff.val = 120 + 8 * st.2.val + 8 := by
          rw [usize_wrapping_add_val stOff 8#usize (by rw [hStV]; scalar_tac), hStV]; scalar_tac
        have hSl : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
            (Array.to_slice bs) { start := stOff, «end» := enOff } =
            .ok (Array.to_slice (core.num.U64.to_le_bytes seq)) :=
          slice_index_range_eq bs (core.num.U64.to_le_bytes seq) stOff enOff
            (by scalar_tac) (by scalar_tac) (by scalar_tac)
            (fun r hr => by rw [hStV]; exact hSeqBytes st.2.val hl seq hseq r hr)
        have hRawCp :
            core.slice.Slice.copy_from_slice core.marker.CopyU8
              (Array.to_slice_mut (Array.repeat 8#usize 0#u8)).1
              (Array.to_slice (core.num.U64.to_le_bytes seq)) =
            .ok (Array.to_slice (core.num.U64.to_le_bytes seq)) := by
          unfold core.slice.Slice.copy_from_slice Array.to_slice_mut
          have hLen : (Array.to_slice (Array.repeat 8#usize 0#u8)).len =
              (Array.to_slice (core.num.U64.to_le_bytes seq)).len := by
            apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice]
          rw [ite_eq_left hLen]
        have hBackEq : (Array.to_slice_mut (Array.repeat 8#usize 0#u8)).2
            (Array.to_slice (core.num.U64.to_le_bytes seq)) = core.num.U64.to_le_bytes seq := by
          unfold Array.to_slice_mut
          apply array_eq_of_val_eq; simp [Array.to_slice]
        obtain ⟨arr', harr', hget'⟩ := array_update_getElem?_spec st.1 st.2 seq (by scalar_tac)
        have hInc : (Std.Usize.wrapping_add st.2 1#usize).val = st.2.val + 1 :=
          usize_wrapping_add_val st.2 1#usize (by scalar_tac)
        refine ⟨(arr', Std.Usize.wrapping_add st.2 1#usize), ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
        · simp only [lift, bind_ok]
          change (do
            let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
              (Array.to_slice bs) { start := stOff, «end» := enOff }
            let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8
              (Array.to_slice_mut (Array.repeat 8#usize 0#u8)).1 s2
            let raw1 := (Array.to_slice_mut (Array.repeat 8#usize 0#u8)).2 s3
            let i3 := core.num.U64.from_le_bytes raw1
            let a ← Array.update st.1 st.2 i3
            ok (ControlFlow.cont (a, Std.Usize.wrapping_add st.2 1#usize))) = _
          rw [hSl, bind_tc_ok, hRawCp, bind_tc_ok]; dsimp only
          rw [hBackEq, u64_from_to_le_bytes, harr', bind_tc_ok]
        · intro l hl'
          rw [hget']
          by_cases hleq : l = st.2.val
          · subst hleq; simp [hseq]
          · dsimp only at hl'; rw [ite_eq_right hleq]; exact hInv l (by omega))
      (fun st h0 => by
        have hc : st.2.val = 8 := by omega
        unfold decode_lane_sequences_loop.body LANE_COUNT_24
        rw [ite_eq_right (by scalar_tac)]
        refine ⟨st.1, rfl, ?_⟩
        apply array_eq_of_getElem?; intro k hk; exact h0.2.2 k (by scalar_tac))
      8 (Array.repeat 8#usize 0#u64, 0#usize) ⟨by simp, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain ⟨out, hOut, rfl⟩ := hL
    dsimp only; rw [hOut, bind_ok]
  refine ⟨bs, hEncEq, ?_⟩
  unfold PairForestCheckpoint24.decode
  have hLen : (Array.to_slice bs).len = CHECKPOINT_ACCOUNT_24_BYTES := by
    apply UScalar.eq_of_val_eq; unfold CHECKPOINT_ACCOUNT_24_BYTES; simp [Slice.len, Array.to_slice]
  rw [ite_eq_right (by simp [hLen])]
  have hSMagic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 0#usize, «end» := 8#usize } = .ok (Array.to_slice MAGIC_CHECKPOINT_24) :=
    slice_index_range_eq bs MAGIC_CHECKPOINT_24 0#usize 8#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [show (0#usize).val + k = k by scalar_tac, hGet13, ite_eq_right (by scalar_tac),
          hGet12, ite_eq_right (by scalar_tac), hGet11, ite_eq_right (by scalar_tac),
          hGet10, ite_eq_right (by scalar_tac), hGet9, ite_eq_right (by scalar_tac),
          hGet8, ite_eq_right (by scalar_tac), hGet7, ite_eq_right (by scalar_tac),
          hGet6, ite_eq_right (by scalar_tac), hGet5, ite_eq_right (by scalar_tac),
          hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
          hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_right (by scalar_tac),
          hGet0, ite_eq_left (by scalar_tac)]; simp)
  have hSZ15 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 185#usize, «end» := 200#usize } = .ok (Array.to_slice (Array.repeat 15#usize 0#u8)) :=
    slice_index_range_eq bs (Array.repeat 15#usize 0#u8) 185#usize 200#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_right (by scalar_tac), hGet8, ite_eq_right (by scalar_tac),
          hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac),
          hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
          hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac),
          hGet1, ite_eq_right (by scalar_tac), hGet0, ite_eq_right (by scalar_tac)]
      rw [array_repeat_getElem? 200#usize 0#u8 _ (by scalar_tac), array_repeat_getElem? 15#usize 0#u8 k (by scalar_tac)])
  have hSMaster : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice ck.master) :=
    slice_index_range_eq bs ck.master 8#usize 40#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_right (by scalar_tac), hGet8, ite_eq_right (by scalar_tac),
          hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac),
          hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
          hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_right (by scalar_tac),
          hGet1, ite_eq_left (by scalar_tac)]; simp)
  have hSDom : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice ck.deployment_domain) :=
    slice_index_range_eq bs ck.deployment_domain 40#usize 72#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_right (by scalar_tac), hGet8, ite_eq_right (by scalar_tac),
          hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac),
          hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
          hGet3, ite_eq_right (by scalar_tac), hGet2, ite_eq_left (by scalar_tac)]; simp)
  have hSSeq : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 72#usize, «end» := 80#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes ck.sequence)) :=
    slice_index_range_eq bs (core.num.U64.to_le_bytes ck.sequence) 72#usize 80#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_right (by scalar_tac), hGet8, ite_eq_right (by scalar_tac),
          hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac),
          hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_right (by scalar_tac),
          hGet3, ite_eq_left (by scalar_tac)]; simp)
  have hSRoot : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 80#usize, «end» := 120#usize } = .ok (Array.to_slice rootBs) :=
    slice_index_range_eq bs rootBs 80#usize 120#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet13, ite_eq_right (by scalar_tac), hGet12, ite_eq_right (by scalar_tac),
          hGet11, ite_eq_right (by scalar_tac), hGet10, ite_eq_right (by scalar_tac),
          hGet9, ite_eq_right (by scalar_tac), hGet8, ite_eq_right (by scalar_tac),
          hGet7, ite_eq_right (by scalar_tac), hGet6, ite_eq_right (by scalar_tac),
          hGet5, ite_eq_right (by scalar_tac), hGet4, ite_eq_left (by scalar_tac)]; simp)
  have hBBump : bs.val[184]? = some ck.bump := by rw [hGet13, ite_eq_left (by scalar_tac)]
  have hMagicNe : core.cmp.impls.PartialEqShared.ne
      (AspisV2Pool.Slice.Insts.CoreCmpPartialEqArray 8#usize core.cmp.PartialEqU8)
      (Array.to_slice MAGIC_CHECKPOINT_24) MAGIC_CHECKPOINT_24 = .ok false :=
    slice_array_ne_refl_u8 MAGIC_CHECKPOINT_24
  rw [hSMagic, bind_ok, hMagicNe, bind_ok, ite_eq_right (by decide),
      hSZ15, bind_ok]
  dsimp only
  rw [slice_array_ne_refl_u8, bind_ok, ite_eq_right (by decide),
      hSMaster, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok]
  rw [hSDom, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok]
  rw [array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact hMasterNe),
      array_eq_u8_iff, bind_ok, ite_eq_right (by simp only [decide_eq_true_eq]; exact hDomNe),
      hSSeq, bind_ok, try_from_array_to_slice, bind_ok]
  simp only [map_err_ok, try_branch_ok, lift, bind_ok, u64_from_to_le_bytes]
  rw [hSRoot, bind_ok, try_from_shared_array_to_slice, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok]
  rw [hRootDec, bind_ok]
  simp only [try_branch_ok, bind_ok]
  rw [hDecSeqs, bind_ok]
  simp only [try_branch_ok, bind_ok]
  rw [slice_index_usize_eq (Array.to_slice bs) 184#usize ck.bump (by simpa [Array.to_slice] using hBBump), bind_ok]

theorem checkpoint24_encode_ne_of_seq_ne
    {ck0 ck1 : PairForestCheckpoint24} {b0 b1 : Array U8 200#usize}
    (hDec0 : PairForestCheckpoint24.decode (Array.to_slice b0) = .ok (.Ok ck0))
    (hDec1 : PairForestCheckpoint24.decode (Array.to_slice b1) = .ok (.Ok ck1))
    (hSeqNe : ck0.sequence ≠ ck1.sequence) :
    b0 ≠ b1 := by
  intro hEq
  subst hEq
  have hCk := core.result.Result.Ok.inj (Result.ok_injective (hDec0.symm.trans hDec1))
  exact hSeqNe (congrArg PairForestCheckpoint24.sequence hCk)

/-- Live pure-codec deposit-24 instruction builder & decoder on frozen `d9243c1d`:
for any canonical `ownerKey : Digest24Arr`, builds a 64-byte `AS2D` v2 instruction buffer
encoding `(ownerKey, amount = 1000, lane_id = 0, expected_leaf_index = 0, payload_len = 0)`
and proves both `classifyPoolMagic = .as2d` and `decode_pair_forest_deposit_w24_instruction`
live on frozen `d9243c1d` with zero opaque axioms. -/
theorem deposit24_ix_1000_live (ownerKey : Digest24Arr)
    (hCan : ∀ j < 10, ∀ m, ownerKey.val[j]? = some m → m.val < P24) :
    ∃ ix : Array U8 64#usize,
      classifyPoolMagic (Array.to_slice ix) = .as2d ∧
      pair_forest_w24.decode_pair_forest_deposit_w24_instruction (Array.to_slice ix) =
        .ok (.Ok {
          owner_key := ownerKey,
          amount := 1000#u32,
          lane_id := 0#u8,
          expected_leaf_index := 0#u64,
          encrypted_note_payload_len := 0#u16 }) := by
  obtain ⟨ownBs, _, hOwnDec⟩ := digest24_encode_decode_roundtrip ownerKey hCan
  obtain ⟨s0, b0, s02, _, _, hGet0⟩ :=
    array_splice_range_spec (Array.repeat 64#usize 0#u8) pair_forest_w24.POOL_V24_DEPOSIT_MAGIC
      0#usize 4#usize (by decide) (by decide) (by decide)
  obtain ⟨o1, _, hGet1⟩ := array_update_getElem?_spec (b0 s02) 4#usize pair_forest_w24.POOL_V24_DEPOSIT_INSTRUCTION_VERSION (by decide)
  obtain ⟨o2, _, hGet2⟩ := array_update_getElem?_spec o1 6#usize ROOT_PAGE_24_DIGEST_VER (by decide)
  obtain ⟨s3, b3, s32, _, _, hGet3⟩ :=
    array_splice_range_spec o2 ownBs 8#usize 48#usize (by decide) (by decide) (by decide)
  obtain ⟨s4, b4, s42, _, _, hGet4⟩ :=
    array_splice_range_spec (b3 s32) (core.num.U32.to_le_bytes 1000#u32) 48#usize 52#usize (by decide) (by decide) (by decide)
  set ix := b4 s42
  have hB : ∀ k < 4, ix.val[k]? = pair_forest_w24.POOL_V24_DEPOSIT_MAGIC.val[k]? := fun k hk => by
    rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
        hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_right (by scalar_tac),
        hGet0, ite_eq_left (by scalar_tac)]; simp
  have hMagic : classifyPoolMagic (Array.to_slice ix) = .as2d := by
    unfold classifyPoolMagic
    have h0 : ix.val[0]? = some 65#u8 := by rw [hB 0 (by decide)]; unfold pair_forest_w24.POOL_V24_DEPOSIT_MAGIC; rfl
    have h1 : ix.val[1]? = some 83#u8 := by rw [hB 1 (by decide)]; unfold pair_forest_w24.POOL_V24_DEPOSIT_MAGIC; rfl
    have h2 : ix.val[2]? = some 50#u8 := by rw [hB 2 (by decide)]; unfold pair_forest_w24.POOL_V24_DEPOSIT_MAGIC; rfl
    have h3 : ix.val[3]? = some 68#u8 := by rw [hB 3 (by decide)]; unfold pair_forest_w24.POOL_V24_DEPOSIT_MAGIC; rfl
    simp only [Array.to_slice, Slice.from_val]
    have hGe4 : 4 ≤ ix.val.length := by rw [ix.property]; decide
    have hL0 : ix.val[0] = 65#u8 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h0)
    have hL1 : ix.val[1] = 83#u8 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h1)
    have hL2 : ix.val[2] = 50#u8 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h2)
    have hL3 : ix.val[3] = 68#u8 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h3)
    rcases hx : ix.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
    · simp [hx] at hGe4
    · simp [hx] at hGe4
    · simp [hx] at hGe4
    · simp [hx] at hGe4
    · simp only [hx, List.getElem_cons_zero, List.getElem_cons_succ] at hL0 hL1 hL2 hL3
      subst hL0 hL1 hL2 hL3; rfl
  refine ⟨ix, hMagic, ?_⟩
  unfold pair_forest_w24.decode_pair_forest_deposit_w24_instruction
  have hLen : (Array.to_slice ix).len = 64#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice]
  have hHdr : pair_forest_w24.POOL_V24_DEPOSIT_HEADER_BYTES = 64#usize := by
    unfold pair_forest_w24.POOL_V24_DEPOSIT_HEADER_BYTES; rfl
  have hMaxB : pair_forest_w24.POOL_V24_DEPOSIT_MAX_BYTES = .ok 576#usize := by
    unfold pair_forest_w24.POOL_V24_DEPOSIT_MAX_BYTES pair_forest_w24.POOL_V24_DEPOSIT_HEADER_BYTES
      aspis_statement.pool_v1.deposit.POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES
    exact usize_add_ok 64#usize 512#usize 576#usize (by decide)
  have hValLim : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]; rfl
  have hPairCap : PAIR_CAPACITY_24 = .ok 1048576#u64 := by
    unfold PAIR_CAPACITY_24 TREE_DEPTH_24
    have hLt : (20#usize).val < (UScalarTy.U64).numBits := by rw [UScalarTy.U64_numBits_eq]; decide
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hLt, ↓reduceIte]; rfl
  rw [hLen, hHdr, ite_eq_right (by decide)]
  have hSMagic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice ix) { start := 0#usize, «end» := 4#usize } = .ok (Array.to_slice pair_forest_w24.POOL_V24_DEPOSIT_MAGIC) :=
    slice_index_range_eq ix pair_forest_w24.POOL_V24_DEPOSIT_MAGIC 0#usize 4#usize (by decide) (by decide) (by decide)
      (fun k hk => by rw [show (0#usize).val + k = k by scalar_tac]; exact hB k hk)
  have hMagicFull : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      pair_forest_w24.POOL_V24_DEPOSIT_MAGIC () = .ok (Array.to_slice pair_forest_w24.POOL_V24_DEPOSIT_MAGIC) := rfl
  rw [hSMagic, bind_ok, hMagicFull, bind_ok, slice_ne_refl_u8, bind_ok, ite_eq_right (by decide)]
  have hAt4 : ix.val[4]? = some pair_forest_w24.POOL_V24_DEPOSIT_INSTRUCTION_VERSION := by
    rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
        hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_left (by scalar_tac)]
  have hAt5 : ix.val[5]? = some 0#u8 := by
    rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
        hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_right (by scalar_tac),
        hGet0, ite_eq_right (by scalar_tac), array_repeat_getElem? 64#usize 0#u8 5 (by scalar_tac)]
  have hAt6 : ix.val[6]? = some ROOT_PAGE_24_DIGEST_VER := by
    rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
        hGet2, ite_eq_left (by scalar_tac)]
  have hAt7 : ix.val[7]? = some 0#u8 := by
    rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
        hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_right (by scalar_tac),
        hGet0, ite_eq_right (by scalar_tac), array_repeat_getElem? 64#usize 0#u8 7 (by scalar_tac)]
  have hAt52 : ix.val[52]? = some 0#u8 := by
    rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
        hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_right (by scalar_tac),
        hGet0, ite_eq_right (by scalar_tac), array_repeat_getElem? 64#usize 0#u8 52 (by scalar_tac)]
  have hAt53 : ix.val[53]? = some 0#u8 := by
    rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
        hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_right (by scalar_tac),
        hGet0, ite_eq_right (by scalar_tac), array_repeat_getElem? 64#usize 0#u8 53 (by scalar_tac)]
  have hAt54 : ix.val[54]? = some 0#u8 := by
    rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
        hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_right (by scalar_tac),
        hGet0, ite_eq_right (by scalar_tac), array_repeat_getElem? 64#usize 0#u8 54 (by scalar_tac)]
  have hAt55 : ix.val[55]? = some 0#u8 := by
    rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
        hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_right (by scalar_tac),
        hGet0, ite_eq_right (by scalar_tac), array_repeat_getElem? 64#usize 0#u8 55 (by scalar_tac)]
  have hSOwn : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice ix) { start := 8#usize, «end» := 48#usize } = .ok (Array.to_slice ownBs) :=
    slice_index_range_eq ix ownBs 8#usize 48#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_left (by scalar_tac)]; simp)
  have hSAmt : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice ix) { start := 48#usize, «end» := 52#usize } =
      .ok (Array.to_slice (core.num.U32.to_le_bytes 1000#u32)) :=
    slice_index_range_eq ix (core.num.U32.to_le_bytes 1000#u32) 48#usize 52#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet4, ite_eq_left (by scalar_tac)]; simp)
  have hSLeaf : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice ix) { start := 56#usize, «end» := 64#usize } =
      .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) :=
    slice_index_range_eq ix (Array.repeat 8#usize 0#u8) 56#usize 64#usize (by decide) (by decide) (by decide) (fun k hk => by
      rw [hGet4, ite_eq_right (by scalar_tac), hGet3, ite_eq_right (by scalar_tac),
          hGet2, ite_eq_right (by scalar_tac), hGet1, ite_eq_right (by scalar_tac),
          hGet0, ite_eq_right (by scalar_tac),
          array_repeat_getElem? 64#usize 0#u8 _ (by scalar_tac), array_repeat_getElem? 8#usize 0#u8 k (by scalar_tac)])
  have hZeroU16 : core.num.U16.from_le_bytes (Array.make 2#usize [0#u8, 0#u8]) = 0#u16 := by decide
  have hZeroU64 : core.num.U64.from_le_bytes (Array.repeat 8#usize 0#u8) = 0#u64 := by decide
  rw [slice_index_usize_eq (Array.to_slice ix) 4#usize _ (by simpa [Array.to_slice] using hAt4), bind_ok, ite_eq_right (by simp),
      slice_index_usize_eq (Array.to_slice ix) 5#usize _ (by simpa [Array.to_slice] using hAt5), bind_ok, ite_eq_right (by decide),
      slice_index_usize_eq (Array.to_slice ix) 6#usize _ (by simpa [Array.to_slice] using hAt6), bind_ok, ite_eq_right (by simp),
      slice_index_usize_eq (Array.to_slice ix) 7#usize _ (by simpa [Array.to_slice] using hAt7), bind_ok, ite_eq_right (by decide),
      slice_index_usize_eq (Array.to_slice ix) 53#usize _ (by simpa [Array.to_slice] using hAt53), bind_ok, ite_eq_right (by decide),
      slice_index_usize_eq (Array.to_slice ix) 54#usize _ (by simpa [Array.to_slice] using hAt54), bind_ok,
      slice_index_usize_eq (Array.to_slice ix) 55#usize _ (by simpa [Array.to_slice] using hAt55), bind_ok]
  simp only [lift, bind_ok, hZeroU16]
  have hFrom0 : core.convert.num.FromUsizeU16.from 0#u16 = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  have hWrap64 : Std.Usize.wrapping_add 64#usize 0#usize = 64#usize :=
    UScalar.eq_of_val_eq (usize_wrapping_add_val 64#usize 0#usize (by scalar_tac))
  rw [hFrom0, ite_eq_right (by unfold aspis_statement.pool_v1.deposit.POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES; scalar_tac),
      hWrap64, ite_eq_right (by decide), hMaxB, bind_ok, ite_eq_right (by decide),
      hSOwn, bind_ok, try_from_shared_array_to_slice, bind_ok, unwrap_ok, bind_ok, hOwnDec, bind_ok]
  simp only [map_err_ok, try_branch_ok, bind_ok]
  rw [hSAmt, bind_ok, try_from_array_to_slice, bind_ok, unwrap_ok, bind_ok, u32_from_to_le_bytes,
      ite_eq_right (by decide), hValLim, bind_ok, ite_eq_right (by decide),
      slice_index_usize_eq (Array.to_slice ix) 52#usize _ (by simpa [Array.to_slice] using hAt52), bind_ok]
  have hFromU8 : core.convert.num.FromUsizeU8.from 0#u8 = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  rw [hFromU8, ite_eq_right (by unfold LANE_COUNT_24; scalar_tac),
      hSLeaf, bind_ok, try_from_array_to_slice, bind_ok, unwrap_ok, bind_ok, hZeroU64,
      hPairCap, bind_ok, ite_eq_right (by decide)]

#print axioms digest24_encode_decode_roundtrip
#print axioms empty_tree_24_valid
#print axioms tree24_encode_decode_roundtrip
#print axioms lane24_encode_decode_roundtrip
#print axioms master_v1_encode_decode_roundtrip
#print axioms payout250_master0_encode_decode
#print axioms payout250_lane0_encode_decode
#print axioms payout250_as2i_genesis_lane_images_exact
#print axioms payout250_s0_vault_safe
#print axioms payout250_s0_master_decodes
#print axioms payout250_s0_lanes_decode
#print axioms payout250_s0_depositor_funded
#print axioms payout250_s0_no_markers
#print axioms checkpoint24_encode_decode_roundtrip
#print axioms checkpoint24_encode_ne_of_seq_ne
#print axioms deposit24_ix_1000_live

end V2.Funds5P.InitState
