import AspisBlitzRustNV3Codec1Lane

/-! Codecs 2 & 3 (JOB nonvac2): `decode_verifier_registry_v1` and
`decode_verifier_registry_entry_v1` on abstract byte arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1
open aspis_statement.pool_v1.verifier_registry
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable

/-! ### Reusable slice/byte helpers (zero list evaluation) -/

theorem spec_res_nv {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

theorem byte_slice_eq_nv (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b (by
    intro x y; simp [core.cmp.PartialEq.ne.default, bind_tc_eq])
  obtain ⟨out, he, hp⟩ := spec_res_nv hs
  rw [he]
  cases out <;> simp_all

theorem byte_array_eq_nv {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      .ok (decide (a.val = b.val)) := by
  have hs := byte_slice_eq_nv (Array.to_slice a) (Array.to_slice b)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs

theorem byte_array_eq_zero_false_nv (a : Array U8 32#usize)
    (hne : a.val ≠ List.replicate 32 0#u8) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a (Array.repeat 32#usize 0#u8) =
      .ok false := by
  rw [byte_array_eq_nv]
  simp [-List.reduceReplicate, Array.repeat, hne]

theorem byte_array_eq_self_nv {n : Usize} (a : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a = .ok true := by
  rw [byte_array_eq_nv]; simp

theorem array_index_full_nv {N : Usize} (a : Array U8 N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
      .ok (Array.to_slice a) := by
  simp! only [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index]

theorem slice_ne_array_eq_nv
    {N : Usize} (s : Slice U8) (a : Array U8 N) (h : s.val = a.val) :
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      s (Array.to_slice a) = .ok false := by
  have hs : s = Array.to_slice a := by
    rw [Slice.eq_iff]
    simpa only [Array.to_slice, Slice.from_val] using h
  rw [hs]
  change (do let eq ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice a); Result.ok (!eq)) = .ok false
  rw [byte_slice_eq_nv]; simp

theorem copy_array_slice_nv {N : Usize} (s : Slice U8) (a : Array U8 N) (h : s.val = a.val) :
    core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 s = .ok (.Ok a) := by
  have hs : s = Array.to_slice a := by
    rw [Slice.eq_iff]
    simpa only [Array.to_slice, Slice.from_val] using h
  rw [hs]
  simp [core.array.TryFromArrayCopySlice.try_from, Array.to_slice]

theorem slice_ne_self_arr
    {N : Usize} (a : Array U8 N) :
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      (Array.to_slice a) (Array.to_slice a) = .ok false :=
  slice_ne_array_eq_nv (Array.to_slice a) a (by simp [Array.to_slice])

theorem copy_array_self_arr {N : Usize} (a : Array U8 N) :
    core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 (Array.to_slice a) = .ok (.Ok a) :=
  copy_array_slice_nv (Array.to_slice a) a (by simp [Array.to_slice])

theorem list_take_append_left {α : Type} (a b : List α) (n : Nat) (h : a.length = n) :
    (a ++ b).take n = a := by
  rw [← h, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem vec_deref_val_nv {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val]

theorem list_slice_mid {α : Type} (pre mid suf : List α) (a b : Nat)
    (ha : pre.length = a) (hb : pre.length + mid.length = b) :
    (pre ++ (mid ++ suf)).slice a b = mid := by
  simp only [List.slice, ← ha, List.drop_append_of_le_length (Nat.le_refl _),
    List.drop_length, List.nil_append]
  have hsub : b - pre.length = mid.length := by omega
  rw [hsub, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem slice_range_to_arr (s : Slice U8) (e : Usize) (a : Array U8 e)
    (hle : e.val ≤ s.val.length) (hval : s.val.take e.val = a.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := e } =
      .ok (Array.to_slice a) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Slice.length, hle, ↓reduceIte]
  apply congrArg Result.ok
  rw [Slice.eq_iff]
  simpa only [Array.to_slice, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero] using hval

theorem slice_range_arr (s : Slice U8) (a b : Usize) {N : Usize} (arr : Array U8 N)
    (hab : a.val ≤ b.val) (hbl : b.val ≤ s.val.length)
    (hval : s.val.slice a.val b.val = arr.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := a, «end» := b } = .ok (Array.to_slice arr) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.length, UScalar.le_equiv, hab, hbl, and_self, ↓reduceIte]
  apply congrArg Result.ok
  rw [Slice.eq_iff]
  simpa only [Array.to_slice, Slice.from_val] using hval

theorem slice_index_usize_nv (s : Slice U8) (i : Usize) (b : U8)
    (hget : s.val[i.val]? = some b) :
    Slice.index_usize s i = .ok b := by
  have hlt : i.val < s.val.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
    cases hget
  obtain ⟨x, hx, hp⟩ := spec_res_nv (Slice.index_usize_spec s i (by simpa [Slice.length] using hlt))
  rw [hx]
  have h1 : s.val[i.val]? = some s.val[i.val] := List.getElem?_eq_getElem hlt
  have h2 : s.val[i.val] = b := Option.some.inj (h1.symm.trans hget)
  rw [hp, h2]

theorem arr_val_len {N : Usize} (a : Array U8 N) : a.val.length = N.val := a.property

/-! ### Codec 2: `decode_verifier_registry_v1` -/

def nvRegistryRaw (pool policy : Array U8 32#usize) (bReg : U8) : List U8 :=
  POOL_V1_VERIFIER_REGISTRY_MAGIC.val ++
  ([POOL_V1_VERIFIER_REGISTRY_VERSION, 2#u8, bReg, 0#u8] ++
  (pool.val ++
  ((Array.repeat 32#usize 0#u8).val ++
  (policy.val ++
  ((core.num.U64.to_le_bytes 0#u64).val ++
  ((core.num.U64.to_le_bytes 1#u64).val ++
  (Array.repeat 8#usize 0#u8).val))))))

theorem nvRegistryRaw_len (pool policy : Array U8 32#usize) (bReg : U8) :
    (nvRegistryRaw pool policy bReg).length = 128 := by
  simp only [nvRegistryRaw, List.length_append, List.length_cons, List.length_nil, arr_val_len]
  rfl

def nvRegistryVec (pool policy : Array U8 32#usize) (bReg : U8) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (nvRegistryRaw pool policy bReg) (by
    rw [nvRegistryRaw_len]; scalar_tac)

theorem nv_decode_verifier_registry_v1
    (pool policy : Array U8 32#usize) (bReg : U8)
    (hpool : pool.val ≠ List.replicate 32 0#u8)
    (hpol : policy.val ≠ List.replicate 32 0#u8) :
    decode_verifier_registry_v1 (alloc.vec.Vec.deref (nvRegistryVec pool policy bReg)) =
      .ok (.Ok {
        flags := 2#u8
        bump := bReg
        pool := pool
        authority := Array.repeat 32#usize 0#u8
        policy_binding := policy
        generation := 0#u64
        minimum_activation_delay_slots := 1#u64 }) := by
  set s := alloc.vec.Vec.deref (nvRegistryVec pool policy bReg)
  have hsval : s.val = nvRegistryRaw pool policy bReg := by
    rw [vec_deref_val_nv, nvRegistryVec, alloc.vec.Vec.from_val]
  have hslen : s.val.length = 128 := by rw [hsval, nvRegistryRaw_len]
  have hlen : Slice.len s = 128#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hslen
  have h_magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_VERIFIER_REGISTRY_MAGIC) := by
    apply slice_range_to_arr s 4#usize POOL_V1_VERIFIER_REGISTRY_MAGIC (by rw [hslen]; decide)
    rw [hsval, nvRegistryRaw]
    exact list_take_append_left _ _ _ (arr_val_len _)
  have h_i4 : Slice.index_usize s 4#usize = .ok POOL_V1_VERIFIER_REGISTRY_VERSION := by
    apply slice_index_usize_nv s 4#usize; rw [hsval, nvRegistryRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len])]
    simp [arr_val_len]
  have h_i5 : Slice.index_usize s 5#usize = .ok 2#u8 := by
    apply slice_index_usize_nv s 5#usize; rw [hsval, nvRegistryRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]
    simp [arr_val_len]
  have h_i6 : Slice.index_usize s 6#usize = .ok bReg := by
    apply slice_index_usize_nv s 6#usize; rw [hsval, nvRegistryRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]
    simp [arr_val_len]
  have h_i7 : Slice.index_usize s 7#usize = .ok 0#u8 := by
    apply slice_index_usize_nv s 7#usize; rw [hsval, nvRegistryRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]
    simp [arr_val_len]
  have h_pool : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice pool) := by
    apply slice_range_arr s 8#usize 40#usize pool (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryRaw, ← List.append_assoc]
    exact list_slice_mid _ pool.val _ 8 40 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_auth : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice (Array.repeat 32#usize 0#u8)) := by
    apply slice_range_arr s 40#usize 72#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryRaw, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (Array.repeat 32#usize 0#u8).val _ 40 72
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_pol : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 72#usize, «end» := 104#usize } = .ok (Array.to_slice policy) := by
    apply slice_range_arr s 72#usize 104#usize policy (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ policy.val _ 72 104
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_gen : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 104#usize, «end» := 112#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes 0#u64)) := by
    apply slice_range_arr s 104#usize 112#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc]
    exact list_slice_mid _ (core.num.U64.to_le_bytes 0#u64).val _ 104 112
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_del : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 112#usize, «end» := 120#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes 1#u64)) := by
    apply slice_range_arr s 112#usize 120#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (core.num.U64.to_le_bytes 1#u64).val _ 112 120
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_res : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 120#usize, «end» := 128#usize } =
      .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) := by
    apply slice_range_arr s 120#usize 128#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    have hlast : ((((POOL_V1_VERIFIER_REGISTRY_MAGIC.val ++
      [POOL_V1_VERIFIER_REGISTRY_VERSION, 2#u8, bReg, 0#u8]) ++ pool.val) ++
      (Array.repeat 32#usize 0#u8).val) ++ policy.val) ++
      (core.num.U64.to_le_bytes 0#u64).val ++
      (core.num.U64.to_le_bytes 1#u64).val ++ (Array.repeat 8#usize 0#u8).val =
      ((((((POOL_V1_VERIFIER_REGISTRY_MAGIC.val ++
      [POOL_V1_VERIFIER_REGISTRY_VERSION, 2#u8, bReg, 0#u8]) ++ pool.val) ++
      (Array.repeat 32#usize 0#u8).val) ++ policy.val) ++
      (core.num.U64.to_le_bytes 0#u64).val) ++
      (core.num.U64.to_le_bytes 1#u64).val) ++ ((Array.repeat 8#usize 0#u8).val ++ []) := by
      simp [List.append_assoc]
    rw [hlast]
    exact list_slice_mid _ (Array.repeat 8#usize 0#u8).val [] 120 128
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_paused_flag : POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED; rfl
  have h_imm_flag : POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE; rfl
  have h_flags_mask : POOL_V1_VERIFIER_REGISTRY_FLAGS_MASK = .ok 3#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAGS_MASK
    rw [h_paused_flag, h_imm_flag]
    simp only [bind_ok, lift]; rfl
  have hg1 : (2#u8 &&& ~~~3#u8 != 0#u8) = false := by decide
  have hg2 : ((2#u8 &&& 2#u8 != 0#u8) != true) = false := by decide
  have hg3 : ¬ (1#u64 = 0#u64) := by decide
  unfold decode_verifier_registry_v1
  simp only [hlen, POOL_V1_VERIFIER_REGISTRY_BYTES, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    h_magic, bind_ok, array_index_full_nv, slice_ne_self_arr,
    h_i4, h_i5, h_i6, h_i7, h_res, h_pool, h_auth, h_pol, h_gen, h_del,
    copy_array_self_arr,
    core.result.Result.unwrap, nv_u64_bytes_roundtrip,
    validate_verifier_registry_v1, required_binding_is_zero,
    VerifierRegistryV1.is_immutable, h_flags_mask, h_imm_flag,
    byte_array_eq_zero_false_nv pool hpool,
    byte_array_eq_zero_false_nv policy hpol,
    byte_array_eq_self_nv, lift, hg1, hg2, hg3,
    core.result.Result.Insts.CoreOpsTry.branch]

/-! ### Codec 3: `decode_verifier_registry_entry_v1` -/

def nvRegistryEntryRaw (pool verifierProg profileBinding releaseBinding policyBinding : Array U8 32#usize)
    (bEntry : U8) : List U8 :=
  POOL_V1_VERIFIER_ENTRY_MAGIC.val ++
  ([POOL_V1_VERIFIER_ENTRY_VERSION, 1#u8, POOL_V1_PAIR_FOREST_TERMINAL_VERSION, bEntry] ++
  (pool.val ++
  (verifierProg.val ++
  (profileBinding.val ++
  (releaseBinding.val ++
  ((core.num.U64.to_le_bytes 0#u64).val ++
  ((core.num.U64.to_le_bytes POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT).val ++
  (policyBinding.val ++
  (Array.repeat 8#usize 0#u8).val))))))))

theorem nvRegistryEntryRaw_len (pool vp pb rb pol : Array U8 32#usize) (bEntry : U8) :
    (nvRegistryEntryRaw pool vp pb rb pol bEntry).length = 192 := by
  simp only [nvRegistryEntryRaw, List.length_append, List.length_cons, List.length_nil, arr_val_len]
  rfl

def nvRegistryEntryVec (pool vp pb rb pol : Array U8 32#usize) (bEntry : U8) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (nvRegistryEntryRaw pool vp pb rb pol bEntry) (by
    rw [nvRegistryEntryRaw_len]; scalar_tac)

theorem nv_decode_verifier_registry_entry_v1
    (pool vp pb rb pol : Array U8 32#usize) (bEntry : U8)
    (hpool : pool.val ≠ List.replicate 32 0#u8)
    (hvp : vp.val ≠ List.replicate 32 0#u8)
    (hpb : pb.val ≠ List.replicate 32 0#u8)
    (hrb : rb.val ≠ List.replicate 32 0#u8)
    (hpol : pol.val ≠ List.replicate 32 0#u8) :
    decode_verifier_registry_entry_v1
      (alloc.vec.Vec.deref (nvRegistryEntryVec pool vp pb rb pol bEntry)) =
      .ok (.Ok {
        status := .Active
        statement_version := POOL_V1_PAIR_FOREST_TERMINAL_VERSION
        bump := bEntry
        pool := pool
        verifier_program := vp
        profile_binding := pb
        release_binding := rb
        activation_slot := 0#u64
        retirement_slot := POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT
        policy_binding := pol }) := by
  set s := alloc.vec.Vec.deref (nvRegistryEntryVec pool vp pb rb pol bEntry)
  have hsval : s.val = nvRegistryEntryRaw pool vp pb rb pol bEntry := by
    rw [vec_deref_val_nv, nvRegistryEntryVec, alloc.vec.Vec.from_val]
  have hslen : s.val.length = 192 := by rw [hsval, nvRegistryEntryRaw_len]
  have hlen : Slice.len s = 192#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hslen
  have h_magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_VERIFIER_ENTRY_MAGIC) := by
    apply slice_range_to_arr s 4#usize POOL_V1_VERIFIER_ENTRY_MAGIC (by rw [hslen]; decide)
    rw [hsval, nvRegistryEntryRaw]
    exact list_take_append_left _ _ _ (arr_val_len _)
  have h_i4 : Slice.index_usize s 4#usize = .ok POOL_V1_VERIFIER_ENTRY_VERSION := by
    apply slice_index_usize_nv s 4#usize; rw [hsval, nvRegistryEntryRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len])]; simp [arr_val_len]
  have h_i5 : Slice.index_usize s 5#usize = .ok 1#u8 := by
    apply slice_index_usize_nv s 5#usize; rw [hsval, nvRegistryEntryRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i6 : Slice.index_usize s 6#usize = .ok POOL_V1_PAIR_FOREST_TERMINAL_VERSION := by
    apply slice_index_usize_nv s 6#usize; rw [hsval, nvRegistryEntryRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i7 : Slice.index_usize s 7#usize = .ok bEntry := by
    apply slice_index_usize_nv s 7#usize; rw [hsval, nvRegistryEntryRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_pool : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice pool) := by
    apply slice_range_arr s 8#usize 40#usize pool (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryEntryRaw, ← List.append_assoc]
    exact list_slice_mid _ pool.val _ 8 40 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_vp : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice vp) := by
    apply slice_range_arr s 40#usize 72#usize vp (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryEntryRaw, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ vp.val _ 40 72 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_pb : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 72#usize, «end» := 104#usize } = .ok (Array.to_slice pb) := by
    apply slice_range_arr s 72#usize 104#usize pb (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryEntryRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ pb.val _ 72 104 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_rb : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 104#usize, «end» := 136#usize } = .ok (Array.to_slice rb) := by
    apply slice_range_arr s 104#usize 136#usize rb (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryEntryRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc]
    exact list_slice_mid _ rb.val _ 104 136 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_act : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 136#usize, «end» := 144#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes 0#u64)) := by
    apply slice_range_arr s 136#usize 144#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryEntryRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (core.num.U64.to_le_bytes 0#u64).val _ 136 144
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_ret : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 144#usize, «end» := 152#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT)) := by
    apply slice_range_arr s 144#usize 152#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryEntryRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (core.num.U64.to_le_bytes POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT).val _ 144 152
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_pol : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 152#usize, «end» := 184#usize } = .ok (Array.to_slice pol) := by
    apply slice_range_arr s 152#usize 184#usize pol (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryEntryRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ pol.val _ 152 184 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_res : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 184#usize, «end» := 192#usize } =
      .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) := by
    apply slice_range_arr s 184#usize 192#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvRegistryEntryRaw]
    have hlast : POOL_V1_VERIFIER_ENTRY_MAGIC.val ++
        ([POOL_V1_VERIFIER_ENTRY_VERSION, 1#u8, POOL_V1_PAIR_FOREST_TERMINAL_VERSION, bEntry] ++
        (pool.val ++ (vp.val ++ (pb.val ++ (rb.val ++
        ((core.num.U64.to_le_bytes 0#u64).val ++
        ((core.num.U64.to_le_bytes POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT).val ++
        (pol.val ++ (Array.repeat 8#usize 0#u8).val)))))))) =
        ((((((((POOL_V1_VERIFIER_ENTRY_MAGIC.val ++
        [POOL_V1_VERIFIER_ENTRY_VERSION, 1#u8, POOL_V1_PAIR_FOREST_TERMINAL_VERSION, bEntry]) ++
        pool.val) ++ vp.val) ++ pb.val) ++ rb.val) ++
        (core.num.U64.to_le_bytes 0#u64).val) ++
        (core.num.U64.to_le_bytes POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT).val) ++
        pol.val) ++ ((Array.repeat 8#usize 0#u8).val ++ []) := by
      simp [List.append_assoc]
    rw [hlast]
    exact list_slice_mid _ (Array.repeat 8#usize 0#u8).val [] 184 192
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have hst : VerifierEntryStatusV1.Insts.CoreConvertTryFromU8PoolV1VerifierRegistryFormatError.try_from
      1#u8 = .ok (.Ok .Active) := rfl
  have hg1 : ¬ (2#u8 = 0#u8) := by decide
  unfold decode_verifier_registry_entry_v1
  simp only [hlen, POOL_V1_VERIFIER_ENTRY_BYTES, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    h_magic, bind_ok, array_index_full_nv, slice_ne_self_arr,
    h_i4, h_i5, h_i6, h_i7, h_res, h_pool, h_vp, h_pb, h_rb, h_act, h_ret, h_pol,
    hst, copy_array_self_arr,
    core.result.Result.unwrap, nv_u64_bytes_roundtrip,
    validate_verifier_registry_entry_v1, required_binding_is_zero,
    VerifierRegistryEntryV1.has_no_retirement_slot,
    POOL_V1_PAIR_FOREST_TERMINAL_VERSION, POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
    byte_array_eq_zero_false_nv pool hpool,
    byte_array_eq_zero_false_nv vp hvp,
    byte_array_eq_zero_false_nv pb hpb,
    byte_array_eq_zero_false_nv rb hrb,
    byte_array_eq_zero_false_nv pol hpol,
    lift, hg1, decide_true,
    core.result.Result.Insts.CoreOpsTry.branch]

#check @nv_decode_verifier_registry_v1
#check @nv_decode_verifier_registry_entry_v1
#print axioms nv_decode_verifier_registry_v1
#print axioms nv_decode_verifier_registry_entry_v1
end AspisBlitzRustNV
end
