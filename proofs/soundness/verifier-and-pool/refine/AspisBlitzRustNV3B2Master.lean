import AspisBlitzRustNV3B1Ckpt

/-! Part 2 (JOB nv3b): `r1_pool_adapter.decode_master_box` on abstract `d : HonestSpend.Data`.
Includes `nv_decode_pool_identity_v1`, `nv_decode_verifier_policy_v1`, and
`nv_validate_verifier_policy_gen` (reusable in `B4Stmt`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.pool_v1.format
open aspis_statement.pool_v1.pair_forest_accounts
attribute [local instance] Classical.propDecidable

/-! ### Verifier policy flags & validation (flags = 1#u8, immutable registry) -/

theorem nv_policy_registry_flag :
    POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY = .ok 1#u8 := by
  unfold POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY; rfl

theorem nv_policy_deployment_flag :
    POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT = .ok 2#u8 := by
  unfold POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT; rfl

theorem nv_policy_flags_mask :
    POOL_V1_VERIFIER_POLICY_FLAGS_MASK = .ok 3#u8 := by
  unfold POOL_V1_VERIFIER_POLICY_FLAGS_MASK
  rw [nv_policy_registry_flag, nv_policy_deployment_flag]
  simp only [bind_ok, lift]; rfl

theorem nv_validate_verifier_policy_gen
    (regId policyBinding : Array U8 32#usize)
    (hreg : regId.val ≠ List.replicate 32 0#u8)
    (hpol : policyBinding.val ≠ List.replicate 32 0#u8) :
    validate_verifier_policy_v1 {
      flags := 1#u8
      registry_program := regId
      registry_authority := Array.repeat 32#usize 0#u8
      policy_binding := policyBinding } = .ok (.Ok ()) := by
  have hmask : (1#u8 &&& (~~~ 3#u8)) = 0#u8 := by decide
  have hand1 : (1#u8 &&& 1#u8) = 1#u8 := by decide
  have hand2 : (1#u8 &&& 2#u8) = 0#u8 := by decide
  have h1ne0 : (1#u8 != 0#u8) = true := by decide
  unfold validate_verifier_policy_v1
  simp only [nv_policy_flags_mask, nv_policy_registry_flag, nv_policy_deployment_flag,
    hmask, hand1, hand2, h1ne0,
    byte_array_eq_zero_false_nv regId hreg,
    byte_array_eq_zero_false_nv policyBinding hpol,
    byte_array_eq_self_nv,
    lift, bind_ok, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-! ### Sub-codec: `decode_pool_identity_v1` (144 bytes) -/

def nvIdentityRaw (id : PoolIdentityV1) : List U8 :=
  POOL_V1_IDENTITY_MAGIC.val ++
  ([POOL_V1_IDENTITY_VERSION] ++
  ((Array.repeat 3#usize 0#u8).val ++
  (id.pool.val ++
  (id.asset_mint.val ++
  (id.token_program.val ++
  ((core.num.U32.to_le_bytes id.asset_id).val ++
  ((Array.repeat 4#usize 0#u8).val ++
  id.deployment_domain.val)))))))

theorem nvIdentityRaw_len (id : PoolIdentityV1) :
    (nvIdentityRaw id).length = 144 := by
  simp only [nvIdentityRaw, List.length_append, List.length_cons, List.length_nil, arr_val_len]
  rfl

def nvIdentityArr (id : PoolIdentityV1) : Array U8 144#usize :=
  Array.from (nvIdentityRaw id) (by rw [nvIdentityRaw_len]; rfl)

theorem nv_decode_pool_identity_v1
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (id : PoolIdentityV1) (hasset : CanonM31 id.asset_id) :
    decode_pool_identity_v1 (Array.to_slice (nvIdentityArr id)) = .ok (.Ok id) := by
  set s := Array.to_slice (nvIdentityArr id)
  have hsval : s.val = nvIdentityRaw id := by
    simp only [s, Array.to_slice, Slice.from_val, nvIdentityArr, Array.from_val]
  have hslen : s.val.length = 144 := by rw [hsval, nvIdentityRaw_len]
  have hlen : Slice.len s = 144#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hslen
  have h_magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_IDENTITY_MAGIC) := by
    apply slice_range_to_arr s 4#usize POOL_V1_IDENTITY_MAGIC (by rw [hslen]; decide)
    rw [hsval, nvIdentityRaw]
    exact list_take_append_left _ _ _ (arr_val_len _)
  have h_i4 : Slice.index_usize s 4#usize = .ok POOL_V1_IDENTITY_VERSION := by
    apply slice_index_usize_nv s 4#usize; rw [hsval, nvIdentityRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len])]; simp [arr_val_len]
  have h_r1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 5#usize, «end» := 8#usize } = .ok (Array.to_slice (Array.repeat 3#usize 0#u8)) := by
    apply slice_range_arr s 5#usize 8#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvIdentityRaw, ← List.append_assoc]
    exact list_slice_mid _ (Array.repeat 3#usize 0#u8).val _ 5 8 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_pool : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice id.pool) := by
    apply slice_range_arr s 8#usize 40#usize id.pool (by decide) (by rw [hslen]; decide)
    rw [hsval, nvIdentityRaw, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ id.pool.val _ 8 40 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_mint : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice id.asset_mint) := by
    apply slice_range_arr s 40#usize 72#usize id.asset_mint (by decide) (by rw [hslen]; decide)
    rw [hsval, nvIdentityRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ id.asset_mint.val _ 40 72 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_tok : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 72#usize, «end» := 104#usize } = .ok (Array.to_slice id.token_program) := by
    apply slice_range_arr s 72#usize 104#usize id.token_program (by decide) (by rw [hslen]; decide)
    rw [hsval, nvIdentityRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc]
    exact list_slice_mid _ id.token_program.val _ 72 104 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_aid : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 104#usize, «end» := 108#usize } =
      .ok (Array.to_slice (core.num.U32.to_le_bytes id.asset_id)) := by
    apply slice_range_arr s 104#usize 108#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvIdentityRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (core.num.U32.to_le_bytes id.asset_id).val _ 104 108
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_r2 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 108#usize, «end» := 112#usize } = .ok (Array.to_slice (Array.repeat 4#usize 0#u8)) := by
    apply slice_range_arr s 108#usize 112#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvIdentityRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (Array.repeat 4#usize 0#u8).val _ 108 112
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_dom : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 112#usize, «end» := 144#usize } = .ok (Array.to_slice id.deployment_domain) := by
    apply slice_range_arr s 112#usize 144#usize id.deployment_domain (by decide) (by rw [hslen]; decide)
    rw [hsval, nvIdentityRaw]
    have hlast : POOL_V1_IDENTITY_MAGIC.val ++
        ([POOL_V1_IDENTITY_VERSION] ++ ((Array.repeat 3#usize 0#u8).val ++
        (id.pool.val ++ (id.asset_mint.val ++ (id.token_program.val ++
        ((core.num.U32.to_le_bytes id.asset_id).val ++
        ((Array.repeat 4#usize 0#u8).val ++ id.deployment_domain.val))))))) =
        (((((((POOL_V1_IDENTITY_MAGIC.val ++ [POOL_V1_IDENTITY_VERSION]) ++
          (Array.repeat 3#usize 0#u8).val) ++ id.pool.val) ++ id.asset_mint.val) ++
          id.token_program.val) ++ (core.num.U32.to_le_bytes id.asset_id).val) ++
          (Array.repeat 4#usize 0#u8).val) ++ (id.deployment_domain.val ++ []) := by
      simp [List.append_assoc]
    rw [hlast]
    exact list_slice_mid _ id.deployment_domain.val [] 112 144
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have hasset_not_ge : ¬ (id.asset_id ≥ aspis_core.field.P) := by
    have hlt := nv_m31_lt_P id.asset_id hasset
    simp only [ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv] at hlt ⊢
    omega
  unfold decode_pool_identity_v1
  simp only [hlen, POOL_V1_IDENTITY_BYTES,
    h_magic, slice_ne_self_arr ContractNe, h_i4, h_r1, h_r2,
    h_pool, h_mint, h_tok, h_aid, h_dom,
    copy_array_self_arr, core.result.Result.unwrap, nv_u32_bytes_roundtrip,
    hasset_not_ge, bind_ok, lift, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-! ### Sub-codec: `decode_verifier_policy_v1` (104 bytes, flags = 1#u8) -/

def nvPolicyRaw (regId policyBinding : Array U8 32#usize) : List U8 :=
  POOL_V1_VERIFIER_POLICY_MAGIC.val ++
  ([POOL_V1_VERIFIER_POLICY_VERSION, 1#u8] ++
  ((Array.repeat 2#usize 0#u8).val ++
  (regId.val ++
  ((Array.repeat 32#usize 0#u8).val ++
  policyBinding.val))))

theorem nvPolicyRaw_len (regId policyBinding : Array U8 32#usize) :
    (nvPolicyRaw regId policyBinding).length = 104 := by
  simp only [nvPolicyRaw, List.length_append, List.length_cons, List.length_nil, arr_val_len]
  rfl

def nvPolicyArr (regId policyBinding : Array U8 32#usize) : Array U8 104#usize :=
  Array.from (nvPolicyRaw regId policyBinding) (by rw [nvPolicyRaw_len]; rfl)

theorem nv_decode_verifier_policy_v1
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (regId policyBinding : Array U8 32#usize)
    (hreg : regId.val ≠ List.replicate 32 0#u8)
    (hpol : policyBinding.val ≠ List.replicate 32 0#u8) :
    decode_verifier_policy_v1 (Array.to_slice (nvPolicyArr regId policyBinding)) =
      .ok (.Ok {
        flags := 1#u8
        registry_program := regId
        registry_authority := Array.repeat 32#usize 0#u8
        policy_binding := policyBinding }) := by
  set s := Array.to_slice (nvPolicyArr regId policyBinding)
  have hsval : s.val = nvPolicyRaw regId policyBinding := by
    simp only [s, Array.to_slice, Slice.from_val, nvPolicyArr, Array.from_val]
  have hslen : s.val.length = 104 := by rw [hsval, nvPolicyRaw_len]
  have hlen : Slice.len s = 104#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hslen
  have h_magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_VERIFIER_POLICY_MAGIC) := by
    apply slice_range_to_arr s 4#usize POOL_V1_VERIFIER_POLICY_MAGIC (by rw [hslen]; decide)
    rw [hsval, nvPolicyRaw]
    exact list_take_append_left _ _ _ (arr_val_len _)
  have h_i4 : Slice.index_usize s 4#usize = .ok POOL_V1_VERIFIER_POLICY_VERSION := by
    apply slice_index_usize_nv s 4#usize; rw [hsval, nvPolicyRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len])]; simp [arr_val_len]
  have h_i5 : Slice.index_usize s 5#usize = .ok 1#u8 := by
    apply slice_index_usize_nv s 5#usize; rw [hsval, nvPolicyRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_r : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 6#usize, «end» := 8#usize } = .ok (Array.to_slice (Array.repeat 2#usize 0#u8)) := by
    apply slice_range_arr s 6#usize 8#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvPolicyRaw, ← List.append_assoc]
    exact list_slice_mid _ (Array.repeat 2#usize 0#u8).val _ 6 8
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_reg : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice regId) := by
    apply slice_range_arr s 8#usize 40#usize regId (by decide) (by rw [hslen]; decide)
    rw [hsval, nvPolicyRaw, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ regId.val _ 8 40 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_auth : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice (Array.repeat 32#usize 0#u8)) := by
    apply slice_range_arr s 40#usize 72#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvPolicyRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (Array.repeat 32#usize 0#u8).val _ 40 72
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_pol : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 72#usize, «end» := 104#usize } = .ok (Array.to_slice policyBinding) := by
    apply slice_range_arr s 72#usize 104#usize policyBinding (by decide) (by rw [hslen]; decide)
    rw [hsval, nvPolicyRaw]
    have hlast : POOL_V1_VERIFIER_POLICY_MAGIC.val ++
        ([POOL_V1_VERIFIER_POLICY_VERSION, 1#u8] ++ ((Array.repeat 2#usize 0#u8).val ++
        (regId.val ++ ((Array.repeat 32#usize 0#u8).val ++ policyBinding.val)))) =
        ((((POOL_V1_VERIFIER_POLICY_MAGIC.val ++ [POOL_V1_VERIFIER_POLICY_VERSION, 1#u8]) ++
          (Array.repeat 2#usize 0#u8).val) ++ regId.val) ++ (Array.repeat 32#usize 0#u8).val) ++
          (policyBinding.val ++ []) := by
      simp [List.append_assoc]
    rw [hlast]
    exact list_slice_mid _ policyBinding.val [] 72 104
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have hv := nv_validate_verifier_policy_gen regId policyBinding hreg hpol
  unfold decode_verifier_policy_v1
  simp only [hlen, POOL_V1_VERIFIER_POLICY_BYTES,
    h_magic, slice_ne_self_arr ContractNe, h_i4, h_i5, h_r,
    h_reg, h_auth, h_pol, copy_array_self_arr, core.result.Result.unwrap,
    hv, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-! ### Part 2: `r1_pool_adapter.decode_master_box` (384 bytes) -/

def nvMasterFormatBinding : Array U8 32#usize :=
  Array.make 32#usize
    ([65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 70#u8, 79#u8, 82#u8, 69#u8, 83#u8, 84#u8, 56#u8,
      2#u8, 2#u8, 2#u8, 8#u8, 1#u8, 20#u8, 1#u8] ++ List.replicate 13 0#u8) (by simp)

theorem nv_master_format_binding_val :
    POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING = .ok nvMasterFormatBinding := by
  unfold POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING POOL_V1_PAIR_FOREST_LANE_COUNT
    POOL_V1_TREE_DEPTH
  rw [nv_cast8_u8, nv_cast20_u8]
  simp only [lift, bind_ok, POOL_V1_PAIR_FOREST_MASTER_VERSION, POOL_V1_PAIR_FOREST_LANE_VERSION,
    POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION, POOL_V1_DIGEST_ENCODING_VERSION]
  rfl

theorem nv_master_policy_offset : MASTER_POLICY_OFFSET = .ok 208#usize := by
  unfold MASTER_POLICY_OFFSET MASTER_IDENTITY_OFFSET POOL_V1_IDENTITY_BYTES
  exact AspisRefine.Parser.usize_add_result _ _ _ (by scalar_tac)

def nvMasterRaw (id : PoolIdentityV1) (regId policyBinding : Array U8 32#usize)
    (bMaster : U8) : List U8 :=
  POOL_V1_PAIR_FOREST_MASTER_MAGIC.val ++
  ([POOL_V1_PAIR_FOREST_MASTER_VERSION, 8#u8, POOL_V1_DIGEST_ENCODING_VERSION, bMaster] ++
  (nvMasterFormatBinding.val ++
  ((core.num.U64.to_le_bytes 1#u64).val ++
  ([POOL_V1_PAIR_FOREST_ALL_LANES_MASK, 1#u8] ++
  ((Array.repeat 14#usize 0#u8).val ++
  ((nvIdentityArr id).val ++
  ((nvPolicyArr regId policyBinding).val ++
  ((Array.repeat 8#usize 0#u8).val ++
  (Array.repeat 64#usize 0#u8).val))))))))

theorem nvMasterRaw_len (id : PoolIdentityV1) (regId policyBinding : Array U8 32#usize)
    (bMaster : U8) :
    (nvMasterRaw id regId policyBinding bMaster).length = 384 := by
  simp only [nvMasterRaw, List.length_append, List.length_cons, List.length_nil, arr_val_len]
  rfl

def nvMasterVec (id : PoolIdentityV1) (regId policyBinding : Array U8 32#usize)
    (bMaster : U8) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (nvMasterRaw id regId policyBinding bMaster) (by
    rw [nvMasterRaw_len]; scalar_tac)

def nvAssetMintBytes : Array U8 32#usize :=
  bytes32Of ⟨(7 : Fin 256) :: List.replicate 31 0, by simp⟩

def nvTokenProgramBytes : Array U8 32#usize :=
  bytes32Of ⟨(8 : Fin 256) :: List.replicate 31 0, by simp⟩

def nvMasterIdentityOf (d : HonestSpend.Data) : PoolIdentityV1 where
  pool := bytes32Of d.pool
  asset_mint := nvAssetMintBytes
  token_program := nvTokenProgramBytes
  asset_id := m31Of d.asset
  deployment_domain := bytes32Of d.domain

def nvMasterOf (d : HonestSpend.Data) (regId : Array U8 32#usize) (bMaster : U8) :
    PoolV1PairForestMasterV1 where
  bump := bMaster
  identity := nvMasterIdentityOf d
  verifier_policy := {
    flags := 1#u8
    registry_program := regId
    registry_authority := Array.repeat 32#usize 0#u8
    policy_binding := r1_pool_adapter.AUDIT_POLICY_BINDING }
  initialized_lane_mask := POOL_V1_PAIR_FOREST_ALL_LANES_MASK
  has_checkpoint := true
  next_checkpoint_sequence := 1#u64
  last_checkpoint_lane_sequences := Array.repeat 8#usize 0#u64

theorem nv_decode_master_v1_gen
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (id : PoolIdentityV1) (regId policyBinding : Array U8 32#usize) (bMaster : U8)
    (hpool : id.pool.val ≠ List.replicate 32 0#u8)
    (hmint : id.asset_mint.val ≠ List.replicate 32 0#u8)
    (htok : id.token_program.val ≠ List.replicate 32 0#u8)
    (hdom : id.deployment_domain.val ≠ List.replicate 32 0#u8)
    (hasset : CanonM31 id.asset_id)
    (hreg : regId.val ≠ List.replicate 32 0#u8)
    (hpol : policyBinding.val ≠ List.replicate 32 0#u8) :
    decode_pool_v1_pair_forest_master_v1
      (alloc.vec.Vec.deref (nvMasterVec id regId policyBinding bMaster)) =
      .ok (.Ok {
        bump := bMaster
        identity := id
        verifier_policy := {
          flags := 1#u8
          registry_program := regId
          registry_authority := Array.repeat 32#usize 0#u8
          policy_binding := policyBinding }
        initialized_lane_mask := POOL_V1_PAIR_FOREST_ALL_LANES_MASK
        has_checkpoint := true
        next_checkpoint_sequence := 1#u64
        last_checkpoint_lane_sequences := Array.repeat 8#usize 0#u64 }) := by
  set s := alloc.vec.Vec.deref (nvMasterVec id regId policyBinding bMaster)
  have hsval : s.val = nvMasterRaw id regId policyBinding bMaster := by
    rw [vec_deref_val_nv, nvMasterVec, alloc.vec.Vec.from_val]
  have hslen : s.val.length = 384 := by rw [hsval, nvMasterRaw_len]
  have hlen : Slice.len s = 384#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hslen
  have h_magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_PAIR_FOREST_MASTER_MAGIC) := by
    apply slice_range_to_arr s 4#usize POOL_V1_PAIR_FOREST_MASTER_MAGIC (by rw [hslen]; decide)
    rw [hsval, nvMasterRaw]
    exact list_take_append_left _ _ _ (arr_val_len _)
  have h_i4 : Slice.index_usize s 4#usize = .ok POOL_V1_PAIR_FOREST_MASTER_VERSION := by
    apply slice_index_usize_nv s 4#usize; rw [hsval, nvMasterRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len])]; simp [arr_val_len]
  have h_i5 : Slice.index_usize s 5#usize = .ok 8#u8 := by
    apply slice_index_usize_nv s 5#usize; rw [hsval, nvMasterRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i6 : Slice.index_usize s 6#usize = .ok POOL_V1_DIGEST_ENCODING_VERSION := by
    apply slice_index_usize_nv s 6#usize; rw [hsval, nvMasterRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i7 : Slice.index_usize s 7#usize = .ok bMaster := by
    apply slice_index_usize_nv s 7#usize; rw [hsval, nvMasterRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_fmt : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice nvMasterFormatBinding) := by
    apply slice_range_arr s 8#usize 40#usize nvMasterFormatBinding (by decide) (by rw [hslen]; decide)
    rw [hsval, nvMasterRaw, ← List.append_assoc]
    exact list_slice_mid _ nvMasterFormatBinding.val _ 8 40 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_next : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 40#usize, «end» := 48#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes 1#u64)) := by
    apply slice_range_arr s 40#usize 48#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvMasterRaw, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (core.num.U64.to_le_bytes 1#u64).val _ 40 48
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_i48 : Slice.index_usize s 48#usize = .ok POOL_V1_PAIR_FOREST_ALL_LANES_MASK := by
    apply slice_index_usize_nv s 48#usize
    rw [hsval, nvMasterRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    rw [List.getElem?_append_right (by simp [arr_val_len])]
    simp [arr_val_len]
  have h_i49 : Slice.index_usize s 49#usize = .ok 1#u8 := by
    apply slice_index_usize_nv s 49#usize
    rw [hsval, nvMasterRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    rw [List.getElem?_append_right (by simp [arr_val_len])]
    simp [arr_val_len]
  have h_r1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 50#usize, «end» := 64#usize } = .ok (Array.to_slice (Array.repeat 14#usize 0#u8)) := by
    apply slice_range_arr s 50#usize 64#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvMasterRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc]
    exact list_slice_mid _ (Array.repeat 14#usize 0#u8).val _ 50 64
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_id : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 64#usize, «end» := 208#usize } = .ok (Array.to_slice (nvIdentityArr id)) := by
    apply slice_range_arr s 64#usize 208#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvMasterRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (nvIdentityArr id).val _ 64 208
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_pol : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 208#usize, «end» := 312#usize } =
      .ok (Array.to_slice (nvPolicyArr regId policyBinding)) := by
    apply slice_range_arr s 208#usize 312#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvMasterRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (nvPolicyArr regId policyBinding).val _ 208 312
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_r2 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 312#usize, «end» := 320#usize } = .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) := by
    apply slice_range_arr s 312#usize 320#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvMasterRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (Array.repeat 8#usize 0#u8).val _ 312 320
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_lanes_slice : s.val.slice 320 (320 + 64) = List.replicate 64 0#u8 := by
    have hm64 : s.val.slice 320 384 = (Array.repeat 64#usize 0#u8).val := by
      rw [hsval, nvMasterRaw]
      have hlast : POOL_V1_PAIR_FOREST_MASTER_MAGIC.val ++
          ([POOL_V1_PAIR_FOREST_MASTER_VERSION, 8#u8, POOL_V1_DIGEST_ENCODING_VERSION, bMaster] ++
          (nvMasterFormatBinding.val ++ ((core.num.U64.to_le_bytes 1#u64).val ++
          ([POOL_V1_PAIR_FOREST_ALL_LANES_MASK, 1#u8] ++ ((Array.repeat 14#usize 0#u8).val ++
          ((nvIdentityArr id).val ++ ((nvPolicyArr regId policyBinding).val ++
          ((Array.repeat 8#usize 0#u8).val ++ (Array.repeat 64#usize 0#u8).val)))))))) =
          ((((((((POOL_V1_PAIR_FOREST_MASTER_MAGIC.val ++
            [POOL_V1_PAIR_FOREST_MASTER_VERSION, 8#u8, POOL_V1_DIGEST_ENCODING_VERSION, bMaster]) ++
            nvMasterFormatBinding.val) ++ (core.num.U64.to_le_bytes 1#u64).val) ++
            [POOL_V1_PAIR_FOREST_ALL_LANES_MASK, 1#u8]) ++ (Array.repeat 14#usize 0#u8).val) ++
            (nvIdentityArr id).val) ++ (nvPolicyArr regId policyBinding).val) ++
            (Array.repeat 8#usize 0#u8).val) ++ ((Array.repeat 64#usize 0#u8).val ++ []) := by
        simp [List.append_assoc]
      rw [hlast]
      exact list_slice_mid _ (Array.repeat 64#usize 0#u8).val [] 320 384
        (by simp [arr_val_len]) (by simp [arr_val_len])
    simpa [Array.repeat_val] using hm64
  have h_lanes : lane_sequences_at s 320#usize = .ok (Array.repeat 8#usize 0#u64) :=
    nv_lane_sequences_at_zero s 320#usize (by rw [hslen]; decide) h_lanes_slice
  have h_id_dec := nv_decode_pool_identity_v1 ContractNe id hasset
  have h_pol_dec := nv_decode_verifier_policy_v1 ContractNe regId policyBinding hreg hpol
  have h_pol_val := nv_validate_verifier_policy_gen regId policyBinding hreg hpol
  have h_1ne0_u64 : ¬ (1#u64 = 0#u64) := by decide
  have h_val_master : validate_master {
      bump := bMaster
      identity := id
      verifier_policy := {
        flags := 1#u8
        registry_program := regId
        registry_authority := Array.repeat 32#usize 0#u8
        policy_binding := policyBinding }
      initialized_lane_mask := POOL_V1_PAIR_FOREST_ALL_LANES_MASK
      has_checkpoint := true
      next_checkpoint_sequence := 1#u64
      last_checkpoint_lane_sequences := Array.repeat 8#usize 0#u64 } = .ok (.Ok ()) := by
    unfold validate_master
    simp only [byte_array_eq_zero_false_nv id.pool hpool,
      byte_array_eq_zero_false_nv id.asset_mint hmint,
      byte_array_eq_zero_false_nv id.token_program htok,
      byte_array_eq_zero_false_nv id.deployment_domain hdom,
      h_pol_val, nv_any_lane_seq_above_cap_zero, h_1ne0_u64,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, lift, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  unfold decode_pool_v1_pair_forest_master_v1
  simp only [hlen, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    POOL_V1_PAIR_FOREST_LANE_COUNT, nv_cast8_u8,
    MASTER_HAS_CHECKPOINT_OFFSET, MASTER_IDENTITY_OFFSET, MASTER_LAST_SEQUENCES_OFFSET,
    MASTER_INITIALIZED_MASK_OFFSET, MASTER_NEXT_CHECKPOINT_OFFSET, nv_master_policy_offset,
    nv_master_format_binding_val,
    h_magic, slice_ne_self_arr ContractNe, h_i4, h_i5, h_i6, h_i7, h_fmt,
    h_r1, nv_any_nonzero_byte_zero, h_r2, h_i48, h_i49, h_id, h_pol, h_next,
    h_id_dec, h_pol_dec, h_lanes, h_val_master,
    copy_array_self_arr, core.result.Result.unwrap, nv_u64_bytes_roundtrip,
    core.convert.num.FromU8Bool.from,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, lift, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  simp [UScalar.ofNatCore]

theorem nv_asset_mint_nonzero : nvAssetMintBytes.val ≠ List.replicate 32 0#u8 := by
  intro h
  have := congrArg List.head? h
  simp [nvAssetMintBytes, bytes32Of, u8Of] at this

theorem nv_token_program_nonzero : nvTokenProgramBytes.val ≠ List.replicate 32 0#u8 := by
  intro h
  have := congrArg List.head? h
  simp [nvTokenProgramBytes, bytes32Of, u8Of] at this

theorem nv_audit_policy_binding_nonzero :
    r1_pool_adapter.AUDIT_POLICY_BINDING.val ≠ List.replicate 32 0#u8 := by
  intro h
  have := congrArg List.head? h
  simp [r1_pool_adapter.AUDIT_POLICY_BINDING] at this

theorem nv_decode_master_box
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (d : HonestSpend.Data) (regId : Array U8 32#usize) (bMaster : U8)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hreg : regId.val ≠ List.replicate 32 0#u8) :
    r1_pool_adapter.decode_master_box
      (alloc.vec.Vec.deref (nvMasterVec (nvMasterIdentityOf d) regId
        r1_pool_adapter.AUDIT_POLICY_BINDING bMaster)) =
      .ok (.Ok (nvMasterOf d regId bMaster)) := by
  have hd := nv_decode_master_v1_gen ContractNe (nvMasterIdentityOf d) regId
    r1_pool_adapter.AUDIT_POLICY_BINDING bMaster
    hpool nv_asset_mint_nonzero nv_token_program_nonzero hdom
    (m31Of_canon d.asset) hreg nv_audit_policy_binding_nonzero
  unfold r1_pool_adapter.decode_master_box nvMasterOf
  simp only [hd, bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]

#check @nv_decode_master_v1_gen
#check @nv_decode_master_box
#print axioms nv_decode_master_v1_gen
#print axioms nv_decode_master_box
end AspisBlitzRustNV
end
