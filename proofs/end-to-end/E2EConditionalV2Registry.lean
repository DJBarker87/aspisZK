import AspisV2Codec35
import AspisV2EntryDecode35
import AspisAdapterRegistry
import E2EConditionalForgeryProof

/-!
# E2EConditionalV2Registry — Cross-Field Consistent V2 Verifier Registry, Entry, Proof, and Checkpoint Buffers (B12-4)

Lightweight module proving:
1. `mkConcreteRegV2Vec poolBytes regProgBytes` (`256` B) and `mkConcreteEntryV2Vec poolBytes verProgBytes`
   (`320` B) decode under BOTH `AspisX2` (Pool crate) and `AspisX1` (Verifier crate)
   `decode_verifier_registry_v2` / `decode_verifier_registry_entry_v2` AND satisfy the adapter's
   cross-field consistency checks (`r1_pool_adapter.rs:602-648`):
   - `reg.pool = poolBytes`, `reg.registry_program = regProgBytes`,
   - `reg.authority = ZeroKey35`, `reg.policy_binding = r1_pool_adapter.AUDIT_POLICY_BINDING`,
   - `VerifierRegistryV2.is_immutable reg = .ok true`, `VerifierRegistryV2.is_paused reg = .ok false`,
   - `entry.pool = poolBytes`, `entry.verifier_program = verProgBytes`,
   - `entry.policy_binding = r1_pool_adapter.AUDIT_POLICY_BINDING`,
   - `entry.profile_binding = r1_pool_adapter.PROFILE_BINDING`,
   - `entry.release_binding = r1_pool_adapter.RELEASE_BINDING`,
   - `entry.statement_version = POOL_V1_PAIR_FOREST_TERMINAL_VERSION` (`2#u8`),
   - `entry.loader_program = reg.loader_program`,
   - `entry.expected_upgrade_authority = ZeroKey35`,
   - `entry.status = .Active` and `VerifierRegistryEntryV2.is_active_at entry slot = .ok true` for `1 ≤ slot`.
2. Non-zero proof and checkpoint buffers matching devnet sizes and framing:
   - `concreteProofVec` (`56,503` B = non-zero `688`-byte `"ASVA"` header ++ `validShapeProof55815`,
     Variant::S2 tag byte `(drop 688)[8]? = some 2#u8`, passing `parse_packed_shape` and `canonical_scan`),
   - `concreteForgedProofVec` (`56,503` B = non-zero `688`-byte `"ASVA"` header ++ `forgedProof55815`),
   - `concreteVerifierCkptVec` (`1,768` non-zero bytes matching `verifier::checkpoint_size(Variant::S2)`).

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AspisE2E.ConditionalV2Registry

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisRefine.Pool (u64_bytes_roundtrip)
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open AspisRefine.BorrowFix35
  (ZeroKey35 RegistryV2Value35 registryV2Image35 EntryV2Value35 entryV2Image35
   registry_v2_parts35 registry_v2_decode35 entry_v2_parts35 entry_v2_decode35)
open AspisE2E.ConditionalForgery
  (forgedProof55815 forgedProof55815_len validShapeProof55815 validShapeProof55815_len
   validShapeProof55815_tag validShapeProof55815_parse_and_scan)

private theorem le_usize_max_256 : 256 ≤ Usize.max := by scalar_tac
private theorem le_usize_max_320 : 320 ≤ Usize.max := by scalar_tac
private theorem le_usize_max_1768 : 1768 ≤ Usize.max := by scalar_tac
private theorem le_usize_max_56503 : 56503 ≤ Usize.max := by scalar_tac

def tagArray32 (t : U8) : Array U8 32#usize :=
  Array.make 32#usize (t :: List.replicate 31 0#u8) (by simp)

theorem tagArray32_nonzero (t : U8) (ht : t ≠ 0#u8) :
    NonzeroBytes18 (tagArray32 t) := by
  intro hEq
  have h0 := congrArg (fun l : List U8 => l[0]?) hEq
  simp [tagArray32] at h0
  exact ht h0

theorem auditPolicyBinding_nonzero :
    NonzeroBytes18 AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING := by
  intro hEq
  have h0 := congrArg (fun l : List U8 => l[0]?) hEq
  unfold AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING at h0
  simp at h0

theorem profileBinding_nonzero :
    NonzeroBytes18 AspisX1.r1_pool_adapter.PROFILE_BINDING := by
  intro hEq
  have h0 := congrArg (fun l : List U8 => l[0]?) hEq
  unfold AspisX1.r1_pool_adapter.PROFILE_BINDING at h0
  simp at h0

theorem releaseBinding_nonzero :
    NonzeroBytes18 AspisX1.r1_pool_adapter.RELEASE_BINDING := by
  intro hEq
  have h0 := congrArg (fun l : List U8 => l[0]?) hEq
  unfold AspisX1.r1_pool_adapter.RELEASE_BINDING at h0
  simp at h0

/-- Parameterized 256-byte V2 immutable verifier registry image bound to `(poolBytes, regProgBytes)`
and `AUDIT_POLICY_BINDING`. -/
def mkConcreteRegV2Array (poolBytes regProgBytes : Array U8 32#usize) : Array U8 256#usize :=
  registryV2Image35 poolBytes AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING regProgBytes
    (tagArray32 4#u8) (tagArray32 5#u8) (tagArray32 6#u8) 254#u8 253#u8 1#u64 1#u64

/-- Parameterized 320-byte V2 active verifier registry entry image bound to `(poolBytes, verProgBytes)`,
`AUDIT_POLICY_BINDING`, `PROFILE_BINDING`, `RELEASE_BINDING`, and matching `loader_program`. -/
def mkConcreteEntryV2Array (poolBytes verProgBytes : Array U8 32#usize) : Array U8 320#usize :=
  entryV2Image35 poolBytes verProgBytes
    AspisX1.r1_pool_adapter.PROFILE_BINDING AspisX1.r1_pool_adapter.RELEASE_BINDING
    (tagArray32 4#u8) (tagArray32 10#u8) (tagArray32 11#u8)
    AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING 252#u8 251#u8 1#u64

/-- Parameterized `Vec U8` for `mkConcreteRegV2Array` (`length = 256`). -/
def mkConcreteRegV2Vec (poolBytes regProgBytes : Array U8 32#usize) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (mkConcreteRegV2Array poolBytes regProgBytes).val
    (by rw [(mkConcreteRegV2Array poolBytes regProgBytes).property]; exact le_usize_max_256)

/-- Parameterized `Vec U8` for `mkConcreteEntryV2Array` (`length = 320`). -/
def mkConcreteEntryV2Vec (poolBytes verProgBytes : Array U8 32#usize) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (mkConcreteEntryV2Array poolBytes verProgBytes).val
    (by rw [(mkConcreteEntryV2Array poolBytes verProgBytes).property]; exact le_usize_max_320)

theorem mkConcreteRegV2Vec_len (poolBytes regProgBytes : Array U8 32#usize) :
    (mkConcreteRegV2Vec poolBytes regProgBytes).val.length = 256 := by
  change (alloc.vec.Vec.from (mkConcreteRegV2Array poolBytes regProgBytes).val _).val.length = 256
  rw [alloc.vec.Vec.from_val]
  exact (mkConcreteRegV2Array poolBytes regProgBytes).property

theorem mkConcreteEntryV2Vec_len (poolBytes verProgBytes : Array U8 32#usize) :
    (mkConcreteEntryV2Vec poolBytes verProgBytes).val.length = 320 := by
  change (alloc.vec.Vec.from (mkConcreteEntryV2Array poolBytes verProgBytes).val _).val.length = 320
  rw [alloc.vec.Vec.from_val]
  exact (mkConcreteEntryV2Array poolBytes verProgBytes).property

private theorem mkConcreteRegV2Vec_deref (poolBytes regProgBytes : Array U8 32#usize) :
    (mkConcreteRegV2Vec poolBytes regProgBytes).deref =
      Array.to_slice (mkConcreteRegV2Array poolBytes regProgBytes) := by
  apply (Slice.eq_iff _ _).mpr
  dsimp only [mkConcreteRegV2Vec, alloc.vec.Vec.deref, Array.to_slice]
  rw [Slice.from_val, alloc.vec.Vec.from_val, Slice.from_val]

private theorem mkConcreteEntryV2Vec_deref (poolBytes verProgBytes : Array U8 32#usize) :
    (mkConcreteEntryV2Vec poolBytes verProgBytes).deref =
      Array.to_slice (mkConcreteEntryV2Array poolBytes verProgBytes) := by
  apply (Slice.eq_iff _ _).mpr
  dsimp only [mkConcreteEntryV2Vec, alloc.vec.Vec.deref, Array.to_slice]
  rw [Slice.from_val, alloc.vec.Vec.from_val, Slice.from_val]

/-- Exact `AspisX2` decoded V2 registry value for `mkConcreteRegV2Vec`. -/
def expectedRegV2_x2 (poolBytes regProgBytes : Array U8 32#usize) :
    AspisX2.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2 :=
  RegistryV2Value35 poolBytes AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING regProgBytes
    (tagArray32 4#u8) (tagArray32 5#u8) (tagArray32 6#u8) 254#u8 253#u8 1#u64 1#u64

/-- Exact `AspisX1` decoded V2 registry value for `mkConcreteRegV2Vec`. -/
def expectedRegV2_x1 (poolBytes regProgBytes : Array U8 32#usize) :
    AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2 :=
  ⟨2#u8, 254#u8, poolBytes, ZeroKey35, AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING,
   1#u64, 1#u64, regProgBytes, tagArray32 4#u8, tagArray32 5#u8, 253#u8, tagArray32 6#u8⟩

/-- Exact `AspisX2` decoded V2 entry value for `mkConcreteEntryV2Vec`. -/
def expectedEntryV2_x2 (poolBytes verProgBytes : Array U8 32#usize) :
    AspisX2.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2 :=
  EntryV2Value35 poolBytes verProgBytes
    AspisX1.r1_pool_adapter.PROFILE_BINDING AspisX1.r1_pool_adapter.RELEASE_BINDING
    (tagArray32 4#u8) (tagArray32 10#u8) (tagArray32 11#u8)
    AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING 252#u8 251#u8 1#u64

/-- Exact `AspisX1` decoded V2 entry value for `mkConcreteEntryV2Vec`. -/
def expectedEntryV2_x1 (poolBytes verProgBytes : Array U8 32#usize) :
    AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2 :=
  ⟨.Active, 2#u8, 252#u8, poolBytes, verProgBytes,
   AspisX1.r1_pool_adapter.PROFILE_BINDING, AspisX1.r1_pool_adapter.RELEASE_BINDING,
   tagArray32 4#u8, tagArray32 10#u8, 251#u8, tagArray32 11#u8, ZeroKey35,
   1#u64, core.num.U64.MAX, AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING⟩

theorem mkConcreteRegV2_decode_x2 (poolBytes regProgBytes : Array U8 32#usize)
    (hPoolNz : NonzeroBytes18 poolBytes) (hRegNz : NonzeroBytes18 regProgBytes) :
    AspisX2.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2
      (mkConcreteRegV2Vec poolBytes regProgBytes).deref =
      .ok (.Ok (expectedRegV2_x2 poolBytes regProgBytes)) := by
  rw [mkConcreteRegV2Vec_deref]
  have hNz : ∀ b ∈ [poolBytes, AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING, regProgBytes,
      tagArray32 4#u8, tagArray32 5#u8, tagArray32 6#u8], NonzeroBytes18 b := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPoolNz
    · exact auditPolicyBinding_nonzero
    · exact hRegNz
    · exact tagArray32_nonzero 4#u8 (by decide)
    · exact tagArray32_nonzero 5#u8 (by decide)
    · exact tagArray32_nonzero 6#u8 (by decide)
  exact registry_v2_decode35 _ _ _ _ _ _ 254#u8 253#u8 1#u64 1#u64 hNz (by decide)

theorem mkConcreteEntryV2_decode_x2 (poolBytes verProgBytes : Array U8 32#usize)
    (hPoolNz : NonzeroBytes18 poolBytes) (hVerNz : NonzeroBytes18 verProgBytes) :
    AspisX2.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2
      (mkConcreteEntryV2Vec poolBytes verProgBytes).deref =
      .ok (.Ok (expectedEntryV2_x2 poolBytes verProgBytes)) := by
  rw [mkConcreteEntryV2Vec_deref]
  have hNz : ∀ b ∈ [poolBytes, verProgBytes,
      AspisX1.r1_pool_adapter.PROFILE_BINDING, AspisX1.r1_pool_adapter.RELEASE_BINDING,
      tagArray32 4#u8, tagArray32 10#u8, tagArray32 11#u8,
      AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING], NonzeroBytes18 b := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPoolNz
    · exact hVerNz
    · exact profileBinding_nonzero
    · exact releaseBinding_nonzero
    · exact tagArray32_nonzero 4#u8 (by decide)
    · exact tagArray32_nonzero 10#u8 (by decide)
    · exact tagArray32_nonzero 11#u8 (by decide)
    · exact auditPolicyBinding_nonzero
  exact entry_v2_decode35 _ _ _ _ _ _ _ _ 252#u8 251#u8 1#u64 hNz

private theorem x1_required_binding_is_zero_nz (a : Array U8 32#usize) (h : NonzeroBytes18 a) :
    AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero a = .ok false := by
  unfold AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero
  exact AspisRefine.PoolHash3.nonzero_compare3 a h

private theorem x1_required_binding_is_zero_zero :
    AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero ZeroKey35 = .ok true := by
  unfold AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero
  simp [ZeroKey35, AspisRefine.PoolHash3.byte_array_eq3]

private theorem x1_flags_mask_eq :
    AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAGS_MASK = .ok 3#u8 := by
  have h1 : AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
    unfold AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED; rfl
  have h2 : AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
    unfold AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE; rfl
  unfold AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAGS_MASK
  rw [h1, h2]
  simp only [bind_ok]
  rfl

private theorem x1_reg_valid (pool binding regProg loader pd hash : Array U8 32#usize)
    (bump pbump : U8) (gen delay : U64)
    (h1 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero pool = .ok false)
    (h2 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero binding = .ok false)
    (h3 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero regProg = .ok false)
    (h4 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero loader = .ok false)
    (h5 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero pd = .ok false)
    (h6 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero hash = .ok false)
    (hDelay : delay ≠ 0#u64) :
    AspisX1.aspis_statement.pool_v1.verifier_registry.validate_verifier_registry_v2
      ⟨2#u8, bump, pool, ZeroKey35, binding, gen, delay, regProg, loader, pd, pbump, hash⟩ =
      .ok (.Ok ()) := by
  have hNot3 : (~~~(3#u8 : U8)) = 252#u8 := by decide
  have hAnd0 : ((2#u8 : U8) &&& 252#u8) = 0#u8 := by decide
  have hAnd2 : ((2#u8 : U8) &&& 2#u8) = 2#u8 := by decide
  have hImm : AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
    unfold AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE; rfl
  unfold AspisX1.aspis_statement.pool_v1.verifier_registry.validate_verifier_registry_v2
  simp only [x1_flags_mask_eq, lift, bind_ok, hNot3, hAnd0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    h1, h2, h3, h4, h5, h6,
    AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_immutable,
    hImm, hAnd2, x1_required_binding_is_zero_zero, hDelay]
  rfl

theorem mkConcreteRegV2_decode_x1 (poolBytes regProgBytes : Array U8 32#usize)
    (hPoolNz : NonzeroBytes18 poolBytes) (hRegNz : NonzeroBytes18 regProgBytes) :
    AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2
      (mkConcreteRegV2Vec poolBytes regProgBytes).deref =
      .ok (.Ok (expectedRegV2_x1 poolBytes regProgBytes)) := by
  rw [mkConcreteRegV2Vec_deref]
  change AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2
    (Array.to_slice (registryV2Image35 poolBytes AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING regProgBytes
      (tagArray32 4#u8) (tagArray32 5#u8) (tagArray32 6#u8) 254#u8 253#u8 1#u64 1#u64)) = _
  obtain ⟨magic, version, flags, mode, bumpRead, pbumpRead, reserved, poolRead, authorityRead,
    bindingRead, generationRead, delayRead, programRead, loaderRead, dataRead, hashRead⟩ :=
    registry_v2_parts35 poolBytes AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING regProgBytes
      (tagArray32 4#u8) (tagArray32 5#u8) (tagArray32 6#u8) 254#u8 253#u8 1#u64 1#u64
  have hMagicEq : AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_V2_MAGIC =
      AspisX2.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_V2_MAGIC := by
    unfold AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_V2_MAGIC
      AspisX2.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_V2_MAGIC
    rfl
  have hValid := x1_reg_valid poolBytes AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING regProgBytes
    (tagArray32 4#u8) (tagArray32 5#u8) (tagArray32 6#u8) 254#u8 253#u8 1#u64 1#u64
    (x1_required_binding_is_zero_nz poolBytes hPoolNz)
    (x1_required_binding_is_zero_nz _ auditPolicyBinding_nonzero)
    (x1_required_binding_is_zero_nz regProgBytes hRegNz)
    (x1_required_binding_is_zero_nz _ (tagArray32_nonzero 4#u8 (by decide)))
    (x1_required_binding_is_zero_nz _ (tagArray32_nonzero 5#u8 (by decide)))
    (x1_required_binding_is_zero_nz _ (tagArray32_nonzero 6#u8 (by decide)))
    (by decide)
  unfold AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2 expectedRegV2_x1
  rw [hMagicEq]
  simp only [AspisRefine.BorrowFix12.array_len12,
    AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_V2_BYTES,
    bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false,
    magic, AspisRefine.PoolHash2.full_slice2, AspisRefine.PoolHash2.slice_ne_self2,
    version, AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_V2_VERSION,
    mode, AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_DEPLOYMENT_MODE_IMMUTABLE_LOADER_V3,
    reserved, flags, bumpRead, pbumpRead, poolRead, authorityRead, bindingRead, generationRead,
    delayRead, programRead, loaderRead, dataRead, hashRead,
    AspisRefine.BorrowFix10.copy_array_slice10, core.result.Result.unwrap,
    u64_bytes_roundtrip, lift, hValid,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem x1_entry_valid (pool verifier profile release loader pd hash policyBinding : Array U8 32#usize)
    (bump pbump : U8) (activation : U64)
    (h1 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero pool = .ok false)
    (h2 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero verifier = .ok false)
    (h3 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero profile = .ok false)
    (h4 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero release = .ok false)
    (h5 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero loader = .ok false)
    (h6 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero pd = .ok false)
    (h7 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero hash = .ok false)
    (h8 : AspisX1.aspis_statement.pool_v1.verifier_registry.required_binding_is_zero policyBinding = .ok false) :
    AspisX1.aspis_statement.pool_v1.verifier_registry.validate_verifier_registry_entry_v2
      ⟨.Active, 2#u8, bump, pool, verifier, profile, release, loader, pd, pbump, hash,
       ZeroKey35, activation, core.num.U64.MAX, policyBinding⟩ = .ok (.Ok ()) := by
  have h2ne0 : (2#u8 : U8) ≠ 0#u8 := by decide
  have hZeroNe : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 ZeroKey35 (Array.repeat 32#usize 0#u8) = .ok false := by
    unfold core.array.equality.PartialEqArray.ne
    simp [ZeroKey35, AspisRefine.PoolHash3.byte_array_eq3]
  have hNoRet : AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.has_no_retirement_slot
      ⟨.Active, 2#u8, bump, pool, verifier, profile, release, loader, pd, pbump, hash,
       ZeroKey35, activation, core.num.U64.MAX, policyBinding⟩ = .ok true := by
    unfold AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.has_no_retirement_slot
      AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT
    simp
  unfold AspisX1.aspis_statement.pool_v1.verifier_registry.validate_verifier_registry_entry_v2
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h2ne0, hZeroNe, hNoRet,
    Bool.false_eq_true, ↓reduceIte, bind_ok]

theorem mkConcreteEntryV2_decode_x1 (poolBytes verProgBytes : Array U8 32#usize)
    (hPoolNz : NonzeroBytes18 poolBytes) (hVerNz : NonzeroBytes18 verProgBytes) :
    AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2
      (mkConcreteEntryV2Vec poolBytes verProgBytes).deref =
      .ok (.Ok (expectedEntryV2_x1 poolBytes verProgBytes)) := by
  rw [mkConcreteEntryV2Vec_deref]
  change AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2
    (Array.to_slice (entryV2Image35 poolBytes verProgBytes
      AspisX1.r1_pool_adapter.PROFILE_BINDING AspisX1.r1_pool_adapter.RELEASE_BINDING
      (tagArray32 4#u8) (tagArray32 10#u8) (tagArray32 11#u8)
      AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING 252#u8 251#u8 1#u64)) = _
  obtain ⟨magic, version, status, statement, mode, bumpRead, pbumpRead, reserved, poolRead,
    verifierRead, profileRead, releaseRead, loaderRead, dataRead, hashRead, authorityRead,
    activationRead, retirementRead, bindingRead⟩ :=
    entry_v2_parts35 poolBytes verProgBytes
      AspisX1.r1_pool_adapter.PROFILE_BINDING AspisX1.r1_pool_adapter.RELEASE_BINDING
      (tagArray32 4#u8) (tagArray32 10#u8) (tagArray32 11#u8)
      AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING 252#u8 251#u8 1#u64
  have hMagicEq : AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_V2_MAGIC =
      AspisX2.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_V2_MAGIC := by
    unfold AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_V2_MAGIC
      AspisX2.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_V2_MAGIC
    rfl
  have hValid := x1_entry_valid poolBytes verProgBytes
    AspisX1.r1_pool_adapter.PROFILE_BINDING AspisX1.r1_pool_adapter.RELEASE_BINDING
    (tagArray32 4#u8) (tagArray32 10#u8) (tagArray32 11#u8)
    AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING 252#u8 251#u8 1#u64
    (x1_required_binding_is_zero_nz poolBytes hPoolNz)
    (x1_required_binding_is_zero_nz verProgBytes hVerNz)
    (x1_required_binding_is_zero_nz _ profileBinding_nonzero)
    (x1_required_binding_is_zero_nz _ releaseBinding_nonzero)
    (x1_required_binding_is_zero_nz _ (tagArray32_nonzero 4#u8 (by decide)))
    (x1_required_binding_is_zero_nz _ (tagArray32_nonzero 10#u8 (by decide)))
    (x1_required_binding_is_zero_nz _ (tagArray32_nonzero 11#u8 (by decide)))
    (x1_required_binding_is_zero_nz _ auditPolicyBinding_nonzero)
  have hActive : AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierEntryStatusV1.Insts.CoreConvertTryFromU8PoolV1VerifierRegistryFormatError.try_from 1#u8 =
      .ok (.Ok .Active) := rfl
  unfold AspisX1.aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2 expectedEntryV2_x1
  rw [hMagicEq]
  simp only [AspisRefine.BorrowFix12.array_len12,
    AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_V2_BYTES,
    bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false,
    magic, AspisRefine.PoolHash2.full_slice2, AspisRefine.PoolHash2.slice_ne_self2,
    version, AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_V2_VERSION,
    mode, AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_DEPLOYMENT_MODE_IMMUTABLE_LOADER_V3,
    reserved, status, hActive, statement, bumpRead, pbumpRead, poolRead, verifierRead,
    profileRead, releaseRead, loaderRead, dataRead, hashRead, authorityRead, activationRead,
    retirementRead, bindingRead, AspisRefine.BorrowFix10.copy_array_slice10,
    core.result.Result.unwrap, u64_bytes_roundtrip, lift,
    core.result.Result.Insts.CoreOpsTry.branch, hValid]

/-- All non-PDA cross-field checks from `r1_pool_adapter.rs:602-648` hold on
`(expectedRegV2_x1, expectedEntryV2_x1)`. -/
theorem expectedRegEntryV2_adapter_checks (poolBytes regProgBytes verProgBytes : Array U8 32#usize) :
    let reg := expectedRegV2_x1 poolBytes regProgBytes
    let entry := expectedEntryV2_x1 poolBytes verProgBytes
    reg.pool = poolBytes ∧
    reg.registry_program = regProgBytes ∧
    reg.authority = ZeroKey35 ∧
    reg.policy_binding = AspisX1.r1_pool_adapter.AUDIT_POLICY_BINDING ∧
    AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_immutable reg = .ok true ∧
    AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_paused reg = .ok false ∧
    entry.pool = poolBytes ∧
    entry.verifier_program = verProgBytes ∧
    entry.policy_binding = reg.policy_binding ∧
    entry.profile_binding = AspisX1.r1_pool_adapter.PROFILE_BINDING ∧
    entry.release_binding = AspisX1.r1_pool_adapter.RELEASE_BINDING ∧
    entry.statement_version = AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION ∧
    entry.loader_program = reg.loader_program ∧
    entry.expected_upgrade_authority = ZeroKey35 ∧
    entry.status = .Active ∧
    (∀ slot : U64, 1#u64 ≤ slot →
      AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.is_active_at entry slot = .ok true) := by
  intro reg entry
  have hImm : AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_immutable reg = .ok true := by
    have hFlag : AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
      unfold AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE; rfl
    have hAnd : ((2#u8 : U8) &&& 2#u8) = 2#u8 := by decide
    unfold AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_immutable reg expectedRegV2_x1
    simp only [hFlag, lift, bind_ok, hAnd]
    rfl
  have hPaused : AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_paused reg = .ok false := by
    have hFlag : AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
      unfold AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED; rfl
    have hAnd : ((2#u8 : U8) &&& 1#u8) = 0#u8 := by decide
    unfold AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_paused reg expectedRegV2_x1
    simp only [hFlag, lift, bind_ok, hAnd]
    rfl
  have hAct : ∀ slot : U64, 1#u64 ≤ slot →
      AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.is_active_at entry slot = .ok true := by
    intro slot hSlot
    have hEqAct : AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierEntryStatusV1.Insts.CoreCmpPartialEqVerifierEntryStatusV1.eq
        .Active .Active = .ok true := rfl
    have hNotLt : ¬ (slot < 1#u64) := fun hLt => by scalar_tac
    unfold AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.is_active_at
      AspisX1.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.has_no_retirement_slot
      AspisX1.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT
      entry expectedEntryV2_x1
    simp only [hEqAct, bind_ok, ↓reduceIte, hSlot, hNotLt, decide_true]
  have hStmtVer : entry.statement_version =
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION := by
    unfold entry expectedEntryV2_x1
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION
    rfl
  exact ⟨rfl, rfl, rfl, rfl, hImm, hPaused, rfl, rfl, rfl, rfl, rfl, hStmtVer, rfl, rfl, rfl, hAct⟩

/-! ## Non-Zero Proof Buffers (`56,503` B) and Non-Zero Verifier Checkpoint (`1,768` B) (B12-4) -/

/-- Non-zero 688-byte proof-buffer header (`"ASVA"` magic + version `1` + zero padding), matching
`POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES = 688`. -/
def nonZeroHeader688 : List U8 :=
  [65#u8, 83#u8, 86#u8, 65#u8, 1#u8] ++ List.replicate 683 0#u8

theorem nonZeroHeader688_len : nonZeroHeader688.length = 688 := by
  unfold nonZeroHeader688
  rw [List.length_append, List.length_replicate]
  rfl

/-- Parametric non-zero 688-byte header prepender (never unfolds a concrete 55,815-byte proof term!). -/
def prependHeader688 (tail : Slice U8) (hLen : tail.val.length = 55815) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (nonZeroHeader688 ++ tail.val)
    (by
      rw [List.length_append, nonZeroHeader688_len, hLen]
      exact le_usize_max_56503)

theorem prependHeader688_len (tail : Slice U8) (hLen : tail.val.length = 55815) :
    (prependHeader688 tail hLen).val.length = 56503 := by
  dsimp only [prependHeader688]
  rw [alloc.vec.Vec.from_val, List.length_append, nonZeroHeader688_len, hLen]

theorem prependHeader688_tail (tail : Slice U8) (hLen : tail.val.length = 55815) :
    (prependHeader688 tail hLen).deref.val.drop 688 = tail.val := by
  dsimp only [prependHeader688, alloc.vec.Vec.deref]
  rw [Slice.from_val, alloc.vec.Vec.from_val, List.drop_left' nonZeroHeader688_len]

theorem prependHeader688_ne_zero (tail : Slice U8) (hLen : tail.val.length = 55815) :
    (prependHeader688 tail hLen).deref.val ≠ List.replicate 56503 0#u8 := by
  intro hEq
  have h0 := congrArg (fun l : List U8 => l[0]?) hEq
  dsimp only [prependHeader688, alloc.vec.Vec.deref, nonZeroHeader688] at h0
  rw [Slice.from_val, alloc.vec.Vec.from_val, List.append_assoc] at h0
  change some 65#u8 = (List.replicate 56503 0#u8)[0]? at h0
  rw [List.getElem?_replicate, ite_eq_left (by decide)] at h0
  exact absurd (Option.some.inj h0) (by decide)

/-- Concrete non-zero 56,503-byte valid-shape proof buffer (`nonZeroHeader688 ++ validShapeProof55815`),
carrying Variant::S2 tag byte `2#u8` at `(drop 688)[8]?` and passing `parse_packed_shape` and
`canonical_scan` (B12-4). -/
def concreteProofVec : alloc.vec.Vec U8 :=
  prependHeader688 validShapeProof55815 validShapeProof55815_len

theorem concreteProofVec_len : concreteProofVec.val.length = 56503 :=
  prependHeader688_len validShapeProof55815 validShapeProof55815_len

theorem concreteProofVec_tail :
    concreteProofVec.deref.val.drop 688 = validShapeProof55815.val :=
  prependHeader688_tail validShapeProof55815 validShapeProof55815_len

theorem concreteProofVec_tag :
    (concreteProofVec.deref.val.drop 688)[8]? = some 2#u8 := by
  rw [concreteProofVec_tail]
  exact validShapeProof55815_tag

theorem concreteProofVec_ne_zero :
    concreteProofVec.deref.val ≠ List.replicate 56503 0#u8 :=
  prependHeader688_ne_zero validShapeProof55815 validShapeProof55815_len

/-- Concrete non-zero 56,503-byte forged proof buffer (`nonZeroHeader688 ++ forgedProof55815`). -/
def concreteForgedProofVec : alloc.vec.Vec U8 :=
  prependHeader688 forgedProof55815 forgedProof55815_len

theorem concreteForgedProofVec_len : concreteForgedProofVec.val.length = 56503 :=
  prependHeader688_len forgedProof55815 forgedProof55815_len

theorem concreteForgedProofVec_tail :
    concreteForgedProofVec.deref.val.drop 688 = forgedProof55815.val :=
  prependHeader688_tail forgedProof55815 forgedProof55815_len

theorem concreteForgedProofVec_ne_zero :
    concreteForgedProofVec.deref.val ≠ List.replicate 56503 0#u8 :=
  prependHeader688_ne_zero forgedProof55815 forgedProof55815_len

/-- Concrete non-zero 1,768-byte verifier checkpoint buffer matching `verifier::checkpoint_size(Variant::S2)`
(`"ASCK"` + Variant::S2 tag `2#u8` + non-zero payload, B12-4). -/
def concreteVerifierCkptVec : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from ([65#u8, 83#u8, 67#u8, 75#u8, 2#u8] ++ List.replicate 1763 1#u8)
    (by
      rw [List.length_append, List.length_replicate]
      exact le_usize_max_1768)

theorem concreteVerifierCkptVec_len : concreteVerifierCkptVec.val.length = 1768 := by
  change (alloc.vec.Vec.from _ _).val.length = 1768
  rw [alloc.vec.Vec.from_val, List.length_append, List.length_replicate]
  rfl

theorem concreteVerifierCkptVec_ne_zero :
    concreteVerifierCkptVec.deref.val ≠ List.replicate 1768 0#u8 := by
  intro hEq
  have h0 := congrArg (fun l : List U8 => l[0]?) hEq
  dsimp only [concreteVerifierCkptVec, alloc.vec.Vec.deref] at h0
  rw [Slice.from_val, alloc.vec.Vec.from_val] at h0
  change some 65#u8 = (List.replicate 1768 0#u8)[0]? at h0
  rw [List.getElem?_replicate, ite_eq_left (by decide)] at h0
  exact absurd (Option.some.inj h0) (by decide)

#print axioms mkConcreteRegV2_decode_x2
#print axioms mkConcreteRegV2_decode_x1
#print axioms mkConcreteEntryV2_decode_x2
#print axioms mkConcreteEntryV2_decode_x1
#print axioms expectedRegEntryV2_adapter_checks
#print axioms concreteProofVec_len
#print axioms concreteProofVec_tag
#print axioms concreteProofVec_ne_zero
#print axioms concreteForgedProofVec_len
#print axioms concreteForgedProofVec_tail
#print axioms concreteVerifierCkptVec_len
#print axioms concreteVerifierCkptVec_ne_zero

end AspisE2E.ConditionalV2Registry
