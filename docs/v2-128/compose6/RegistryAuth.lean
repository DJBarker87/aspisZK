import compose6.Codecs
import compose5.Withdrawal

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std
open V2.Compose
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample

variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h
local notation "v" => readonlyInfo s h

/-- Pool-side registry PDA seeds on the real PIN-5 ELF-digest evidence. -/
def pRegSeeds : Slice (Slice U8) :=
  (Array.make 3#usize [AspisV2Pool.registry.POOL_V1_VERIFIER_REGISTRY_V2_SEED,
    pk_master.to_slice, bump 255#u8]).to_slice

def pRegPdSeeds : Slice (Slice U8) :=
  (Array.make 2#usize [(owner 7).to_slice, bump 255#u8]).to_slice

def pEntrySeeds : Slice (Slice U8) :=
  (Array.make 5#usize [AspisV2Pool.registry.POOL_V1_VERIFIER_ENTRY_V2_SEED,
    pk_master.to_slice, profile.to_slice, release.to_slice, bump 254#u8]).to_slice

def pVerPdSeeds : Slice (Slice U8) :=
  (Array.make 2#usize [(address 9).to_slice, bump 255#u8]).to_slice

/-- Verifier-side registry PDA seeds on the real PIN-5 ELF-digest evidence. -/
def vRegSeeds : Slice (Slice U8) :=
  (Array.make 3#usize [AspisV2.r1_pool_adapter_w24.VERIFIER_REGISTRY_V2_SEED,
    pk_master.to_slice, bump 255#u8]).to_slice

def vRegPdSeeds : Slice (Slice U8) :=
  (Array.make 2#usize [(owner 7).to_slice, bump 255#u8]).to_slice

def vEntrySeeds : Slice (Slice U8) :=
  (Array.make 5#usize [AspisV2.r1_pool_adapter_w24.VERIFIER_ENTRY_V2_SEED,
    pk_master.to_slice, AspisV2.r1_pool_adapter_w24.PROFILE_BINDING.to_slice,
    AspisV2.r1_pool_adapter_w24.RELEASE_BINDING.to_slice, bump 254#u8]).to_slice

def vVerPdSeeds : Slice (Slice U8) :=
  (Array.make 2#usize [(address 9).to_slice, bump 255#u8]).to_slice

/-- Witness-only liveness rows for the two registry authentication checks
(accounts 7 and 8 with real PIN-5 ELF digests `48502802...` and `72256713...`).
Contains no decoded struct equations or pure arithmetic checks. -/
structure RegistryAuthCalls : Prop where
  regReadP : readable (a 7)
  entReadP : readable (a 8)
  regReadV : Read s h 7 data7.to_slice
  entReadV : Read s h 8 data8.to_slice
  regProgAsRef : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref
    (pk s (owner 7)) = .ok (owner 7).to_slice
  verProgAsRef : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref
    (keyAt s 9) = .ok (address 9).to_slice
  regProgIdV : _root_.r1_pool_adapter_w24.registry_program_id = .ok (owner 7)
  pRegPda : AspisV2Pool.solana_pubkey.Pubkey.create_program_address pRegSeeds
    (pk s (owner 7)) = .ok (.Ok (a 7).key)
  pRegPdPda : AspisV2Pool.solana_pubkey.Pubkey.create_program_address pRegPdSeeds
    (a 9).owner = .ok (.Ok (pk s Codec.r184))
  pEntPda : AspisV2Pool.solana_pubkey.Pubkey.create_program_address pEntrySeeds
    (pk s (owner 7)) = .ok (.Ok (a 8).key)
  pVerPdPda : AspisV2Pool.solana_pubkey.Pubkey.create_program_address pVerPdSeeds
    (a 9).owner = .ok (.Ok (pk s Codec.e168))
  vRegPda : _root_.solana_pubkey.Pubkey.create_program_address vRegSeeds
    (pk s (owner 7)) = .ok (.Ok (v 7).key)
  vRegPdPda : _root_.solana_pubkey.Pubkey.create_program_address vRegPdSeeds
    (a 9).owner = .ok (.Ok (pk s Codec.r184))
  vEntPda : _root_.solana_pubkey.Pubkey.create_program_address vEntrySeeds
    (pk s (owner 7)) = .ok (.Ok (v 8).key)
  vVerPdPda : _root_.solana_pubkey.Pubkey.create_program_address vVerPdSeeds
    (a 9).owner = .ok (.Ok (pk s Codec.e168))

private theorem p_ne_zero (x : B32) (i : ℕ) (hi : i < 32) (hne : x.val[i]? ≠ some 0#u8) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x (Array.repeat 32#usize 0#u8) =
      .ok false := by
  rw [partialEqArray_u8_eq]
  congr 1
  simp only [decide_eq_false_iff_not]
  intro heq
  apply hne
  have := congrArg (fun l : List U8 => l[i]?) heq
  simp only [Array.repeat_val, List.getElem?_replicate, show i < (32#usize).val from hi, ↓reduceIte] at this
  exact this

private theorem u8_shl0 : (1#u8 <<< 0#i32 : Result U8) = .ok 1#u8 := rfl
private theorem u8_shl1 : (1#u8 <<< 1#i32 : Result U8) = .ok 2#u8 := rfl

private theorem p_policy_ok :
    AspisV2Pool.aspis_statement.pool_v1.format.validate_verifier_policy_v1 master.verifier_policy =
      .ok (.Ok ()) := by
  have z1 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (owner 7) (Array.repeat 32#usize 0#u8) = .ok false :=
    p_ne_zero (owner 7) 0 (by decide) (by decide)
  have z2 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (Array.repeat 32#usize 7#u8) (Array.repeat 32#usize 0#u8) = .ok false :=
    p_ne_zero (Array.repeat 32#usize 7#u8) 0 (by decide) (by decide)
  have z3 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (Array.repeat 32#usize 0#u8) (Array.repeat 32#usize 0#u8) = .ok true := by
    rw [partialEqArray_u8_eq]; rfl
  unfold AspisV2Pool.aspis_statement.pool_v1.format.validate_verifier_policy_v1
    AspisV2Pool.aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAGS_MASK
    AspisV2Pool.aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
    AspisV2Pool.aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
  simp only [master, u8_shl0, u8_shl1, bind_ok, lift, z1, z2, z3,
    show (1#u8 ||| 2#u8) = 3#u8 from rfl,
    show ((3#u8 &&& ~~~3#u8) != 0#u8) = false from rfl,
    show ((3#u8 &&& 2#u8) != 0#u8) = true from rfl,
    show ((3#u8 &&& 1#u8) != 0#u8) = true from rfl,
    Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]

private theorem v_policy_ok :
    AspisV2.aspis_statement.pool_v1.format.validate_verifier_policy_v1 vMaster.verifier_policy =
      .ok (.Ok ()) := by
  have z1 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (owner 7) (Array.repeat 32#usize 0#u8) = .ok false :=
    p_ne_zero (owner 7) 0 (by decide) (by decide)
  have z2 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (Array.repeat 32#usize 7#u8) (Array.repeat 32#usize 0#u8) = .ok false :=
    p_ne_zero (Array.repeat 32#usize 7#u8) 0 (by decide) (by decide)
  have z3 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (Array.repeat 32#usize 0#u8) (Array.repeat 32#usize 0#u8) = .ok true := by
    rw [partialEqArray_u8_eq]; rfl
  unfold AspisV2.aspis_statement.pool_v1.format.validate_verifier_policy_v1
    AspisV2.aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAGS_MASK
    AspisV2.aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
    AspisV2.aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
  simp only [vMaster, u8_shl0, u8_shl1, bind_ok, lift, z1, z2, z3,
    show (1#u8 ||| 2#u8) = 3#u8 from rfl,
    show ((3#u8 &&& ~~~3#u8) != 0#u8) = false from rfl,
    show ((3#u8 &&& 2#u8) != 0#u8) = true from rfl,
    show ((3#u8 &&& 1#u8) != 0#u8) = true from rfl,
    Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]

private theorem p_reg_immutable :
    AspisV2Pool.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_immutable
      Codec.P.registryRow = .ok true := by
  unfold AspisV2Pool.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_immutable
    AspisV2Pool.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE
  simp only [Codec.P.registryRow, u8_shl1, bind_ok, lift]; rfl

private theorem p_reg_not_paused :
    AspisV2Pool.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_paused
      Codec.P.registryRow = .ok false := by
  unfold AspisV2Pool.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_paused
    AspisV2Pool.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED
  simp only [Codec.P.registryRow, u8_shl0, bind_ok, lift]; rfl

private theorem v_reg_immutable :
    AspisV2.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_immutable
      Codec.V.registryRow = .ok true := by
  unfold AspisV2.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_immutable
    AspisV2.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE
  simp only [Codec.V.registryRow, u8_shl1, bind_ok, lift]; rfl

private theorem v_reg_not_paused :
    AspisV2.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_paused
      Codec.V.registryRow = .ok false := by
  unfold AspisV2.aspis_statement.pool_v1.verifier_registry.VerifierRegistryV2.is_paused
    AspisV2.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED
  simp only [Codec.V.registryRow, u8_shl0, bind_ok, lift]; rfl

private theorem v_entry_active (slot : U64) :
    AspisV2.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.is_active_at
      Codec.V.entryRow slot = .ok true := by
  have h0 : ¬ (slot < 0#u64) := by
    intro hlt
    have hv : slot.val < 0 := hlt
    omega
  unfold AspisV2.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.is_active_at
    AspisV2.aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2.has_no_retirement_slot
    AspisV2.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT
  simp only [Codec.V.entryRow,
    AspisV2.aspis_statement.pool_v1.verifier_registry.VerifierEntryStatusV1.Insts.CoreCmpPartialEqVerifierEntryStatusV1.eq,
    bind_ok]
  rfl

private theorem p_reg_readonly (eq : PoolPubkeyEqRow) (i : Slot)
    (hown : (a i).owner = pk s (owner 7))
    (hsign : (a i).is_signer = false)
    (hwrit : (a i).is_writable = false)
    (hexec : (a i).executable = false)
    (err : AspisV2Pool.error.PoolV1ProgramError) :
    AspisV2Pool.registry.require_readonly_registry_account (a i) (pk s (owner 7)) err =
      .ok (.Ok ()) := by
  have shared : core.cmp.impls.PartialEqShared.ne
      AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
      (pk s (owner 7)) (pk s (owner 7)) = .ok false := same eq _
  unfold AspisV2Pool.registry.require_readonly_registry_account
  simp only [hown, hsign, hwrit, hexec, shared, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem p_stored_match (eq : PoolPubkeyEqRow) (seeds : Slice (Slice U8))
    (prog target : PK)
    (hpda : AspisV2Pool.solana_pubkey.Pubkey.create_program_address seeds prog = .ok (.Ok target)) :
    AspisV2Pool.registry.stored_bump_address_matches seeds prog target = .ok true := by
  unfold AspisV2Pool.registry.stored_bump_address_matches
  rw [hpda, bind_ok]
  obtain ⟨b, r, f⟩ := eq target target
  rw [f.mpr rfl] at r
  exact r

/-- Proves the Pool-side registry authentication obligation `selection s h slot`
directly on the real PIN-5 ELF-digest registry and entry accounts (`48502802...`, `72256713...`). -/
theorem poolSelectionProved {rb}
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (env : Environment s h) (rc : RegistryAuthCalls s h) (slot : U64) :
    selection s h slot := by
  refine ⟨1#u64, ?_⟩
  obtain ⟨_, _, br7, dr7⟩ := readBytes s h sdk.borrowCarried 7 rc.regReadP
  obtain ⟨_, _, br8, dr8⟩ := readBytes s h sdk.borrowCarried 8 rc.entReadP
  have mReg : AspisV2Pool.registry.stored_bump_address_matches pRegSeeds (pk s (owner 7)) (a 7).key =
      .ok true := p_stored_match sdk.pubkeyEq pRegSeeds (pk s (owner 7)) (a 7).key rc.pRegPda
  have mEnt : AspisV2Pool.registry.stored_bump_address_matches pEntrySeeds (pk s (owner 7)) (a 8).key =
      .ok true := p_stored_match sdk.pubkeyEq pEntrySeeds (pk s (owner 7)) (a 8).key rc.pEntPda
  unfold pRegSeeds bump at mReg
  unfold pEntrySeeds bump at mEnt
  have pRegPd := rc.pRegPdPda
  have pVerPd := rc.pVerPdPda
  unfold pRegPdSeeds bump at pRegPd
  unfold pVerPdSeeds bump at pVerPd
  have hslot : ¬ (slot < 0#u64) := by
    intro hlt; have hv : slot.val < 0 := hlt; omega
  have r8_eq : Codec.r8 = pk_master := rfl
  have r40_eq : Codec.r40 = Array.repeat 32#usize 0#u8 := rfl
  have r72_eq : Codec.r72 = Array.repeat 32#usize 7#u8 := rfl
  have r120_eq : Codec.r120 = owner 7 := rfl
  have r152_eq : Codec.r152 = owner 9 := rfl
  have e8_eq : Codec.e8 = pk_master := rfl
  have e40_eq : Codec.e40 = address 9 := rfl
  have e72_eq : Codec.e72 = profile := rfl
  have e104_eq : Codec.e104 = release := rfl
  have e136_eq : Codec.e136 = owner 9 := rfl
  have e232_eq : Codec.e232 = Array.repeat 32#usize 0#u8 := rfl
  have e280_eq : Codec.e280 = Array.repeat 32#usize 7#u8 := rfl
  have hlen : (registry s h).len = 2#usize := by
    apply UScalar.val_eq_imp
    rw [Slice.len_val]; rfl
  have hi0 : Slice.index_usize (registry s h) 0#usize = .ok (a 7) := rfl
  have hi1 : Slice.index_usize (registry s h) 1#usize = .ok (a 8) := rfl
  have hstatus : core.cmp.PartialEq.ne.trait_default
      AspisV2Pool.aspis_statement.pool_v1.verifier_registry.VerifierEntryStatusV1.Insts.CoreCmpPartialEqVerifierEntryStatusV1
      .Active .Active = .ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      AspisV2Pool.aspis_statement.pool_v1.verifier_registry.VerifierEntryStatusV1.Insts.CoreCmpPartialEqVerifierEntryStatusV1.eq,
      Bind.bind]
  have ha0 : AspisV2Pool.solana_pubkey.Pubkey.to_bytes (a 0).key = .ok pk_master := view s pk_master
  have ha9o : AspisV2Pool.solana_pubkey.Pubkey.to_bytes (a 9).owner = .ok (owner 9) := view s (owner 9)
  unfold AspisV2Pool.registry.authenticate_verifier_selection_v1
  rw [p_policy_ok]
  simp only [core.result.Result.map_err, try_branch_ok, bind_ok,
    AspisV2Pool.aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
    u8_shl1, master, lift, show ((3#u8 &&& 2#u8) != 0#u8) = true from rfl, ↓reduceIte]
  unfold AspisV2Pool.registry.authenticate_verifier_selection_v2
  simp only [hlen, hi0, hi1, show (2#usize != 2#usize) = false by decide, Bool.false_eq_true, ↓reduceIte,
    mk s, env.loader, bind_ok,
    p_reg_readonly s h sdk.pubkeyEq 7 rfl rfl rfl rfl _,
    p_reg_readonly s h sdk.pubkeyEq 8 rfl rfl rfl rfl _,
    try_branch_ok, br7, dr7, pRegistryProved, br8, dr8, pEntryProved, Aeneas.Std.uncurry,
    p_reg_immutable, p_reg_not_paused,
    env.ops.spl.asRef, rc.regProgAsRef, lift]
  simp only [Codec.P.registryRow, Codec.P.entryRow,
    mReg, pRegPd, ha0, ha9o, r8_eq, r40_eq, r72_eq, r120_eq, r152_eq,
    equal32, mEnt, bind_ok, Bool.false_eq_true, ↓reduceIte]
  have hverAsRef : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (pk s (address 9)) =
      .ok (address 9).to_slice := rc.verProgAsRef
  unfold AspisV2Pool.registry.verifier_selection_from_entry_v2
  simp only [mk s, hverAsRef, lift, bind_ok, pVerPd, core.result.Result.map_err,
    try_branch_ok, ha0, ha9o, view s, e8_eq, e40_eq, e72_eq, e104_eq, e136_eq, e232_eq, e280_eq,
    equal32, version, AspisV2Pool.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hstatus, hslot,
    AspisV2Pool.aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
    show (18446744073709551615#u64 != core.num.U64.MAX) = false from rfl, selected, master]

/-- Proves the Verifier-side registry authentication obligation `authenticate_registry_w24`
directly on the real PIN-5 ELF-digest registry and entry accounts (`48502802...`, `72256713...`). -/
theorem verifierRegistryProved {rb}
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (ext : JointExternalAgreement24)
    (env : Environment s h) (hpool : _root_.r1_pool_adapter_w24.pool_program_id = .ok program)
    (rc : RegistryAuthCalls s h) (slot : U64) :
    AspisV2.r1_pool_adapter_w24.authenticate_registry_w24 (keyAt s 9) (pk s program)
      (v 0) vMaster (v 7) (v 8) slot = .ok (.Ok ()) := by
  obtain ⟨_, _, br7, dr7⟩ := rc.regReadV
  obtain ⟨_, _, br8, dr8⟩ := rc.entReadV
  have hto (x : B32) : _root_.solana_pubkey.Pubkey.to_bytes (pk s x) = .ok x :=
    (ext.pubkey_to_bytes_eq _).symm.trans (view s x)
  have hmk (x : B32) : _root_.solana_pubkey.Pubkey.new_from_array x = .ok (pk s x) :=
    (ext.pubkey_new_from_array_eq _).symm.trans (mk s x)
  have hloader : _root_.solana_sdk_ids.bpf_loader_upgradeable.id = .ok (a 9).owner :=
    ext.bpf_loader_upgradeable_id_eq.symm.trans env.loader
  have hmasterAsRef : _root_.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (v 0).key =
      .ok pk_master.to_slice := (ext.pubkey_as_ref_eq _).symm.trans env.ops.spl.asRef
  have hregProgAsRef : _root_.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (pk s (owner 7)) =
      .ok (owner 7).to_slice := (ext.pubkey_as_ref_eq _).symm.trans rc.regProgAsRef
  have hverProgAsRef : _root_.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (keyAt s 9) =
      .ok (address 9).to_slice := (ext.pubkey_as_ref_eq _).symm.trans rc.verProgAsRef
  have hro (i : Slot) (hown : (v i).owner = pk s (owner 7)) (hexec : (v i).executable = false) :
      AspisV2.r1_pool_adapter_w24.require_readonly_account (v i) (pk s (owner 7)) = .ok (.Ok ()) := by
    unfold AspisV2.r1_pool_adapter_w24.require_readonly_account
    rw [hown, commonKey ext sdk.pubkeyEq, bind_ok, hexec]; rfl
  have vRegP := rc.vRegPda
  have vRegPd := rc.vRegPdPda
  have vEntP := rc.vEntPda
  have vVerPd := rc.vVerPdPda
  unfold vRegSeeds bump at vRegP
  unfold vRegPdSeeds bump at vRegPd
  unfold vEntrySeeds bump at vEntP
  unfold vVerPdSeeds bump at vVerPd
  have audit_eq : AspisV2.r1_pool_adapter_w24.AUDIT_POLICY_BINDING = Array.repeat 32#usize 7#u8 := by
    unfold AspisV2.r1_pool_adapter_w24.AUDIT_POLICY_BINDING; rfl
  have r8_eq : Codec.r8 = pk_master := rfl
  have r40_eq : Codec.r40 = Array.repeat 32#usize 0#u8 := rfl
  have r72_eq : Codec.r72 = Array.repeat 32#usize 7#u8 := rfl
  have r120_eq : Codec.r120 = owner 7 := rfl
  have r152_eq : Codec.r152 = owner 9 := rfl
  have e8_eq : Codec.e8 = pk_master := rfl
  have e40_eq : Codec.e40 = address 9 := rfl
  have e72_eq : Codec.e72 = AspisV2.r1_pool_adapter_w24.PROFILE_BINDING := by
    rw [show Codec.e72 = profile from rfl, profile_eq]
  have e104_eq : Codec.e104 = AspisV2.r1_pool_adapter_w24.RELEASE_BINDING := by
    rw [show Codec.e104 = release from rfl, release_eq]
  have e136_eq : Codec.e136 = owner 9 := rfl
  have e232_eq : Codec.e232 = Array.repeat 32#usize 0#u8 := rfl
  have e280_eq : Codec.e280 = Array.repeat 32#usize 7#u8 := rfl
  have hv0to : _root_.solana_pubkey.Pubkey.to_bytes (v 0).key = .ok pk_master := hto pk_master
  have ha9oto : _root_.solana_pubkey.Pubkey.to_bytes (a 9).owner = .ok (owner 9) := hto (owner 9)
  have hk9to : _root_.solana_pubkey.Pubkey.to_bytes (keyAt s 9) = .ok (address 9) := hto (address 9)
  have hflag1 : ¬ ((3#u8 &&& 1#u8) = 0#u8) := by decide
  unfold AspisV2.r1_pool_adapter_w24.authenticate_registry_w24
  rw [v_policy_ok]
  simp only [hto, hpool, equal32, Bool.false_eq_true, ↓reduceIte, bind_ok,
    AspisV2.aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,
    AspisV2.aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
    u8_shl0, u8_shl1, vMaster, lift, hflag1,
    show ((3#u8 &&& 2#u8) != 0#u8) = true from rfl,
    rc.regProgIdV, audit_eq, core.result.Result.map_err, try_branch_ok,
    hmk, hro 7 rfl rfl, hro 8 rfl rfl]
  unfold AspisV2.r1_pool_adapter_w24.authenticate_immutable
  simp only [hloader, br7, dr7, vRegistryProved, br8, dr8, vEntryProved, Aeneas.Std.uncurry,
    v_reg_immutable, v_reg_not_paused, v_entry_active slot,
    core.result.Result.map_err, try_branch_ok, bind_ok, lift]
  simp only [Codec.V.registryRow, Codec.V.entryRow, hmasterAsRef, hregProgAsRef, hverProgAsRef,
    vRegP, vRegPd, vEntP, vVerPd, commonKey ext sdk.pubkeyEq,
    hv0to, ha9oto, hk9to, hto, r8_eq, r40_eq, r72_eq, r120_eq, r152_eq,
    e8_eq, e40_eq, e72_eq, e104_eq, e136_eq, e232_eq, e280_eq, audit_eq,
    equal32, bind_ok, try_branch_ok,
    AspisV2.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- Complete discharge of `Remaining` from `compose5/Withdrawal.lean`: all twelve
translated codec equations and both registry authentication checks on the real
PIN-5 ELF-digest accounts are proved. -/
theorem remainingProved {rb clk}
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (ext : JointExternalAgreement24)
    (env : Environment s h) (calls : VerifierCalls s h (verifierClock clk))
    (rc : RegistryAuthCalls s h) :
    Remaining s h clk where
  codecs := decodesProved
  registry := poolSelectionProved s h sdk env rc clk.slot
  verifier :=
    { decoded := vRequestProved
      masterDecode := vMasterProved
      checkpointDecode := vCheckpointProved
      laneDecode := vLaneProved
      afterDecode := vAfterProved
      auth := verifierRegistryProved s h sdk ext env calls.pool rc clk.slot }

#print axioms poolSelectionProved
#print axioms verifierRegistryProved
#print axioms remainingProved
end V2.Compose.Step3.Capture
