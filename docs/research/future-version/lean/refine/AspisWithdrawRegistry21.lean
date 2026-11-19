import AspisWithdrawRelativePrepare21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

abbrev RegistryValue21 := aspis_statement.pool_v1.verifier_registry.VerifierRegistryV1
abbrev EntryValue21 := aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV1

def Registry21 (master authority binding : Array U8 32#usize) (bump : U8) : RegistryValue21 :=
  ⟨0#u8,bump,master,authority,binding,0#u64,0#u64⟩
def RegistryEntry21 (master verifier profile release binding : Array U8 32#usize) (bump : U8) : EntryValue21 :=
  ⟨.Active,1#u8,bump,master,verifier,profile,release,0#u64,core.num.U64.MAX,binding⟩

/-- Plain byte-codec target, explicitly under the adopted byte-comparison
row. It has no AccountInfo, borrow, runtime or helper-success input. -/
def RegistryImagesGoal21 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (master verifier authority binding profile release : Array U8 32#usize) (rb eb : U8),
    (∀ b ∈ [master,verifier,authority,binding,profile,release], NonzeroBytes18 b) →
    ∃ (ri : Array U8 128#usize) (ei : Array U8 192#usize),
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
        .ok (.Ok (Registry21 master authority binding rb)) ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
        .ok (.Ok (RegistryEntry21 master verifier profile release binding eb))

def RegistrySeeds21 (master : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 2#usize [AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_SEED,Array.to_slice master])
def EntrySeeds21 (master profile release : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [AspisX2.registry.POOL_V1_VERIFIER_ENTRY_SEED,
    Array.to_slice master,Array.to_slice profile,Array.to_slice release])

def AuthSelection21 (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (master verifier profile release : Array U8 32#usize) (slot : U64) : AspisX2.registry.AuthenticatedVerifierSelectionV1 :=
  ⟨policy,master,verifier,profile,release,1#u8,0#u64,none,slot⟩

/-- Registry authentication from two decoded plain images and primitive
reads/derivations. No successful registry helper is an observation. -/
theorem registry_auth21 (fixed : Fixed10)
    (a : Fin 17 → solana_account_info.AccountInfo) (registryKey : solana_pubkey.Pubkey)
    (master verifier registryBytes authority binding profile release : Array U8 32#usize)
    (rb eb : U8) (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (slot : U64) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (nonzero : ∀ b ∈ [registryBytes,authority,binding], NonzeroBytes18 b)
    (readonly : (a 7).owner = registryKey ∧ (a 8).owner = registryKey ∧
      (a 7).is_signer = false ∧ (a 8).is_signer = false ∧
      (a 7).is_writable = false ∧ (a 8).is_writable = false ∧
      (a 7).executable = false ∧ (a 8).executable = false)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registryBytes = .ok registryKey)
    (decodedR : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (Registry21 master authority binding rb)))
    (decodedE : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 master verifier profile release binding eb)))
    (br : solana_account_info.AccountInfo.try_borrow_data (a 7) = .ok (.Ok (g 7),r 7))
    (rr : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 7) = .ok (Array.to_slice ri))
    (be : solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8))
    (re : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice ei))
    (findR : solana_pubkey.Pubkey.find_program_address (RegistrySeeds21 master) registryKey = .ok ((a 7).key,rb))
    (findE : solana_pubkey.Pubkey.find_program_address (EntrySeeds21 master profile release) registryKey = .ok ((a 8).key,eb)) :
    AspisX2.registry.authenticate_verifier_selection_v1 (a 0).key (policy3 registryBytes authority binding)
      (Registry18 a) ⟨verifier,profile,release,1#u8⟩ slot =
      .ok (.Ok (AuthSelection21 (policy3 registryBytes authority binding) master verifier profile release slot)) := by
  have policy := policy_valid3 registryBytes authority binding
    (nonzero _ (by simp)) (nonzero _ (by simp)) (nonzero _ (by simp))
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  have addressR : AspisX2.registry.pool_v1_verifier_registry_address registryKey (a 0).key = .ok ((a 7).key,rb) := by
    simpa only [AspisX2.registry.pool_v1_verifier_registry_address,asref,RegistrySeeds21,lift,bind_ok] using findR
  have addressE : AspisX2.registry.pool_v1_verifier_entry_address registryKey (a 0).key profile release = .ok ((a 8).key,eb) := by
    simpa only [AspisX2.registry.pool_v1_verifier_entry_address,asref,EntrySeeds21,lift,bind_ok] using findE
  obtain ⟨o7,o8,s7,s8,w7,w8,e7,e8⟩ := readonly
  have and0 (x : U8) : (0#u8 &&& x) = 0#u8 := by apply UScalar.eq_of_val_eq; simp
  have immutableFlag : aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
    unfold aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE
    decide
  have pausedFlag : aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
    unfold aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED
    decide
  unfold AspisX2.registry.authenticate_verifier_selection_v1
  rw [policy]
  simp [policy3,immutableFlag,pausedFlag,policy_deployment_flag3,policy_registry_flag3,and0,
    Registry18,Slice.len,Slice.index_usize,registryCtor,AspisX2.registry.require_readonly_registry_account,
    o7,o8,s7,s8,w7,w8,e7,e8,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,
    core.cmp.PartialEq.ne.trait_default,eqRow,addressR,addressE,br,rr,be,re,decodedR,decodedE,
    Registry21,RegistryEntry21,masterBytes,core.array.equality.PartialEqArray.ne,byte_array_eq3,
    aspis_statement.pool_v1.verifier_registry.VerifierRegistryV1.is_immutable,
    aspis_statement.pool_v1.verifier_registry.VerifierRegistryV1.is_paused,
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
    aspis_statement.pool_v1.verifier_registry.VerifierEntryStatusV1.Insts.CoreCmpPartialEqVerifierEntryStatusV1.eq,
    aspis_statement.pool_v1.verifier_registry.VerifierEntryStatusV1.read_discriminant,
    AuthSelection21,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,lift,bind_tc_eq]

#print axioms RegistryImagesGoal21
#print axioms registry_auth21
end AspisRefine.BorrowFix21
end
