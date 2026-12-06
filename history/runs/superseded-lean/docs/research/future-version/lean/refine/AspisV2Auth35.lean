import AspisV2EntryDecode35
import AspisV2Policy35
import AspisWithdrawRegistryAuth25

/-! Round 35. The emitted V2 registry authentication succeeds on the V2 images of AspisV2Codec35 and
AspisV2EntryDecode35, given only: the adopted rows (Fixed10), the readonly account metadata, and observations of
the opaque SDK functions at this call's own arguments (constructor, loader id, borrow, deref, the
five program-derived-address derivations, Option.as_ref at the two decoded values). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix35
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.BorrowFix21
open aspis_statement.pool_v1.verifier_registry
attribute [local instance] Classical.propDecidable

def AuthSelectionV2_35 (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (pool verifier profile release loader : Array U8 32#usize) (generation slot : U64) :
    AspisX2.registry.AuthenticatedVerifierSelectionV1 :=
  ⟨policy,pool,verifier,profile,release,1#u8,generation,some loader,slot⟩

theorem registry_auth_v2_35 (fixed : Fixed10)
    (a : Fin 17 → solana_account_info.AccountInfo) (registryKey loaderKey verifierKey : solana_pubkey.Pubkey)
    (pool registryBytes binding verifier profile release loader pdR pdE hashR hashE : Array U8 32#usize)
    (rb rpb eb epb : U8) (generation delay : U64) (activation slot : U64)
    (hslot : activation ≤ slot) (positive : delay ≠ 0#u64)
    (nonzeroR : ∀ b ∈ [pool,binding,registryBytes,loader,pdR,hashR], NonzeroBytes18 b)
    (nonzeroE : ∀ b ∈ [pool,verifier,profile,release,loader,pdE,hashE,binding], NonzeroBytes18 b)
    (registryBack : solana_pubkey.Pubkey.to_bytes registryKey = .ok registryBytes)
    (verifierBack : solana_pubkey.Pubkey.to_bytes verifierKey = .ok verifier)
    (ri : Array U8 256#usize) (ei : Array U8 320#usize)
    (hri : ri = registryV2Image35 pool binding registryBytes loader pdR hashR rb rpb generation delay)
    (hei : ei = entryV2Image35 pool verifier profile release loader pdE hashE binding eb epb activation)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (readonly : (a 7).owner = registryKey ∧ (a 8).owner = registryKey ∧
      (a 7).is_signer = false ∧ (a 8).is_signer = false ∧
      (a 7).is_writable = false ∧ (a 8).is_writable = false ∧
      (a 7).executable = false ∧ (a 8).executable = false)
    (poolBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok pool)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registryBytes = .ok registryKey)
    (verifierCtor : solana_pubkey.Pubkey.new_from_array verifier = .ok verifierKey)
    (loaderId : solana_sdk_ids.bpf_loader_upgradeable.id = .ok loaderKey)
    (loaderBytes : solana_pubkey.Pubkey.to_bytes loaderKey = .ok loader)
    (br : solana_account_info.AccountInfo.try_borrow_data (a 7) = .ok (.Ok (g 7),r 7))
    (rr : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 7) = .ok (Array.to_slice ri))
    (be : solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8))
    (re : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice ei))
    (asRefRegistry : core.option.Option.as_ref (some (RegistryV2Value35 pool binding registryBytes loader pdR hashR rb rpb generation delay)) =
      .ok (some (RegistryV2Value35 pool binding registryBytes loader pdR hashR rb rpb generation delay)))
    (asRefEntry : core.option.Option.as_ref (some (EntryV2Value35 pool verifier profile release loader pdE hashE binding eb epb activation)) =
      .ok (some (EntryV2Value35 pool verifier profile release loader pdE hashE binding eb epb activation)))
    (registryAddress : solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 3#usize [AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_V2_SEED,Array.to_slice pool,
        Array.to_slice (Array.make 1#usize [rb])])) registryKey = .ok (.Ok (a 7).key))
    (entryAddress : solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 5#usize [AspisX2.registry.POOL_V1_VERIFIER_ENTRY_V2_SEED,Array.to_slice pool,
        Array.to_slice profile,Array.to_slice release,Array.to_slice (Array.make 1#usize [eb])])) registryKey = .ok (.Ok (a 8).key))
    (registryData : ∃ k, solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 2#usize [Array.to_slice registryBytes,Array.to_slice (Array.make 1#usize [rpb])])) loaderKey =
        .ok (.Ok k) ∧ solana_pubkey.Pubkey.to_bytes k = .ok pdR)
    (verifierData : ∃ k, solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 2#usize [Array.to_slice verifier,Array.to_slice (Array.make 1#usize [epb])])) loaderKey =
        .ok (.Ok k) ∧ solana_pubkey.Pubkey.to_bytes k = .ok pdE) :
    AspisX2.registry.authenticate_verifier_selection_v2 (a 0).key (PolicyV2_35 registryBytes binding)
      (Registry18 a) ⟨verifier,profile,release,1#u8⟩ slot =
      .ok (.Ok (AuthSelectionV2_35 (PolicyV2_35 registryBytes binding) pool verifier profile release loader generation slot)) := by
  subst hri hei
  obtain ⟨k1,pda1,kb1⟩ := registryData
  obtain ⟨k2,pda2,kb2⟩ := verifierData
  obtain ⟨o7,o8,s7,s8,w7,w8,e7,e8⟩ := readonly
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have asref := fixed.2.2.2.2.2.2.2.2.1
  have isOkAnd := fixed.2.2.2.2.2.1
  have resultOk := fixed.2.2.2.2.2.2.1
  have decodedR := registry_v2_decode35 fixed.2.2.2.2.1 pool binding registryBytes loader pdR hashR rb rpb generation delay nonzeroR positive
  have decodedE := entry_v2_decode35 fixed.2.2.2.2.1 pool verifier profile release loader pdE hashE binding eb epb activation nonzeroE
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at isOkAnd
  unfold AspisContracts.CoreOptionResultCombinators.poolResultOk at resultOk
  simp [RegistryV2Value35,ZeroKey35,Array.repeat] at asRefRegistry
  simp [EntryV2Value35,ZeroKey35,Array.repeat] at asRefEntry
  have immutableFlag : POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE
    rfl
  have pausedFlag : POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED
    rfl
  have and22 : (2#u8 &&& 2#u8) = 2#u8 := by decide
  have and21 : (2#u8 &&& 1#u8) = 0#u8 := by decide
  have poolAsRef := asref _ _ poolBytes
  have notlt : ¬ (slot.val < activation.val) := by
    have h : activation.val ≤ slot.val := by simpa only [UScalar.le_equiv] using hslot
    omega
  have regAsRef := asref _ _ registryBack
  have verAsRef := asref _ _ verifierBack
  unfold AspisX2.registry.authenticate_verifier_selection_v2
  simp [Registry18,Slice.len,Slice.index_usize,PolicyV2_35,registryCtor,verifierCtor,loaderId,
    AspisX2.registry.require_readonly_registry_account,o7,o8,s7,s8,w7,w8,e7,e8,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,eqRow,
    br,rr,be,re,decodedR,decodedE,resultOk,asRefRegistry,asRefEntry,isOkAnd,poolBytes,loaderBytes,regAsRef,verAsRef,poolAsRef,notlt,
    core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,lift,bind_tc_eq,
    RegistryV2Value35,EntryV2Value35,pda1,pda2,kb1,kb2,registryAddress,entryAddress,
    AspisX2.registry.authenticate_verifier_selection_v2.closure.Insts.CoreOpsFunctionFnOnceTupleShared0VerifierRegistryV2Bool.call_once,
    AspisX2.registry.authenticate_verifier_selection_v2.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0VerifierRegistryEntryV2Bool.call_once,
    AspisX2.registry.stored_bump_address_matches,
    AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,VerifierRegistryV2.is_immutable,VerifierRegistryV2.is_paused,
    immutableFlag,pausedFlag,and22,and21,ZeroKey35,Array.repeat,
    POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,hslot,
    VerifierEntryStatusV1.Insts.CoreCmpPartialEqVerifierEntryStatusV1.eq,VerifierEntryStatusV1.read_discriminant,
    AspisX2.registry.verifier_selection_from_entry_v2,AuthSelectionV2_35]

#print axioms registry_auth_v2_35

end AspisRefine.BorrowFix35
end
