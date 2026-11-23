import AspisV2Entry35
import AspisV2EntryParts35

/-! Round 35. Plain byte image of the V2 registry entry accepted by the emitted V2 entry decoder, field by
field. Premise: the adopted byte-comparison row only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix35
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open aspis_statement.pool_v1.verifier_registry

theorem entry_v2_decode35 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool verifier profile release loader programdata hash policyBinding : Array U8 32#usize)
    (bump pbump : U8) (activation : U64)
    (nonzero : ∀ b ∈ [pool,verifier,profile,release,loader,programdata,hash,policyBinding], NonzeroBytes18 b) :
    decode_verifier_registry_entry_v2 (Array.to_slice (entryV2Image35 pool verifier profile release loader programdata hash policyBinding bump pbump activation)) =
      .ok (.Ok (EntryV2Value35 pool verifier profile release loader programdata hash policyBinding bump pbump activation)) := by
  obtain ⟨magic,version,status,statement,mode,bumpRead,pbumpRead,reserved,poolRead,verifierRead,profileRead,releaseRead,
    loaderRead,dataRead,hashRead,authorityRead,activationRead,retirementRead,bindingRead⟩ :=
    entry_v2_parts35 pool verifier profile release loader programdata hash policyBinding bump pbump activation
  have valid := entry_v2_valid35 pool verifier profile release loader programdata hash policyBinding bump pbump activation nonzero
  have active : VerifierEntryStatusV1.Insts.CoreConvertTryFromU8PoolV1VerifierRegistryFormatError.try_from 1#u8 = .ok (.Ok .Active) := by
    unfold VerifierEntryStatusV1.Insts.CoreConvertTryFromU8PoolV1VerifierRegistryFormatError.try_from
    rfl
  unfold decode_verifier_registry_entry_v2
  simp only [array_len12,POOL_V1_VERIFIER_ENTRY_V2_BYTES,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false,
    magic,compare_self3 row,version,POOL_V1_VERIFIER_ENTRY_V2_VERSION,mode,
    POOL_V1_VERIFIER_DEPLOYMENT_MODE_IMMUTABLE_LOADER_V3,reserved,status,active,statement,bumpRead,pbumpRead,
    poolRead,verifierRead,profileRead,releaseRead,loaderRead,dataRead,hashRead,authorityRead,activationRead,
    retirementRead,bindingRead,copy_array_slice10,core.result.Result.unwrap,u64_bytes_roundtrip,lift,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp only [EntryV2Value35] at valid
  rw [valid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,EntryV2Value35]

#print axioms entry_v2_decode35
end AspisRefine.BorrowFix35
end
