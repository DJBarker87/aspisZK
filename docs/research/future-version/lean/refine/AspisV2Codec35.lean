import AspisPoolHashRegistryCorrected4
import AspisWithdrawRegistryV2_25

/-! Round 35. Plain byte images of the V2 verifier registry and V2 registry entry that the emitted V2 decoders
accept, with the decoded values stated field by field. No account, borrow, runtime or helper success is assumed;
the only premise is the adopted byte-comparison row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix35
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open aspis_statement.pool_v1.verifier_registry

def ZeroKey35 : Array U8 32#usize := Array.repeat 32#usize 0#u8

theorem zero_binding35 : required_binding_is_zero ZeroKey35 = .ok true := by
  simp [required_binding_is_zero,ZeroKey35,byte_array_eq3]

/-- Registry V2 value: immutable flag (value 2), zero authority, deployment mode 1. -/
def RegistryV2Value35 (pool binding registryProgram loader programdata hash : Array U8 32#usize)
    (bump pbump : U8) (generation delay : U64) : VerifierRegistryV2 :=
  ⟨2#u8,bump,pool,ZeroKey35,binding,generation,delay,registryProgram,loader,programdata,pbump,hash⟩

def registryV2Image35 (pool binding registryProgram loader programdata hash : Array U8 32#usize)
    (bump pbump : U8) (generation delay : U64) : Array U8 256#usize :=
  Array.make 256#usize
    ([65#u8,83#u8,82#u8,50#u8,3#u8,2#u8,1#u8,bump] ++ pool.val ++ ZeroKey35.val ++ binding.val ++
      (core.num.U64.to_le_bytes generation).val ++ (core.num.U64.to_le_bytes delay).val ++
      registryProgram.val ++ loader.val ++ programdata.val ++ hash.val ++ [pbump] ++ List.replicate 7 0#u8)
    (by simp [ZeroKey35,Array.repeat])

/-- Entry V2 value: active, statement version 1, no retirement, zero expected upgrade authority. -/
def EntryV2Value35 (pool verifier profile release loader programdata hash policyBinding : Array U8 32#usize)
    (bump pbump : U8) (activation : U64) : VerifierRegistryEntryV2 :=
  ⟨.Active,1#u8,bump,pool,verifier,profile,release,loader,programdata,pbump,hash,ZeroKey35,
    activation,core.num.U64.MAX,policyBinding⟩

def entryV2Image35 (pool verifier profile release loader programdata hash policyBinding : Array U8 32#usize)
    (bump pbump : U8) (activation : U64) : Array U8 320#usize :=
  Array.make 320#usize
    ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val ++ release.val ++
      loader.val ++ programdata.val ++ hash.val ++ ZeroKey35.val ++
      (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++
      policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8)
    (by simp [ZeroKey35,Array.repeat])

theorem registry_v2_valid35 (pool binding registryProgram loader programdata hash : Array U8 32#usize)
    (bump pbump : U8) (generation delay : U64)
    (nonzero : ∀ b ∈ [pool,binding,registryProgram,loader,programdata,hash], NonzeroBytes18 b)
    (positive : delay ≠ 0#u64) :
    validate_verifier_registry_v2 (RegistryV2Value35 pool binding registryProgram loader programdata hash bump pbump generation delay) =
      .ok (.Ok ()) := by
  have h1 := nonzero pool (by simp)
  have h2 := nonzero binding (by simp)
  have h3 := nonzero registryProgram (by simp)
  have h4 := nonzero loader (by simp)
  have h5 := nonzero programdata (by simp)
  have h6 := nonzero hash (by simp)
  have and2 : (2#u8 &&& 2#u8) = 2#u8 := by decide
  have immutable : POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE
    rfl
  have paused : POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED
    rfl
  unfold validate_verifier_registry_v2
  simp [RegistryV2Value35,required_binding_is_zero,nonzero_compare3 _ h1,nonzero_compare3 _ h2,
    nonzero_compare3 _ h3,nonzero_compare3 _ h4,nonzero_compare3 _ h5,nonzero_compare3 _ h6,
    VerifierRegistryV2.is_immutable,immutable,paused,and2,POOL_V1_VERIFIER_REGISTRY_FLAGS_MASK,
    ZeroKey35,byte_array_eq3,positive,lift,bind_ok]
  decide

#print axioms registry_v2_valid35

theorem registry_v2_parts35 (pool binding registryProgram loader programdata hash : Array U8 32#usize)
    (bump pbump : U8) (generation delay : U64) :
    let bytes := Array.to_slice (registryV2Image35 pool binding registryProgram loader programdata hash bump pbump generation delay)
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_VERIFIER_REGISTRY_V2_MAGIC) ∧
    Slice.index_usize bytes 4#usize = .ok 3#u8 ∧
    Slice.index_usize bytes 5#usize = .ok 2#u8 ∧
    Slice.index_usize bytes 6#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 7#usize = .ok bump ∧
    Slice.index_usize bytes 248#usize = .ok pbump ∧
    rangeSlice2 bytes 249#usize 256#usize = .ok (Array.to_slice (Array.repeat 7#usize 0#u8)) ∧
    rangeSlice2 bytes 8#usize 40#usize = .ok (Array.to_slice pool) ∧
    rangeSlice2 bytes 40#usize 72#usize = .ok (Array.to_slice ZeroKey35) ∧
    rangeSlice2 bytes 72#usize 104#usize = .ok (Array.to_slice binding) ∧
    rangeSlice2 bytes 104#usize 112#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes generation)) ∧
    rangeSlice2 bytes 112#usize 120#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes delay)) ∧
    rangeSlice2 bytes 120#usize 152#usize = .ok (Array.to_slice registryProgram) ∧
    rangeSlice2 bytes 152#usize 184#usize = .ok (Array.to_slice loader) ∧
    rangeSlice2 bytes 184#usize 216#usize = .ok (Array.to_slice programdata) ∧
    rangeSlice2 bytes 216#usize 248#usize = .ok (Array.to_slice hash) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [-List.reduceReplicate,rangeSlice2,registryV2Image35,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.index_usize,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,ZeroKey35,
    List.take_append,List.drop_append,List.take_take,List.append_assoc,
    POOL_V1_VERIFIER_REGISTRY_V2_MAGIC,
    List.take_of_length_le (by simp : pool.val.length ≤ 32),
    List.take_of_length_le (by simp : binding.val.length ≤ 32),
    List.take_of_length_le (by simp : registryProgram.val.length ≤ 32),
    List.take_of_length_le (by simp : loader.val.length ≤ 32),
    List.take_of_length_le (by simp : programdata.val.length ≤ 32),
    List.take_of_length_le (by simp : hash.val.length ≤ 32),
    List.take_of_length_le (by simp : (core.num.U64.to_le_bytes generation).val.length ≤ 8),
    List.take_of_length_le (by simp : (core.num.U64.to_le_bytes delay).val.length ≤ 8)]

theorem registry_v2_decode35 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool binding registryProgram loader programdata hash : Array U8 32#usize)
    (bump pbump : U8) (generation delay : U64)
    (nonzero : ∀ b ∈ [pool,binding,registryProgram,loader,programdata,hash], NonzeroBytes18 b)
    (positive : delay ≠ 0#u64) :
    decode_verifier_registry_v2 (Array.to_slice (registryV2Image35 pool binding registryProgram loader programdata hash bump pbump generation delay)) =
      .ok (.Ok (RegistryV2Value35 pool binding registryProgram loader programdata hash bump pbump generation delay)) := by
  obtain ⟨magic,version,flags,mode,bumpRead,pbumpRead,reserved,poolRead,authorityRead,bindingRead,generationRead,delayRead,
    programRead,loaderRead,dataRead,hashRead⟩ :=
    registry_v2_parts35 pool binding registryProgram loader programdata hash bump pbump generation delay
  have valid := registry_v2_valid35 pool binding registryProgram loader programdata hash bump pbump generation delay nonzero positive
  unfold decode_verifier_registry_v2
  simp only [array_len12,POOL_V1_VERIFIER_REGISTRY_V2_BYTES,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false,
    magic,compare_self3 row,version,POOL_V1_VERIFIER_REGISTRY_V2_VERSION,mode,
    POOL_V1_VERIFIER_DEPLOYMENT_MODE_IMMUTABLE_LOADER_V3,reserved,flags,bumpRead,pbumpRead,
    poolRead,authorityRead,bindingRead,generationRead,delayRead,programRead,loaderRead,dataRead,hashRead,
    copy_array_slice10,core.result.Result.unwrap,u64_bytes_roundtrip,lift,bind_ok]
  simp only [RegistryV2Value35] at valid
  rw [valid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,RegistryV2Value35]

#print axioms registry_v2_decode35
end AspisRefine.BorrowFix35
end
