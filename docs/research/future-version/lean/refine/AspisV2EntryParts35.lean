import AspisV2Codec35
import AspisV2Seg35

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

theorem entry_v2_parts35 (pool verifier profile release loader programdata hash policyBinding : Array U8 32#usize)
    (bump pbump : U8) (activation : U64) :
    let bytes := Array.to_slice (entryV2Image35 pool verifier profile release loader programdata hash policyBinding bump pbump activation)
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_VERIFIER_ENTRY_V2_MAGIC) ∧
    Slice.index_usize bytes 4#usize = .ok 3#u8 ∧
    Slice.index_usize bytes 5#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 6#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 7#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 312#usize = .ok bump ∧
    Slice.index_usize bytes 313#usize = .ok pbump ∧
    rangeSlice2 bytes 314#usize 320#usize = .ok (Array.to_slice (Array.repeat 6#usize 0#u8)) ∧
    rangeSlice2 bytes 8#usize 40#usize = .ok (Array.to_slice pool) ∧
    rangeSlice2 bytes 40#usize 72#usize = .ok (Array.to_slice verifier) ∧
    rangeSlice2 bytes 72#usize 104#usize = .ok (Array.to_slice profile) ∧
    rangeSlice2 bytes 104#usize 136#usize = .ok (Array.to_slice release) ∧
    rangeSlice2 bytes 136#usize 168#usize = .ok (Array.to_slice loader) ∧
    rangeSlice2 bytes 168#usize 200#usize = .ok (Array.to_slice programdata) ∧
    rangeSlice2 bytes 200#usize 232#usize = .ok (Array.to_slice hash) ∧
    rangeSlice2 bytes 232#usize 264#usize = .ok (Array.to_slice ZeroKey35) ∧
    rangeSlice2 bytes 264#usize 272#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes activation)) ∧
    rangeSlice2 bytes 272#usize 280#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes core.num.U64.MAX)) ∧
    rangeSlice2 bytes 280#usize 312#usize = .ok (Array.to_slice policyBinding) := by
  dsimp only
  have m : ∀ x : Array U8 32#usize, x.val.length = 32 := fun x => by simp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [-List.reduceReplicate,entryV2Image35,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,Array.to_slice,Array.repeat,Slice.eq_iff,
      POOL_V1_VERIFIER_ENTRY_V2_MAGIC,List.slice]
  · simp [-List.reduceReplicate,entryV2Image35,Slice.index_usize,Array.to_slice,List.slice]
  · simp [-List.reduceReplicate,entryV2Image35,Slice.index_usize,Array.to_slice,List.slice]
  · simp [-List.reduceReplicate,entryV2Image35,Slice.index_usize,Array.to_slice,List.slice]
  · simp [-List.reduceReplicate,entryV2Image35,Slice.index_usize,Array.to_slice,List.slice]
  · simp [-List.reduceReplicate,entryV2Image35,Slice.index_usize,Array.to_slice,List.slice]
  · simp [-List.reduceReplicate,entryV2Image35,Slice.index_usize,Array.to_slice,List.slice]
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val ++ release.val ++ loader.val ++ programdata.val ++ hash.val ++ ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump]) [] (Array.repeat 6#usize 0#u8)
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8]) (verifier.val ++ profile.val ++ release.val ++ loader.val ++ programdata.val ++ hash.val ++ ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) pool
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val) (profile.val ++ release.val ++ loader.val ++ programdata.val ++ hash.val ++ ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) verifier
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val) (release.val ++ loader.val ++ programdata.val ++ hash.val ++ ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) profile
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val) (loader.val ++ programdata.val ++ hash.val ++ ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) release
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val ++ release.val) (programdata.val ++ hash.val ++ ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) loader
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val ++ release.val ++ loader.val) (hash.val ++ ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) programdata
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val ++ release.val ++ loader.val ++ programdata.val) (ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) hash
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val ++ release.val ++ loader.val ++ programdata.val ++ hash.val) ((core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) ZeroKey35
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val ++ release.val ++ loader.val ++ programdata.val ++ hash.val ++ ZeroKey35.val) ((core.num.U64.to_le_bytes core.num.U64.MAX).val ++ policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) (core.num.U64.to_le_bytes activation)
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val ++ release.val ++ loader.val ++ programdata.val ++ hash.val ++ ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val) (policyBinding.val ++ [bump,pbump] ++ List.replicate 6 0#u8) (core.num.U64.to_le_bytes core.num.U64.MAX)
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])
  · exact range_seg35 _ ([65#u8,83#u8,69#u8,50#u8,3#u8,1#u8,1#u8,1#u8] ++ pool.val ++ verifier.val ++ profile.val ++ release.val ++ loader.val ++ programdata.val ++ hash.val ++ ZeroKey35.val ++ (core.num.U64.to_le_bytes activation).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val) ([bump,pbump] ++ List.replicate 6 0#u8) policyBinding
      (by simp [-List.reduceReplicate,entryV2Image35,ZeroKey35,Array.repeat,List.append_assoc]) _ _ (by simp [ZeroKey35,Array.repeat]) (by simp [ZeroKey35,Array.repeat])

#print axioms entry_v2_parts35
end AspisRefine.BorrowFix35
end
