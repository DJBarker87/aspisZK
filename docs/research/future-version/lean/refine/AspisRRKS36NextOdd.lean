import AspisRRKS32Node

/-! The non-final, odd-index digest branch of the item-29 loop body. -/
set_option autoImplicit false
namespace AspisRR.RoundKS36
open Aeneas Aeneas.Std Result ControlFlow AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS31 AspisRR.RoundKS32

theorem body_next_odd (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (a : Array U8 32#usize) (sibling : Slice U8)
    (old : DigestBytes) (back : DigestBytes → Array (Array U8 32#usize) 22#usize)
    (updated : Array U32 22#usize) (next : U32)
    (active : i < n) (hasNext : Usize.wrapping_add i 1#usize < n)
    (readNext : Array.index_usize idx (Usize.wrapping_add i 1#usize) = .ok next)
    (unpaired : next ≠ (index ^^^ 1#u32))
    (found : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok (some sibling))
    (odd : index &&& 1#u32 ≠ 0#u32)
    (readCur : Array.index_usize cur i = .ok a)
    (readNxt : Array.index_mut_usize nxt w = .ok (old, back))
    (writeIdx : Array.update idx w (U32.wrapping_shr index 1#u32) = .ok updated) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8]) idx nxt «at» w i index =
      .ok (cont (updated, back (bytesOf (H (flatten (parts sibling (Array.to_slice a))))),
        Usize.wrapping_add «at» 32#usize, Usize.wrapping_add w 1#usize,
        Usize.wrapping_add i 1#usize, next)) ∧
    DigCode.trace H (nodeCall sibling (Array.to_slice a)) =
      [[0x12] ++ sibling.val.map byteOf ++ [0xFF] ++ (Array.to_slice a).val.map byteOf] := by
  constructor
  · rw [body_runtime H runtime]
    simp at hasNext
    simp [bodyOracle, active, hasNext, readNext, unpaired, found, odd, readCur, readNxt, writeIdx, lift, parts]
  · exact (node_call H sibling (Array.to_slice a) old runtime).2

#print axioms body_next_odd
end AspisRR.RoundKS36
