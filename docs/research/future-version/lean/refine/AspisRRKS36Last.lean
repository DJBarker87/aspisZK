import AspisRRKS32Node

/-! The last-item, even-index digest branch of the item-29 loop body. -/
set_option autoImplicit false
namespace AspisRR.RoundKS36
open Aeneas Aeneas.Std Result ControlFlow AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS31 AspisRR.RoundKS32

theorem body_last_even (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (a : Array U8 32#usize) (sibling : Slice U8)
    (old : DigestBytes) (back : DigestBytes → Array (Array U8 32#usize) 22#usize)
    (updated : Array U32 22#usize)
    (active : i < n) (last : ¬ Usize.wrapping_add i 1#usize < n)
    (found : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok (some sibling))
    (even : index &&& 1#u32 = 0#u32)
    (readCur : Array.index_usize cur i = .ok a)
    (readNxt : Array.index_mut_usize nxt w = .ok (old, back))
    (writeIdx : Array.update idx w (U32.wrapping_shr index 1#u32) = .ok updated) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8]) idx nxt «at» w i index =
      .ok (cont (updated, back (bytesOf (H (flatten (parts (Array.to_slice a) sibling)))),
        Usize.wrapping_add «at» 32#usize, Usize.wrapping_add w 1#usize,
        Usize.wrapping_add i 1#usize, 0#u32)) ∧
    DigCode.trace H (nodeCall (Array.to_slice a) sibling) =
      [[0x12] ++ (Array.to_slice a).val.map byteOf ++ [0xFF] ++ sibling.val.map byteOf] := by
  constructor
  · rw [body_runtime H runtime]
    simp at last
    have last' := Nat.not_lt.mpr last
    simp [bodyOracle, active, last', found, even, readCur, readNxt, writeIdx, lift, parts]
  · exact (node_call H (Array.to_slice a) sibling old runtime).2

#print axioms body_last_even
end AspisRR.RoundKS36
