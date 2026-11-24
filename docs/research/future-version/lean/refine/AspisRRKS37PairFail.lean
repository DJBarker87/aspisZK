import AspisRRKS32Node

/-! The paired-item digest branch of the item-29 loop body. -/
set_option autoImplicit false
namespace AspisRR.RoundKS37
open Aeneas Aeneas.Std Result ControlFlow AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS31 AspisRR.RoundKS32

theorem body_pair_next2_failure (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (a b : Array U8 32#usize) (old : DigestBytes)
    (back : DigestBytes → Array (Array U8 32#usize) 22#usize)
    (active : i < n) (hasNext : Usize.wrapping_add i 1#usize < n)
    (paired : Array.index_usize idx (Usize.wrapping_add i 1#usize) = .ok (index ^^^ 1#u32))
    (readCur : Array.index_usize cur i = .ok a)
    (readCurNext : Array.index_usize cur (Usize.wrapping_add i 1#usize) = .ok b)
    (readNxt : Array.index_mut_usize nxt w = .ok (old, back))
    (readNext2 : (if Usize.wrapping_add i 2#usize < n then
      Array.index_usize idx (Usize.wrapping_add i 2#usize) else .ok 0#u32) = .fail .arrayOutOfBounds) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8]) idx nxt «at» w i index =
      .fail .arrayOutOfBounds ∧
    DigCode.trace H (nodeCall (Array.to_slice a) (Array.to_slice b)) =
      [[0x12] ++ (Array.to_slice a).val.map byteOf ++ [0xFF] ++ (Array.to_slice b).val.map byteOf] := by
  constructor
  · rw [body_runtime H runtime]
    simp at hasNext readNext2
    simp [bodyOracle, active, hasNext, paired, readCur, readCurNext, readNxt, readNext2,
      lift, parts]
  · exact (node_call H (Array.to_slice a) (Array.to_slice b) old runtime).2

#print axioms body_pair_next2_failure
end AspisRR.RoundKS37
