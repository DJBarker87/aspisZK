import AspisRRKS31Body

/-! Early sibling exhaustion in the item-29 loop body. -/
set_option autoImplicit false
namespace AspisRR.RoundKS35
open Aeneas Aeneas.Std Result ControlFlow AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS31

theorem body_last_missing (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (tag sep : Array U8 1#usize) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (active : i < n) (last : ¬ Usize.wrapping_add i 1#usize < n)
    (missing : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok none) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot tag sep idx nxt «at» w i index =
      .ok (done (none, idx, nxt)) := by
  rw [body_runtime H runtime]
  simp at last
  have last' := Nat.not_lt.mpr last
  simp [bodyOracle, active, last', missing, lift]

#print axioms body_last_missing
end AspisRR.RoundKS35
