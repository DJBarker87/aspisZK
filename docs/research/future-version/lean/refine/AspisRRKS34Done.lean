import AspisRRKS31Body

/-! The completed-loop branch of the item-29 emitted body. -/
set_option autoImplicit false
namespace AspisRR.RoundKS34
open Aeneas Aeneas.Std Result ControlFlow AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem body_done (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
    (slot : Slice U8) (tag sep : Array U8 1#usize) (idx : Array U32 22#usize)
    (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32)
    (finished : ¬ i < n) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot tag sep idx nxt «at» w i index =
      .ok (done (some (w, «at»), idx, nxt)) := by
  simp [aspis_r1_cost_probe.multiproof.merged_level_loop.body, finished]

#print axioms body_done
end AspisRR.RoundKS34
