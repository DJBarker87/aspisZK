import AspisRRKS24Digest

/-! Item-29 on-chain merged-level dispatch; call-site refinement remains open. -/
set_option autoImplicit false
namespace AspisRR.RoundKS30
open Aeneas Aeneas.Std AspisX1

 theorem node_constants :
    aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG = 18#u8 ∧
    aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP = 255#u8 := by
  constructor <;> first | (unfold aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG; rfl) | (unfold aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP; rfl)

theorem merged_level_dispatch {H : Type} (d : aspis_core.digest.Digest32 H)
    (hash : H) (idx : Array Std.U32 22#usize)
    (cur nxt : Array (Array Std.U8 32#usize) 22#usize)
    (n : Std.Usize) (slot : Slice Std.U8) (pos : Std.Usize) :
    aspis_r1_cost_probe.multiproof.merged_level d hash idx cur nxt n slot pos =
      (do
        let index ← if n > 0#usize then Array.index_usize idx 0#usize else Result.ok 0#u32
        aspis_r1_cost_probe.multiproof.merged_level_loop d hash idx cur nxt n slot pos
          (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8])
          0#usize 0#usize index) := by
  simp only [aspis_r1_cost_probe.multiproof.merged_level, node_constants.1, node_constants.2]

#print axioms node_constants
#print axioms merged_level_dispatch
end AspisRR.RoundKS30
