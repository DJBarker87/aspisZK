import AspisPoolHashPackRead4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3 AspisRefine.Payment.Codecs

def AsciiSeed4 (seed : Array U8 32#usize) : Prop := ∀ x ∈ seed.val, x.val < 128

@[step] theorem pack_write4 (seed : Array U8 32#usize) (chunk : Usize) (word : U64)
    (chunkBound : chunk.val < 4) (ascii : AsciiSeed4 seed) (group : Usize) (groupBound : group.val ≤ 8) :
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1 seed chunk word group
      ⦃ fun out => AsciiSeed4 out ⦄ := by
  unfold nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1
  apply loop.spec_decr_nat (fun s : Array U8 32#usize × Usize => 8-s.2.val)
    (fun s => AsciiSeed4 s.1 ∧ s.2.val ≤ 8) AsciiSeed4
  · rintro ⟨seed,group⟩ ⟨ascii,bound⟩
    dsimp only at bound ascii ⊢
    by_cases small : group.val < 8
    · have index := pack_index4 8#usize chunk group (by scalar_tac) chunkBound small
      have next := (frontier_indices group (by omega)).2.2.2
      unfold nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1.body
      simp only [show group < 8#usize from by scalar_tac,ite_true,lift,bind_ok]
      step*
      all_goals try scalar_tac
      all_goals constructor
      · intro x member
        simp_all only [Array.set_val_eq]
        rcases List.mem_or_eq_of_mem_set member with old | rfl
        · exact ascii x old
        · exact pack_ascii4 word _
      · omega
    · unfold nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1.body
      simp only [show ¬group < 8#usize from by scalar_tac,ite_false,spec_ok]
      exact ascii
  · exact ⟨ascii,groupBound⟩

#print axioms pack_write4
end AspisRefine.PoolHash4
