import AspisPoolHashPackWrite4
import AspisWithdrawComputationGoals18

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3 AspisRefine.Payment.Codecs
open AspisRefine.BorrowFix18

@[step] theorem pack_outer4 (digest : Array U8 32#usize) (seed : Array U8 32#usize)
    (chunk : Usize) (bound : chunk.val ≤ 4) (ascii : AsciiSeed4 seed) :
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0 digest seed chunk
      ⦃ fun out => AsciiSeed4 out ⦄ := by
  unfold nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0
  apply loop.spec_decr_nat (fun s : Array U8 32#usize × Usize => 4-s.2.val)
    (fun s => AsciiSeed4 s.1 ∧ s.2.val ≤ 4) AsciiSeed4
  · rintro ⟨seed,chunk⟩ ⟨ascii,bound⟩
    dsimp only at ascii bound ⊢
    by_cases small : chunk.val < 4
    · have next := (frontier_indices chunk (by omega)).2.2.2
      unfold nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0.body
      simp only [show chunk < 4#usize from by scalar_tac,ite_true]
      step*
      all_goals try scalar_tac
      all_goals simp_all
    · unfold nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0.body
      simp only [show ¬chunk < 4#usize from by scalar_tac,ite_false,spec_ok]
      exact ascii
  · exact ⟨ascii,bound⟩

theorem marker_pack4 : MarkerPackGoal18 := by
  intro digest
  have ascii : AsciiSeed4 (Array.repeat 32#usize 0#u8) := by
    intro x hx
    simp only [Array.repeat_val,List.mem_replicate] at hx
    rcases hx with ⟨_,rfl⟩
    decide
  obtain ⟨seed,he,ha⟩ := spec_result (pack_outer4 digest (Array.repeat 32#usize 0#u8) 0#usize (by scalar_tac) ascii)
  exact ⟨seed,he,ha⟩

#print axioms pack_outer4
#print axioms marker_pack4
end AspisRefine.PoolHash4
