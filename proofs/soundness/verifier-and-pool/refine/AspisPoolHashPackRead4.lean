import AspisPoolHashPackArithmetic4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3 AspisRefine.Payment.Codecs

@[step] theorem pack_read4 (digest : Array U8 32#usize) (chunk : Usize)
    (chunkBound : chunk.val < 4) (word : U64) (byte : Usize) (byteBound : byte.val ≤ 7) :
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0 digest chunk word byte
      ⦃ fun _ => True ⦄ := by
  unfold nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0
  apply loop.spec_decr_nat (fun s : U64 × Usize => 7-s.2.val)
    (fun s => s.2.val ≤ 7) (fun _ => True)
  · rintro ⟨word,byte⟩ bound
    dsimp only at bound ⊢
    by_cases small : byte.val < 7
    · have index := pack_index4 7#usize chunk byte (by scalar_tac) chunkBound (by omega)
      have next := (frontier_indices byte (by omega)).2.2.2
      unfold nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0.body
      simp only [show byte < 7#usize from by scalar_tac,ite_true,lift,bind_ok]
      step*
      all_goals scalar_tac
    · unfold nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0.body
      simp only [show ¬byte < 7#usize from by scalar_tac,ite_false,spec_ok]
  · exact byteBound

#print axioms pack_read4
end AspisRefine.PoolHash4
