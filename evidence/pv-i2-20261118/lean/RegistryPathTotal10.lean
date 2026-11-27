import RegistryForestModel10
import PathRowConstruct9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

theorem path_rows_length10 (n : Nat) : (pathRowsList9 n).length = 3*n := by
  simp [pathRowsList9,List.length_flatMap]
  omega

theorem append_path_rows_total10 (platform : I1.PlatformWord64)
    (input : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (hlen : input.val.length ≤ 200) :
    ∃ out, build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 input none 0#usize = ok (out,none) ∧
      out.val = input.val ++ pathRowsList9 24 := by
  have total : build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 input none 0#usize ⦃
      r => r.2 = none ∧ r.1.val = input.val ++ pathRowsList9 24 ⦄ := by
    unfold build_pool_v1_pair_forest_copy_row_schedule_v1_loop1
    apply loop.spec_decr_nat (fun s => 24-s.2.2.val)
      (fun s => s.2.2.val ≤ 24 ∧ s.2.1 = none ∧ s.1.val = input.val ++ pathRowsList9 s.2.2.val)
    · rintro ⟨buf,failure,level⟩ ⟨hi,hf,hbuf⟩
      dsimp only at hi hf hbuf ⊢
      subst failure
      unfold build_pool_v1_pair_forest_copy_row_schedule_v1_loop1.body
      by_cases hlt : level < POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1
      · have lb : level.val < 24 := by simpa [POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1] using hlt
        rw [if_pos hlt]
        simp only [core.option.Option.is_none,↓reduceIte]
        rw [forest_private_path_rows9 platform level lb]
        simp [pathTriple9,Array.index_usize,bind_tc_eq,bind_ok]
        have blen : buf.val.length ≤ 272 := by
          have he := congrArg List.length hbuf
          rw [List.length_append,path_rows_length10] at he
          omega
        have cap : buf.val.length < Usize.max := by scalar_tac
        apply spec_bind (alloc.vec.Vec.push_spec buf _ cap)
        intro b1 h1
        have cap1 : b1.val.length < Usize.max := by rw [h1]; simp; scalar_tac
        apply spec_bind (alloc.vec.Vec.push_spec b1 _ cap1)
        intro b2 h2
        have cap2 : b2.val.length < Usize.max := by rw [h2,h1]; simp; scalar_tac
        apply spec_bind (alloc.vec.Vec.push_spec b2 _ cap2)
        intro b3 h3
        simp only [lift,bind_tc_eq,bind_ok,spec_ok]
        have step := wrap_add_small platform level 1#usize (by simp; omega)
        change (level.wrapping_add 1#usize).val = level.val+1 at step
        refine ⟨by rw [step]; omega,by trivial,?_,by rw [step]; omega⟩
        rw [h3,h2,h1,hbuf,step]
        simp [pathRowsList9,List.range_succ,List.flatMap_append,List.append_assoc]
      · have lb : ¬level.val < 24 := by simpa [POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1] using hlt
        simp only [hlt,↓reduceIte,spec_ok]
        refine ⟨by trivial,?_⟩
        simpa only [show level.val = 24 by omega] using hbuf
    · simp [pathRowsList9]
  obtain ⟨⟨out,failure⟩,h,hf,vals⟩ := spec_return7 _ _ total
  dsimp only at hf vals
  subst failure
  exact ⟨out,h,vals⟩

#print axioms append_path_rows_total10
end I2
