import PathRowConstruct9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_tree_hiding
local instance : Inhabited PoolV1PairCopyRowLinkV1 := ⟨⟨.OwnerOutput,0#u16,0#u16⟩⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def pathRowsList9 (n : Nat) : List PoolV1PairCopyRowLinkV1 :=
  (List.range n).flatMap fun l =>
    [pathScheduled9 .current l,pathScheduled9 .left l,pathScheduled9 .right l]

theorem usizen9_val n (hn : n < 65536) : (usizen9 n).val = n := by
  simp [usizen9,Nat.mod_eq_of_lt hn]

theorem schedule_loop_inventory9 (platform : I1.PlatformWord64) input output
    (h : build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 input none 0#usize = ok (output,none)) :
    output.val = input.val ++ pathRowsList9 24 := by
  apply I1.loop_return_invariant
    (fun s => build_pool_v1_pair_forest_copy_row_schedule_v1_loop1.body s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ 24 ∧ s.2.1 = none ∧
      s.1.val = input.val ++ pathRowsList9 s.2.2.val)
    (fun s => s.1.val = input.val ++ pathRowsList9 24)
    ?_ (input,none,0#usize) (by simp [pathRowsList9]) (output,none) h
  rintro ⟨buf,failure,level⟩ ⟨hi,hf,hbuf⟩ res hh
  dsimp only at hi hf hbuf
  subst failure
  unfold build_pool_v1_pair_forest_copy_row_schedule_v1_loop1.body at hh
  dsimp only at hh
  split at hh
  · rename_i hl
    have lb : level.val < 24 := by simpa [POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1,UScalar.lt_equiv] using hl
    have leq : usizen9 level.val = level := UScalar.eq_of_val_eq (usizen9_val _ (by omega))
    have hp := forest_private_path_rows9 platform level lb
    simp only [core.option.Option.is_none,hp,bind_ok,↓reduceIte] at hh
    obtain ⟨pair,hpair,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨x,hx,hpair⟩ := I1.bind_returns _ _ _ hpair
    obtain ⟨buf1,h1,hpair⟩ := I1.bind_returns _ _ _ hpair
    obtain ⟨y,hy,hpair⟩ := I1.bind_returns _ _ _ hpair
    obtain ⟨buf2,h2,hpair⟩ := I1.bind_returns _ _ _ hpair
    obtain ⟨z,hz,hpair⟩ := I1.bind_returns _ _ _ hpair
    obtain ⟨buf3,h3,hpair⟩ := I1.bind_returns _ _ _ hpair
    cases Result.ok_injective hpair
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    have xn : x = pathScheduled9 .current level.val := by
      simpa [pathTriple9,Array.getElem!_Nat_eq,Array.make] using index_read _ _ _ hx
    have yn : y = pathScheduled9 .left level.val := by
      simpa [pathTriple9,Array.getElem!_Nat_eq,Array.make] using index_read _ _ _ hy
    have zn : z = pathScheduled9 .right level.val := by
      simpa [pathTriple9,Array.getElem!_Nat_eq,Array.make] using index_read _ _ _ hz
    have step := wrap_add_small platform level 1#usize (by simp; omega)
    change (level.wrapping_add 1#usize).val = level.val+1 at step
    dsimp only
    refine ⟨by rw [step]; omega,rfl,?_⟩
    rw [step,vec_push_eq _ _ _ h3,vec_push_eq _ _ _ h2,vec_push_eq _ _ _ h1,hbuf,xn,yn,zn]
    simp [pathRowsList9,List.range_succ,List.flatMap_append,List.append_assoc]
  · rename_i hl
    have lb : ¬ level.val < 24 := by simpa [POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1,UScalar.lt_equiv] using hl
    cases Result.ok_injective hh
    simpa only [show level.val = 24 by omega] using hbuf

theorem schedule_path_inventory9 (std : StdVecTryReserveExactContents)
    (platform : I1.PlatformWord64) schedule
    (h : build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok schedule)) :
    ∃ initial, NoPath9 initial ∧ schedule.val = initial.val ++ pathRowsList9 24 := by
  obtain ⟨initial,hn,hl⟩ := schedule_reserved_noPath9 std schedule h
  exact ⟨initial,hn,schedule_loop_inventory9 platform initial schedule hl⟩

#print axioms schedule_loop_inventory9
#print axioms schedule_path_inventory9
end I2
