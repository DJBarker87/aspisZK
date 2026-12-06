import ReserveBoundary8
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem push_mem8 (before after : alloc.vec.Vec PoolV1PairCopyRowLinkV1) x
    (h : alloc.vec.Vec.push before x = ok after) :
    ∀ y ∈ before.val, y ∈ after.val := by
  intro y hy
  rw [vec_push_eq before after x h]
  exact List.mem_append_left _ hy

/-- The append loop never removes a row supplied by reserve, including a path
row not in the intended 24-level inventory. -/
theorem schedule_loop_keeps_prefix8 input failure level output fail
    (h : build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 input failure level = ok (output,fail)) :
    ∀ x ∈ input.val, x ∈ output.val := by
  apply I1.loop_return_invariant
    (fun s => build_pool_v1_pair_forest_copy_row_schedule_v1_loop1.body s.1 s.2.1 s.2.2)
    (fun s => ∀ x ∈ input.val, x ∈ s.1.val)
    (fun s => ∀ x ∈ input.val, x ∈ s.1.val)
    ?_ (input,failure,level) (by intro x hx; exact hx) (output,fail) h
  rintro ⟨buf,failure,level⟩ old res hh
  unfold build_pool_v1_pair_forest_copy_row_schedule_v1_loop1.body at hh
  dsimp only at old hh
  split at hh
  · split at hh
    · obtain ⟨r,hr,hh⟩ := I1.bind_returns _ _ _ hh
      cases r with
      | Ok links =>
        obtain ⟨pair,hpair,hh⟩ := I1.bind_returns _ _ _ hh
        obtain ⟨x,hx,hpair⟩ := I1.bind_returns _ _ _ hpair
        obtain ⟨buf1,h1,hpair⟩ := I1.bind_returns _ _ _ hpair
        obtain ⟨y,hy,hpair⟩ := I1.bind_returns _ _ _ hpair
        obtain ⟨buf2,h2,hpair⟩ := I1.bind_returns _ _ _ hpair
        obtain ⟨z,hz,hpair⟩ := I1.bind_returns _ _ _ hpair
        obtain ⟨buf3,h3,hpair⟩ := I1.bind_returns _ _ _ hpair
        cases Result.ok_injective hpair
        try simp only [lift,bind_ok] at hh
        cases Result.ok_injective hh
        intro a ha
        exact push_mem8 _ _ _ h3 a (push_mem8 _ _ _ h2 a (push_mem8 _ _ _ h1 a (old a ha)))
      | Err error =>
        simp only [lift,bind_ok] at hh
        cases Result.ok_injective hh
        exact old
    · cases Result.ok_injective hh
      exact old
  · cases Result.ok_injective hh
    exact old

#print axioms push_mem8
#print axioms schedule_loop_keeps_prefix8
end I2
