import ScheduleKinds9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem schedule_shift_noPath9 v i out (hv : NoPath9 v)
    (h : build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 v i = ok out) : NoPath9 out := by
  apply I1.loop_return_invariant
    (fun s => build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body s.1 s.2)
    (fun s => NoPath9 s.1) (fun s => NoPath9 s) ?_ (v,i) hv out h
  rintro ⟨buf,i⟩ hi res hh
  unfold build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body at hh
  dsimp only at hi hh
  split at hh
  · obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
    try simp only [lift,bind_ok] at hh
    obtain ⟨buf1,h1,hh⟩ := I1.bind_returns _ _ _ hh
    have hn1 : NoPath9 buf1 := by
      split at h1
      · try simp only [lift,bind_ok] at h1
        obtain ⟨⟨y,back⟩,hm,h1⟩ := I1.bind_returns _ _ _ h1
        try simp only [lift,bind_ok] at h1
        cases Result.ok_injective h1
        exact mut_noPath9 buf i y back hi hm _ rfl
      · cases Result.ok_injective h1
        exact hi
    obtain ⟨y,hy,hh⟩ := I1.bind_returns _ _ _ hh
    try simp only [lift,bind_ok] at hh
    obtain ⟨buf2,h2,hh⟩ := I1.bind_returns _ _ _ hh
    have hn2 : NoPath9 buf2 := by
      split at h2
      · try simp only [lift,bind_ok] at h2
        obtain ⟨⟨z,back⟩,hm,h2⟩ := I1.bind_returns _ _ _ h2
        try simp only [lift,bind_ok] at h2
        cases Result.ok_injective h2
        exact mut_noPath9 buf1 i z back hn1 hm _ rfl
      · cases Result.ok_injective h2
        exact hn1
    try simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    exact hn2
  · cases Result.ok_injective hh
    exact hi

/-- Successful schedule exposes a path-free prefix, preserved by try_reserve_exact contents. -/
theorem schedule_reserved_noPath9 (std : StdVecTryReserveExactContents) schedule
    (h : build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok schedule)) :
    ∃ reserved, NoPath9 reserved ∧
      build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 reserved none 0#usize = ok (schedule,none) := by
  unfold build_pool_v1_pair_forest_copy_row_schedule_v1 at h
  obtain ⟨legacy,hl,h⟩ := I1.bind_returns _ _ _ h
  cases legacy <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  case Err e => simp at h
  case Ok legacy =>
    obtain ⟨stripped,hstrip,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨before,hbefore,h⟩ := I1.bind_returns _ _ _ h
    have hn : NoPath9 stripped := stripped_noPath9 _ _ _ _
      (by intro x hx; simp [alloc.vec.Vec.new] at hx) hstrip
    have hb := schedule_shift_noPath9 _ _ _ hn hbefore
    simp only [lift,bind_ok] at h
    obtain ⟨⟨r1,reserved⟩,hr,h⟩ := I1.bind_returns _ _ _ h
    simp only [Aeneas.Std.uncurry] at h
    cases r1 with
    | Err _ => simp at h
    | Ok u =>
      cases u
      have hnr : NoPath9 reserved := by
        intro x hx
        rw [std _ _ _ _ _ _ hr] at hx
        exact hb x hx
      obtain ⟨⟨out,failure⟩,ho,h⟩ := I1.bind_returns _ _ _ h
      simp only [Aeneas.Std.uncurry] at h
      cases failure <;> simp only at h
      · split at h
        · simp at h
        · obtain ⟨counts,hc,h⟩ := I1.bind_returns _ _ _ h
          cases counts <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
          · cases Result.ok_injective h
            exact ⟨reserved,hnr,ho⟩
          · simp at h
      · simp at h

#print axioms schedule_shift_noPath9
#print axioms schedule_reserved_noPath9
end I2
