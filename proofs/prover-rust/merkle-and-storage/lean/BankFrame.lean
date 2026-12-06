import PathLevel
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- A single actual bank step retains Parts and frames both physical banks.
The next-call equation names the call consumed by this same body return. -/
theorem merged_step_frame iter pt stable late iter1 k pt1 stable1 late1 (j : Nat)
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
      ok (some k, iter1))
    (hj : k.val ≠ j)
    (h : merged_banks_loop.body iter pt stable late =
      ok (.cont (iter1, pt1, stable1, late1))) :
    pt1 = pt ∧ stable1[j]! = stable[j]! ∧ late1[j]! = late[j]! := by
  unfold merged_banks_loop.body at h
  rw [hn] at h
  simp only [bind_ok] at h
  obtain ⟨b, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨x, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨st, hst, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨pt2, y⟩, hy, h⟩ := I1.bind_returns _ _ _ h
  have hp : pt2 = pt := by
    split at hy
    · simp only [lift, bind_ok] at hy
      obtain ⟨a, _, hy⟩ := I1.bind_returns _ _ _ hy
      obtain ⟨a1, _, hy⟩ := I1.bind_returns _ _ _ hy
      obtain ⟨a2, _, hy⟩ := I1.bind_returns _ _ _ hy
      obtain ⟨a3, _, hy⟩ := I1.bind_returns _ _ _ hy
      obtain ⟨a4, _, hy⟩ := I1.bind_returns _ _ _ hy
      obtain ⟨a5, _, hy⟩ := I1.bind_returns _ _ _ hy
      cases Result.ok_injective hy
      rfl
    · cases Result.ok_injective hy
      rfl
  obtain ⟨lt, hlt, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact ⟨hp, update_read_frame stable stable1 k x j hj hst,
    update_read_frame late late1 k y j hj hlt⟩

#print axioms merged_step_frame
end I2
