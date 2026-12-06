import CellTransportStatement
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Readback at the address consumed by one actual bank step. -/
theorem merged_step_read iter pt stable late iter1 k pt1 stable1 late1 isLate x
    (hk : k.val < 16384)
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
      ok (some k, iter1))
    (hb : late_row k = ok isLate)
    (hx : physicalSource pt k isLate = ok x)
    (h : merged_banks_loop.body iter pt stable late =
      ok (.cont (iter1, pt1, stable1, late1))) :
    pt1 = pt ∧ (if isLate then late1 else stable1)[k.val]! = x := by
  unfold merged_banks_loop.body at h
  rw [hn] at h
  simp only [bind_ok] at h
  obtain ⟨b, hblate, h⟩ := I1.bind_returns _ _ _ h
  rw [hb] at hblate
  cases Result.ok_injective hblate
  cases isLate with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    change (do
      let c ← k / 1024#usize
      let r ← k % 1024#usize
      copy_cell pt c r) = ok x at hx
    rw [hx] at h
    simp only [bind_ok] at h
    obtain ⟨st, hst, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨lt, _, h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    exact ⟨rfl, update_read_written _ _ k x (by simpa [Array.length] using hk) hst⟩
  | true =>
    simp only [↓reduceIte, bind_ok] at h
    obtain ⟨st, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨⟨pt2, y⟩, hy, h⟩ := I1.bind_returns _ _ _ h
    have he : pt2 = pt ∧ y = x := by
      unfold physicalSource at hx
      simp only [↓reduceIte] at hx
      obtain ⟨r, hr, hy⟩ := I1.bind_returns _ _ _ hy
      rw [hr] at hx
      simp only [bind_ok] at hx
      obtain ⟨block, hblock, hy⟩ := I1.bind_returns _ _ _ hy
      rw [hblock] at hx
      simp only [bind_ok] at hx
      obtain ⟨a, ha, hy⟩ := I1.bind_returns _ _ _ hy
      rw [ha] at hx
      simp only [bind_ok] at hx
      obtain ⟨localRow, hlocal, hy⟩ := I1.bind_returns _ _ _ hy
      rw [hlocal] at hx
      simp only [bind_ok, lift] at hy hx
      obtain ⟨c, hc, hy⟩ := I1.bind_returns _ _ _ hy
      rw [hc] at hx
      simp only [bind_ok, lift] at hy hx
      obtain ⟨z, hz, hy⟩ := I1.bind_returns _ _ _ hy
      rw [hz] at hx
      cases Result.ok_injective hx
      cases Result.ok_injective hy
      exact ⟨rfl, rfl⟩
    obtain ⟨lt, hlt, h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    exact ⟨he.1, (update_read_written _ _ k y (by simpa [Array.length] using hk) hlt).trans he.2⟩

#print axioms merged_step_read
end I2
