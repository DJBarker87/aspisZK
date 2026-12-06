import CompilerRowPoseidonArith25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem update_bound25 {α : Type} {n : Usize} (a b : Array α n) (i : Usize) (x : α)
    (h : Array.update a i x = ok b) : i.val < a.val.length := by
  unfold Array.update at h
  split at h
  · simp at h
  · rename_i y he
    have hi : a.val[i.val]? = some y := by simpa only [Array.getElem?_Usize_eq] using he
    exact (List.getElem?_eq_some_iff.mp hi).1

/-- Every successful emitted update reads back as the usual functional update. -/
theorem upd_val25 {α : Type} [Inhabited α] {n : Usize} (a b : Array α n) (i : Usize) (x : α)
    (h : Array.update a i x = ok b) (j : Nat) :
    b[j]! = if j = i.val then x else a[j]! := by
  by_cases hj : j = i.val
  · subst hj
    rw [if_pos rfl]
    exact update_read_written a b i x (update_bound25 a b i x h) h
  · rw [if_neg hj]
    exact update_read_frame a b i x j (fun he => hj he.symm) h

theorem arr4_get25 (m : Array U32 4#usize) (x0 x1 x2 x3 : U32) (hm : m.val = [x0, x1, x2, x3]) :
    m[0]! = x0 ∧ m[1]! = x1 ∧ m[2]! = x2 ∧ m[3]! = x3 := by
  simp [Array.getElem!_Nat_eq, hm]

/-- External linear layer, grouped 4x4 stage. -/
def extG25 (s : Nat → Nat) (i : Nat) : Nat :=
  mat4Nat25 (i % 4) (s (4 * (i / 4))) (s (4 * (i / 4) + 1)) (s (4 * (i / 4) + 2)) (s (4 * (i / 4) + 3))

theorem ext_groups_done25 (state out : Array U32 16#usize) (g : Usize) r
    (hl : ¬ g.val < 4)
    (hh : aspis_r0_poseidon_copy.ext_groups_loop.body state out g = ok r) : r = .done out := by
  unfold aspis_r0_poseidon_copy.ext_groups_loop.body at hh
  have hn : ¬ g < 4#usize := hl
  simp only [hn, ↓reduceIte] at hh
  exact (Result.ok_injective hh).symm

theorem ext_groups_step25 (platform : I1.PlatformWord64) (state out : Array U32 16#usize) (g : Usize) r'
    (hl : g.val < 4)
    (hh : aspis_r0_poseidon_copy.ext_groups_loop.body state out g = ok r') :
    ∃ r, r' = .cont r ∧
    r.2 = Usize.wrapping_add g 1#usize ∧ (∀ i, i < 4 * g.val → r.1[i]! = out[i]!) ∧
    ∀ c, c < 4 → (r.1[4 * g.val + c]!).val =
      mat4Nat25 c (state[4 * g.val]!).val (state[4 * g.val + 1]!).val (state[4 * g.val + 2]!).val
        (state[4 * g.val + 3]!).val := by
  unfold aspis_r0_poseidon_copy.ext_groups_loop.body at hh
  simp only [show g < 4#usize from hl, ↓reduceIte, lift, bind_ok] at hh
  obtain ⟨x0, hx0, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x1, hx1, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x2, hx2, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x3, hx3, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨m, hm, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨y0, hy0, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨o1, ho1, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨y1, hy1, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨o2, ho2, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨y2, hy2, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨o3, ho3, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨y3, hy3, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨o4, ho4, hh⟩ := I1.bind_returns _ _ _ hh
  have hr : r' = .cont (o4, Usize.wrapping_add g 1#usize) := (Result.ok_injective hh).symm
  have e0 : (Usize.wrapping_mul 4#usize g).val = 4 * g.val :=
    wrap_mul_small platform _ _ (by simp only [show (4#usize).val = 4 from rfl]; omega)
  have e1 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize g) 1#usize).val = 4 * g.val + 1 := by
    rw [wrap_add_small platform _ _ (by rw [e0]; simp only [show (1#usize).val = 1 from rfl]; omega), e0]; rfl
  have e2 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize g) 2#usize).val = 4 * g.val + 2 := by
    rw [wrap_add_small platform _ _ (by rw [e0]; simp only [show (2#usize).val = 2 from rfl]; omega), e0]; rfl
  have e3 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize g) 3#usize).val = 4 * g.val + 3 := by
    rw [wrap_add_small platform _ _ (by rw [e0]; simp only [show (3#usize).val = 3 from rfl]; omega), e0]; rfl
  have rx0 := index_read _ _ _ hx0
  have rx1 := index_read _ _ _ hx1
  have rx2 := index_read _ _ _ hx2
  have rx3 := index_read _ _ _ hx3
  rw [e0] at rx0
  rw [e1] at rx1
  rw [e2] at rx2
  rw [e3] at rx3
  obtain ⟨m0, m1, m2, m3, hmv, v0, v1, v2, v3⟩ := mat4_val25 _ _ _ _ _ hm
  obtain ⟨g0, g1, g2, g3⟩ := arr4_get25 m _ _ _ _ hmv
  have ry0 := index_read _ _ _ hy0
  have ry1 := index_read _ _ _ hy1
  have ry2 := index_read _ _ _ hy2
  have ry3 := index_read _ _ _ hy3
  simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl] at ry0 ry1 ry2 ry3
  rw [g0] at ry0
  rw [g1] at ry1
  rw [g2] at ry2
  rw [g3] at ry3
  have u1 := upd_val25 _ _ _ _ ho1
  have u2 := upd_val25 _ _ _ _ ho2
  have u3 := upd_val25 _ _ _ _ ho3
  have u4 := upd_val25 _ _ _ _ ho4
  rw [e0] at u1
  rw [e1] at u2
  rw [e2] at u3
  rw [e3] at u4
  subst hr
  refine ⟨(o4, Usize.wrapping_add g 1#usize), rfl, rfl, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [u4, u3, u2, u1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro c hc
    dsimp only
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [u4, u3, u2, u1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        ry0, v0, rx0, rx1, rx2, rx3]
    · rw [u4, u3, u2, u1, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        ry1, v1, rx0, rx1, rx2, rx3]
    · rw [u4, u3, u2, u1, if_neg (by omega), if_pos (by omega),
        ry2, v2, rx0, rx1, rx2, rx3]
    · rw [u4, u3, u2, u1, if_pos (by omega),
        ry3, v3, rx0, rx1, rx2, rx3]

end I2
