import CompilerRowPoseidonExt25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem urem_val25 (x y z : Usize) (hy : 0 < y.val) (h : x % y = ok z) : z.val = x.val % y.val := by
  have hs := UScalar.rem_spec x (y := y) (by omega)
  rw [h] at hs
  have he := (Aeneas.Std.WP.spec_ok _).mp hs
  exact he

theorem ext_groups_val25 (platform : I1.PlatformWord64) (state out res : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.ext_groups_loop state out 0#usize = ok res) :
    ∀ i, i < 16 → (res[i]!).val = extG25 (fun j => (state[j]!).val) i := by
  apply writer_read_invariant
    (fun p => aspis_r0_poseidon_copy.ext_groups_loop.body state p.1 p.2)
    (fun p => p.2.val ≤ 4 ∧ ∀ i, i < 4 * p.2.val → (p.1[i]!).val = extG25 (fun j => (state[j]!).val) i)
    (fun b => ∀ i, i < 16 → (b[i]!).val = extG25 (fun j => (state[j]!).val) i)
    ?_ out 0#usize res ⟨by change (0:Nat) ≤ 4; decide, by intro i hi; simp at hi⟩ h
  intro a g r hi hh
  dsimp only at hi
  by_cases hl : g.val < 4
  · obtain ⟨q, hq, h2, h3, h4⟩ := ext_groups_step25 platform state a g r hl hh
    subst hq
    show q.2.val ≤ 4 ∧ ∀ i, i < 4 * q.2.val → (q.1[i]!).val = _
    have hn : q.2.val = g.val + 1 := by
      rw [h2, wrap_add_small platform g 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)]; rfl
    rw [hn]
    refine ⟨by omega, ?_⟩
    intro i hi'
    by_cases hlt : i < 4 * g.val
    · rw [h3 i hlt]; exact hi.2 i hlt
    · have hc : i = 4 * g.val + (i - 4 * g.val) := by omega
      have := h4 (i - 4 * g.val) (by omega)
      rw [← hc] at this
      rw [this]
      unfold extG25
      have e1 : i % 4 = i - 4 * g.val := by omega
      have e2 : i / 4 = g.val := by omega
      rw [e1, e2]
  · have := ext_groups_done25 state a g r hl hh
    subst this
    show ∀ i, i < 16 → (a[i]!).val = _
    have : g.val = 4 := by omega
    intro i hi'
    exact hi.2 i (by omega)

theorem sum4cast25 (w x y z : U32) :
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 w) (UScalar.cast .U64 x))
      (UScalar.cast .U64 y)) (UScalar.cast .U64 z)).val = w.val + x.val + y.val + z.val := by
  have hw := castb25 w
  have hx := castb25 x
  have hy := castb25 y
  have hz := castb25 z
  have c1 := cast64_25 w
  have c2 := cast64_25 x
  have c3 := cast64_25 y
  have c4 := cast64_25 z
  have h1 := addb25 (UScalar.cast .U64 w) (UScalar.cast .U64 x) (by omega) (by omega)
  have h2 := addb25 (U64.wrapping_add (UScalar.cast .U64 w) (UScalar.cast .U64 x)) (UScalar.cast .U64 y)
    (by omega) (by omega)
  have h3 := addb25 (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 w) (UScalar.cast .U64 x))
    (UScalar.cast .U64 y)) (UScalar.cast .U64 z) (by omega) (by omega)
  rw [h3, h2, h1, c1, c2, c3, c4]

theorem ext_sums_step25 (platform : I1.PlatformWord64) (grouped : Array U32 16#usize) (sums : Array U32 4#usize)
    (col : Usize) r' (hl : col.val < 4)
    (hh : aspis_r0_poseidon_copy.ext_sums_loop.body grouped sums col = ok r') :
    ∃ r, r' = .cont r ∧ r.2 = Usize.wrapping_add col 1#usize ∧ (∀ i, i ≠ col.val → r.1[i]! = sums[i]!) ∧
      (r.1[col.val]!).val = ((grouped[col.val]!).val + (grouped[4 + col.val]!).val +
        (grouped[8 + col.val]!).val + (grouped[12 + col.val]!).val) % pM25 := by
  unfold aspis_r0_poseidon_copy.ext_sums_loop.body at hh
  simp only [show col < 4#usize from hl, ↓reduceIte, lift, bind_ok] at hh
  obtain ⟨x0, hx0, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x1, hx1, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x2, hx2, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x3, hx3, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨rm, hrm, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨o1, ho1, hh⟩ := I1.bind_returns _ _ _ hh
  have hr : r' = .cont (o1, Usize.wrapping_add col 1#usize) := (Result.ok_injective hh).symm
  have e4 : (Usize.wrapping_add 4#usize col).val = 4 + col.val :=
    wrap_add_small platform _ _ (by simp only [show (4#usize).val = 4 from rfl]; omega)
  have e8 : (Usize.wrapping_add 8#usize col).val = 8 + col.val :=
    wrap_add_small platform _ _ (by simp only [show (8#usize).val = 8 from rfl]; omega)
  have e12 : (Usize.wrapping_add 12#usize col).val = 12 + col.val :=
    wrap_add_small platform _ _ (by simp only [show (12#usize).val = 12 from rfl]; omega)
  have r0 := index_read _ _ _ hx0
  have r1 := index_read _ _ _ hx1
  have r2 := index_read _ _ _ hx2
  have r3 := index_read _ _ _ hx3
  rw [e4] at r1
  rw [e8] at r2
  rw [e12] at r3
  have vr := rem_p_val25 _ _ rm castP25 hrm
  rw [sum4cast25] at vr
  have u1 := upd_val25 _ _ _ _ ho1
  have hb : rm.val < 2147483647 := by rw [vr]; exact Nat.mod_lt _ (by omega)
  subst hr
  refine ⟨(o1, Usize.wrapping_add col 1#usize), rfl, rfl, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [u1, if_neg hi]
  · dsimp only
    rw [u1, if_pos rfl, cast_small25 rm hb, vr, r0, r1, r2, r3]

theorem ext_sums_done25 (grouped : Array U32 16#usize) (sums : Array U32 4#usize) (col : Usize) r
    (hl : ¬ col.val < 4)
    (hh : aspis_r0_poseidon_copy.ext_sums_loop.body grouped sums col = ok r) : r = .done sums := by
  unfold aspis_r0_poseidon_copy.ext_sums_loop.body at hh
  have hn : ¬ col < 4#usize := hl
  simp only [hn, ↓reduceIte] at hh
  exact (Result.ok_injective hh).symm

theorem ext_sums_val25 (platform : I1.PlatformWord64) (grouped : Array U32 16#usize) (sums res : Array U32 4#usize)
    (h : aspis_r0_poseidon_copy.ext_sums_loop grouped sums 0#usize = ok res) :
    ∀ c, c < 4 → (res[c]!).val = ((grouped[c]!).val + (grouped[4 + c]!).val +
        (grouped[8 + c]!).val + (grouped[12 + c]!).val) % pM25 := by
  apply writer_read_invariant
    (fun p => aspis_r0_poseidon_copy.ext_sums_loop.body grouped p.1 p.2)
    (fun p => p.2.val ≤ 4 ∧ ∀ c, c < p.2.val → (p.1[c]!).val = ((grouped[c]!).val + (grouped[4 + c]!).val +
        (grouped[8 + c]!).val + (grouped[12 + c]!).val) % pM25)
    (fun b => ∀ c, c < 4 → (b[c]!).val = ((grouped[c]!).val + (grouped[4 + c]!).val +
        (grouped[8 + c]!).val + (grouped[12 + c]!).val) % pM25)
    ?_ sums 0#usize res ⟨by change (0:Nat) ≤ 4; decide, by intro i hi; simp at hi⟩ h
  intro a col r hi hh
  dsimp only at hi
  by_cases hl : col.val < 4
  · obtain ⟨q, hq, h2, h3, h4⟩ := ext_sums_step25 platform grouped a col r hl hh
    subst hq
    show q.2.val ≤ 4 ∧ ∀ c, c < q.2.val → (q.1[c]!).val = _
    have hn : q.2.val = col.val + 1 := by
      rw [h2, wrap_add_small platform col 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)]; rfl
    rw [hn]
    refine ⟨by omega, ?_⟩
    intro c hc
    by_cases he : c = col.val
    · subst he; exact h4
    · rw [h3 c he]; exact hi.2 c (by omega)
  · have := ext_sums_done25 grouped a col r hl hh
    subst this
    show ∀ c, c < 4 → (a[c]!).val = _
    have : col.val = 4 := by omega
    intro c hc
    exact hi.2 c (by omega)

theorem ext_add_step25 (platform : I1.PlatformWord64) (grouped : Array U32 16#usize) (sums : Array U32 4#usize)
    (out : Array U32 16#usize) (i : Usize) r' (hl : i.val < 16)
    (hh : aspis_r0_poseidon_copy.ext_add_loop.body grouped sums out i = ok r') :
    ∃ r, r' = .cont r ∧ r.2 = Usize.wrapping_add i 1#usize ∧ (∀ k, k ≠ i.val → r.1[k]! = out[k]!) ∧
      (r.1[i.val]!).val = ((grouped[i.val]!).val + (sums[i.val % 4]!).val) % pM25 := by
  unfold aspis_r0_poseidon_copy.ext_add_loop.body at hh
  simp only [show i < 16#usize from hl, ↓reduceIte, lift, bind_ok] at hh
  obtain ⟨x0, hx0, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨j, hj, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x1, hx1, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨z, hz, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨o1, ho1, hh⟩ := I1.bind_returns _ _ _ hh
  have hr : r' = .cont (o1, Usize.wrapping_add i 1#usize) := (Result.ok_injective hh).symm
  have vj := urem_val25 _ _ _ (by simp only [show (4#usize).val = 4 from rfl]; omega) hj
  simp only [show (4#usize).val = 4 from rfl] at vj
  have r0 := index_read _ _ _ hx0
  have r1 := index_read _ _ _ hx1
  rw [vj] at r1
  have vz := poseidon_add_val25 _ _ _ hz
  have u1 := upd_val25 _ _ _ _ ho1
  subst hr
  refine ⟨(o1, Usize.wrapping_add i 1#usize), rfl, rfl, ?_, ?_⟩
  · intro k hk
    dsimp only
    rw [u1, if_neg hk]
  · dsimp only
    rw [u1, if_pos rfl, vz, r0, r1]

theorem ext_add_done25 (grouped : Array U32 16#usize) (sums : Array U32 4#usize)
    (out : Array U32 16#usize) (i : Usize) r
    (hl : ¬ i.val < 16)
    (hh : aspis_r0_poseidon_copy.ext_add_loop.body grouped sums out i = ok r) : r = .done out := by
  unfold aspis_r0_poseidon_copy.ext_add_loop.body at hh
  have hn : ¬ i < 16#usize := hl
  simp only [hn, ↓reduceIte] at hh
  exact (Result.ok_injective hh).symm

theorem ext_add_val25 (platform : I1.PlatformWord64) (grouped : Array U32 16#usize) (sums : Array U32 4#usize)
    (out res : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.ext_add_loop grouped sums out 0#usize = ok res) :
    ∀ i, i < 16 → (res[i]!).val = ((grouped[i]!).val + (sums[i % 4]!).val) % pM25 := by
  apply writer_read_invariant
    (fun p => aspis_r0_poseidon_copy.ext_add_loop.body grouped sums p.1 p.2)
    (fun p => p.2.val ≤ 16 ∧ ∀ k, k < p.2.val → (p.1[k]!).val = ((grouped[k]!).val + (sums[k % 4]!).val) % pM25)
    (fun b => ∀ k, k < 16 → (b[k]!).val = ((grouped[k]!).val + (sums[k % 4]!).val) % pM25)
    ?_ out 0#usize res ⟨by change (0:Nat) ≤ 16; decide, by intro i hi; simp at hi⟩ h
  intro a i r hi hh
  dsimp only at hi
  by_cases hl : i.val < 16
  · obtain ⟨q, hq, h2, h3, h4⟩ := ext_add_step25 platform grouped sums a i r hl hh
    subst hq
    show q.2.val ≤ 16 ∧ ∀ k, k < q.2.val → (q.1[k]!).val = _
    have hn : q.2.val = i.val + 1 := by
      rw [h2, wrap_add_small platform i 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)]; rfl
    rw [hn]
    refine ⟨by omega, ?_⟩
    intro k hk
    by_cases he : k = i.val
    · subst he; exact h4
    · rw [h3 k he]; exact hi.2 k (by omega)
  · have := ext_add_done25 grouped sums a i r hl hh
    subst this
    show ∀ k, k < 16 → (a[k]!).val = _
    have : i.val = 16 := by omega
    intro k hk
    exact hi.2 k (by omega)

/-- The external linear layer on values. -/
def extS25 (s : Nat → Nat) (j : Nat) : Nat :=
  (extG25 s j + extG25 s (4 + j) + extG25 s (8 + j) + extG25 s (12 + j)) % pM25

def extLin25 (s : Nat → Nat) (i : Nat) : Nat := (extG25 s i + extS25 s (i % 4)) % pM25

theorem external_linear_val25 (platform : I1.PlatformWord64) (state res : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.external_linear state = ok res) :
    ∀ i, i < 16 → (res[i]!).val = extLin25 (fun j => (state[j]!).val) i := by
  unfold aspis_r0_poseidon_copy.external_linear at h
  obtain ⟨grouped, hg, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sums, hs, h⟩ := I1.bind_returns _ _ _ h
  have vg := ext_groups_val25 platform state _ grouped hg
  have vs := ext_sums_val25 platform grouped _ sums hs
  have va := ext_add_val25 platform grouped sums _ res h
  intro i hi
  rw [va i hi, vg i hi, vs (i % 4) (by omega), vg (i % 4) (by omega), vg (4 + i % 4) (by omega),
    vg (8 + i % 4) (by omega), vg (12 + i % 4) (by omega)]
  rfl

end I2
