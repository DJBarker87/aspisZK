import Apply38d
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000


/-- One padding row is zero on an active row. -/
theorem padding_row_zero38 {H : Type} (dg : aspis_core.digest.Digest32 H) (expander : SeedExpander H)
    (row : Usize) (act : Bool) (dependent : Usize) (q : aspis_core.field.QM31) (e' : SeedExpander H)
    (hact : act = true)
    (h : sample_mask_h1_padding_row dg expander row act dependent = ok (core.result.Result.Ok q, e')) :
    q = aspis_core.field.QM31.ZERO := by
  unfold sample_mask_h1_padding_row at h
  subst hact
  simp only [ite_true] at h
  have e := Result.ok_injective h
  have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
  exact e1.symm

/-- The padding loop keeps every active row zero. -/
theorem padding_from_zero38 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (active : Array Bool 1024#usize) (dependent : Usize) :
    ∀ (n : Nat) (expander : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (row : Usize),
      1024 - row.val = n → row.val ≤ 1024 → values.val.length = row.val →
      (∀ r, r < row.val → active.val[r]! = true → values.val[r]! = aspis_core.field.QM31.ZERO) →
      ∀ out e', sample_mask_h1_padding_from dg expander values row active dependent
        = ok (core.result.Result.Ok out, e') →
        ∀ r, r < 1024 → active.val[r]! = true → out.val[r]! = aspis_core.field.QM31.ZERO := by
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro expander values row hn hrle hlen hz out e' h
    rw [sample_mask_h1_padding_from] at h
    obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
    have hiz := Result.ok_injective (hi.symm.trans hzr)
    subst hiz
    by_cases hge : i ≤ row
    · simp only [ge_iff_le, hge, ite_true] at h
      have e := Result.ok_injective h
      have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
      subst e1
      have hge2 : 1024 ≤ row.val := by
        have := hge; simp [UScalar.le_equiv, vzr] at this; exact this
      intro r hr
      exact hz r (by omega)
    · simp only [ge_iff_le, hge, ite_false] at h
      have hr1 : row.val < 1024 := by
        have := hge; simp [UScalar.le_equiv, vzr] at this; exact this
      obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨⟨r, expander1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
      rcases r with val | err
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have e2 := Result.ok_injective hcf
        subst e2
        dsimp only at h
        obtain ⟨values1, hv1, h⟩ := I1.bind_returns _ _ _ h
        simp only [lift, bind_ok] at h
        have hq := fun hact => padding_row_zero38 dg expander row b dependent val expander1 hact hr
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        have h1 : (1#usize).val = 1 := by simp
        have hp := vec_push_read26 _ _ _ hv1
        have eb := I2.index_read active row b hb
        have hbact : b = active.val[row.val]! := by rw [eb, Array.getElem!_Nat_eq]
        refine ih (1024 - (row.wrapping_add 1#usize).val) (by rw [hw, h1]; omega) _ _ _ rfl
          (by rw [hw, h1]; omega) (by rw [hp, hw, h1]; simp [hlen]) ?_ out e' h
        intro r' hr' hact'
        rw [hw, h1] at hr'
        rw [hp]
        by_cases hlt : r' < row.val
        · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
          exact hz r' hlt hact'
        · have : r' = row.val := by omega
          subst this
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hq (by rw [hbact]; exact hact')
      · exfalso
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have e2 := Result.ok_injective hcf
        subst e2
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok, bind_tc_ok] at h
        have e := Result.ok_injective h
        have e1 := (Prod.mk.inj e).1
        simp at e1

/-- The balancing writer changes no row other than its dependent row, which is inactive. -/
theorem balance_qm31_other38 (platform : I1.PlatformWord64) (t t1 : Slice aspis_core.field.QM31) (dep : Usize) (a : Act37)
    (hlen : t.val.length = 1024) (ht : ∀ x ∈ t.val, CanonQM31 x)
    (h : balance_qm31_copy_inactive t dep a = ok (core.result.Result.Ok (), t1)) :
    a.val[dep.val]? = some false ∧ ∀ r, r < 1024 → r ≠ dep.val → t1.val[r]! = t.val[r]! := by
  have hc := (canon_cells37 CanonQM31 aspis_core.field.QM31.ZERO qm31_zero_canon t.val hlen).mp ht
  obtain ⟨hdep, hna, -⟩ := balance_qm31_ok37 platform t t1 dep a hlen ht h
  obtain ⟨t1', h1, hl1, hc1, hother, hdv⟩ := qbalance_spec37 platform t dep a hlen hdep hna hc
  have e1 := Result.ok_injective (h1.symm.trans h)
  simp only [Prod.mk.injEq] at e1
  refine ⟨hna, ?_⟩
  intro r hr hne
  have := hother r hne
  rw [e1.2] at this
  unfold qcell37 at this
  have hl1' : t1.val.length = 1024 := by rw [e1.2] at hl1; exact hl1
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
  simp only [Option.getD_some] at this
  rw [getElem!_pos _ r (by omega), getElem!_pos _ r (by omega)]
  exact this

/-- `sample_mask_h1_padding` returning `Ok`: the padding is zero on every active row. -/
theorem sample_padding_zero38 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (expander : SeedExpander H) (active : Array Bool 1024#usize) (dependent : Usize)
    (out : alloc.vec.Vec aspis_core.field.QM31) (e' : SeedExpander H)
    (h : sample_mask_h1_padding dg expander active dependent = ok (core.result.Result.Ok out, e')) :
    ∀ r, r < 1024 → active.val[r]! = true → out.val[r]! = aspis_core.field.QM31.ZERO := by
  unfold sample_mask_h1_padding at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨r, expander1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with val | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    dsimp only at h
    have hvc := padding_from_37 platform dg active dependent _ expander _ 0#usize rfl (by simp)
      (by intro x hx; simp [alloc.vec.Vec.with_capacity] at hx) _ _ hr
    obtain ⟨hlen0, hcan0⟩ := hvc
    have hz0 := padding_from_zero38 platform dg active dependent _ expander _ 0#usize rfl (by simp)
      (by simp [with_capacity_val37]) (by intro r hr; simp at hr) _ _ hr
    simp only [lift, bind_ok] at h
    obtain ⟨⟨r1, s1⟩, hb, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with u | err1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      have e3 := Result.ok_injective hcf1
      subst e3
      dsimp only at h
      have e := Result.ok_injective h
      have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
      subst e1
      cases u
      have hlen : val.val.length = 1024 := by
        have := hlen0
        simp [with_capacity_val37] at this
        exact this
      obtain ⟨hna, hother⟩ := balance_qm31_other38 platform _ _ _ _ hlen hcan0 hb
      intro r hr hact
      have hne : r ≠ dependent.val := by
        intro hrd
        subst hrd
        have e5 : active.val[dependent.val]! = false := by
          rw [List.getElem!_eq_getElem?_getD, hna]; rfl
        rw [e5] at hact
        exact absurd hact (by simp)
      show (s1.val)[r]! = _
      rw [hother r hr hne]
      exact hz0 r hr hact
    · exfalso
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      have e2 := Result.ok_injective hcf1
      subst e2
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
      have e := Result.ok_injective h
      have e1 := (Prod.mk.inj e).1
      simp at e1
  · exfalso
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok, bind_tc_ok] at h
    have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    simp at e1

#print axioms sample_padding_zero38
end I3
