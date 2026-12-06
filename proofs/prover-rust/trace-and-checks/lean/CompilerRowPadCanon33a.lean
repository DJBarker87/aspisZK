import CompilerRowTermCube31b
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Lean.Order
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- A returned `Ok` of the emitted seed expander's `m31` is a canonical element (candidate below `P`, by the emitted
test in the rejection loop). -/
theorem m31_canon33 {H : Type} (dg : aspis_core.digest.Digest32 H) (self : SeedExpander H)
    (c : aspis_core.field.M31) (self' : SeedExpander H)
    (h : SeedExpander.m31 dg self = ok (core.result.Result.Ok c, self')) : CanonM31 c := by
  unfold SeedExpander.m31 SeedExpander.m31_loop at h
  have key := I1.loop_return_invariant
    (fun p => SeedExpander.m31_loop.body dg p.1 p.2)
    (fun _ => True)
    (fun out => ∀ c s', out = (core.result.Result.Ok c, s') → CanonM31 c)
    (by
      rintro ⟨it, s⟩ _ y hy
      dsimp only at hy
      unfold SeedExpander.m31_loop.body at hy
      obtain ⟨⟨o, it1⟩, ho, hy⟩ := I1.bind_returns _ _ _ hy
      rcases o with _ | _
      · have e := Result.ok_injective hy
        subst e
        intro c' s' e
        simp at e
      · obtain ⟨⟨i, self1⟩, hnw, hy⟩ := I1.bind_returns _ _ _ hy
        simp only [lift, bind_ok] at hy
        have hy' : (if i &&& 2147483647#u32 < aspis_core.field.P then
            ok (ControlFlow.done (core.result.Result.Ok (i &&& 2147483647#u32), self1))
            else ok (ControlFlow.cont (it1, self1))) = ok y := hy
        clear hy
        split at hy'
        · rename_i hlt
          have e := Result.ok_injective hy'
          subst e
          intro c' s' e
          have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
          subst e1
          rw [UScalar.lt_equiv, field_P_val27] at hlt
          show _ < AspisV8R15.ExactTowerBase.P
          have hP : AspisV8R15.ExactTowerBase.P = 2147483647 := rfl
          rw [hP]
          exact hlt
        · have e := Result.ok_injective hy'
          subst e
          trivial)
    (_, self) trivial _ h
  exact key c self' rfl

/-- A returned `Ok` of the emitted `SeedExpander::qm31` is a canonical `QM31`. -/
theorem qm31_expander_canon33 {H : Type} (dg : aspis_core.digest.Digest32 H) (self : SeedExpander H)
    (q : aspis_core.field.QM31) (self' : SeedExpander H)
    (h : SeedExpander.qm31 dg self = ok (core.result.Result.Ok q, self')) : CanonQM31 q := by
  unfold SeedExpander.qm31 at h
  bt2 r hr val
  bt2 r1 hr1 val1
  obtain ⟨c, hc, h⟩ := I1.bind_returns _ _ _ h
  bt2 r2 hr2 val2
  bt2 r3 hr3 val3
  obtain ⟨c1, hc1, h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
  subst e1
  have ec := Result.ok_injective hc
  have ec1 := Result.ok_injective hc1
  subst ec ec1
  have k0 := m31_canon33 dg _ _ _ hr
  have k1 := m31_canon33 dg _ _ _ hr1
  have k2 := m31_canon33 dg _ _ _ hr2
  have k3 := m31_canon33 dg _ _ _ hr3
  exact ⟨⟨k0, k1⟩, ⟨k2, k3⟩⟩

/-- One padding row: zero on an active row and on the dependent row, otherwise a canonical sample. -/
theorem padding_row_canon33 {H : Type} (dg : aspis_core.digest.Digest32 H) (expander : SeedExpander H)
    (row : Usize) (act : Bool) (dependent : Usize) (q : aspis_core.field.QM31) (e' : SeedExpander H)
    (h : sample_mask_h1_padding_row dg expander row act dependent = ok (core.result.Result.Ok q, e')) :
    CanonQM31 q := by
  unfold sample_mask_h1_padding_row at h
  split at h
  · have e := Result.ok_injective h
    have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
    subst e1
    exact qm31_zero_canon
  · split at h
    · exact qm31_expander_canon33 dg _ _ _ h
    · have e := Result.ok_injective h
      have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
      subst e1
      exact qm31_zero_canon

/-- The padding sampling loop (`sample_mask_h1_padding_from`, a `partial_fixpoint`): every pushed value is canonical.
Proved by strong induction on the remaining rows, through the emitted unfolding equation. -/
theorem padding_from_canon33 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (active : Array Bool 1024#usize) (dependent : Usize) :
    ∀ (n : Nat) (expander : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (row : Usize),
      1024 - row.val = n → (∀ x ∈ values.val, CanonQM31 x) →
      ∀ out e', sample_mask_h1_padding_from dg expander values row active dependent
        = ok (core.result.Result.Ok out, e') → ∀ x ∈ out.val, CanonQM31 x := by
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro expander values row hn hv out e' h
    rw [sample_mask_h1_padding_from] at h
    obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
    have hiz := Result.ok_injective (hi.symm.trans hzr)
    subst hiz
    split at h
    · have e := Result.ok_injective h
      have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
      subst e1
      exact hv
    · rename_i hge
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
        have hq := padding_row_canon33 dg _ _ _ _ _ _ hr
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        have h1 : (1#usize).val = 1 := by simp
        exact ih (1024 - (row.wrapping_add 1#usize).val) (by rw [hw, h1]; omega) _ _ _ rfl
          (I1.vec_push_preserves _ _ _ _ hv hq hv1) out e' h
      · exfalso
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have e2 := Result.ok_injective hcf
        subst e2
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok, bind_tc_ok] at h
        have e := Result.ok_injective h
        have e1 := (Prod.mk.inj e).1
        simp at e1

/-- The inactive-row sum excluding the dependent row: canonical, whenever the table entries are. -/
theorem sum_except_canon33 (platform : I1.PlatformWord64) (table : Slice aspis_core.field.QM31)
    (active : Array Bool 1024#usize) (dependent : Usize) (q : aspis_core.field.QM31)
    (hc : ∀ x ∈ table.val, CanonQM31 x)
    (h : inactive_qm31_sum_except table active dependent = ok q) : CanonQM31 q := by
  unfold inactive_qm31_sum_except inactive_qm31_sum_except_loop at h
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  have key := I1.loop_return_invariant
    (fun p => inactive_qm31_sum_except_loop.body table active dependent p.1 p.2)
    (fun p => p.2.val ≤ 1024 ∧ CanonQM31 p.1)
    (fun out => CanonQM31 out)
    (by
      rintro ⟨s, row⟩ ⟨hle, hcs⟩ r hr
      dsimp only at hle hcs hr
      unfold inactive_qm31_sum_except_loop.body at hr
      obtain ⟨i, hi, hr⟩ := I1.bind_returns _ _ _ hr
      have hiz := Result.ok_injective (hi.symm.trans hzr)
      subst hiz
      by_cases hrow : row < i
      · simp only [hrow, ite_true] at hr
        have hr1 : row.val < 1024 := by
          have := hrow; simp [UScalar.lt_equiv, vzr] at this; exact this
        obtain ⟨b, hb, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨s1, hs1, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨row1, hrow1, hr⟩ := I1.bind_returns _ _ _ hr
        have e := Result.ok_injective hr
        subst e
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        have hrow1' := Result.ok_injective (by simpa [lift] using hrow1 : ok (row.wrapping_add 1#usize) = ok row1)
        have hcs1 : CanonQM31 s1 := by
          unfold inactive_qm31_sum_except_step at hs1
          split at hs1
          · have := Result.ok_injective hs1; subst this; exact hcs
          · split at hs1
            · obtain ⟨q', hq', hs1⟩ := I1.bind_returns _ _ _ hs1
              have hqc : CanonQM31 q' := I1.slice_index_preserves _ _ _ _ hc hq'
              obtain ⟨z, hz1, cz, _⟩ := qm31_add_refines s q' hcs hqc
              have : s1 = z := Result.ok_injective (hs1.symm.trans hz1)
              subst this; exact cz
            · have := Result.ok_injective hs1; subst this; exact hcs
        refine ⟨?_, hcs1⟩
        subst hrow1'
        rw [hw]; simp; omega
      · simp only [hrow, ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        exact hcs)
    (aspis_core.field.QM31.ZERO, 0#usize) ⟨by simp, qm31_zero_canon⟩ q h
  exact key

/-- `balance_qm31_copy_inactive` returning `Ok`: every entry of the balanced table is canonical, given canonical input. -/
theorem balance_canon33 (platform : I1.PlatformWord64) (table s1 : Slice aspis_core.field.QM31)
    (dependent : Usize) (active : Array Bool 1024#usize)
    (hc : ∀ x ∈ table.val, CanonQM31 x)
    (h : balance_qm31_copy_inactive table dependent active = ok (core.result.Result.Ok (), s1)) :
    ∀ x ∈ s1.val, CanonQM31 x := by
  unfold balance_qm31_copy_inactive at h
  obtain ⟨i1, hi1, h⟩ := I1.bind_returns _ _ _ h
  split at h
  · have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    cases e1
  · obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
    split at h
    · have e := Result.ok_injective h
      have e1 := (Prod.mk.inj e).1
      cases e1
    · obtain ⟨sum, hsum, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨q, hq, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨table1, ht1, h⟩ := I1.bind_returns _ _ _ h
      have e := Result.ok_injective h
      have e2 := (Prod.mk.inj e).2
      subst e2
      have hsc := sum_except_canon33 platform table active dependent sum hc hsum
      obtain ⟨z, hz1, cz, _⟩ := qm31_sub_refines aspis_core.field.QM31.ZERO sum qm31_zero_canon hsc
      have : q = z := Result.ok_injective (hq.symm.trans hz1)
      subst this
      obtain ⟨_, hset⟩ := slice_update_read26 table dependent q table1 ht1
      intro x hx
      rw [hset] at hx
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · exact hc x hx
      · rw [hx]; exact cz

/-- `sample_mask_h1_padding` returning `Ok`: every entry of the padding vector is canonical (the emitted sampler
draws candidates below `P`, then the balance step writes `0 - sum`, a field subtraction of canonical values). -/
theorem sample_padding_canon33 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (expander : SeedExpander H) (active : Array Bool 1024#usize) (dependent : Usize)
    (out : alloc.vec.Vec aspis_core.field.QM31) (e' : SeedExpander H)
    (h : sample_mask_h1_padding dg expander active dependent = ok (core.result.Result.Ok out, e')) :
    ∀ x ∈ out.val, CanonQM31 x := by
  unfold sample_mask_h1_padding at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨r, expander1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with val | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    dsimp only at h
    have hvc := padding_from_canon33 platform dg active dependent _ expander _ 0#usize rfl
      (by intro x hx; simp [alloc.vec.Vec.with_capacity] at hx) _ _ hr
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
      have hbc := balance_canon33 platform _ _ _ _ hvc hb
      exact hbc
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

#print axioms m31_canon33
#print axioms qm31_expander_canon33
#print axioms padding_from_canon33
#print axioms balance_canon33
#print axioms sample_padding_canon33
end I3
