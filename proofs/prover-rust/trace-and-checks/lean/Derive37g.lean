import Link37f
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase (M31Exact QM31Exact)
open aspis_prover.state_only_entropy
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! cref37 item (1), the `d` sampler: canonical output of the profile-21 source expander on every seed, the
zero-sum balancing of the zero-factor `d`, and the column counts. -/

theorem p21_m31_canon37 {H : Type} (dg : aspis_core.digest.Digest32 H) (self : Profile21SourceExpander H)
    (c : aspis_core.field.M31) (self' : Profile21SourceExpander H)
    (h : Profile21SourceExpander.m31 dg self = ok (core.result.Result.Ok c, self')) : CanonM31 c := by
  unfold Profile21SourceExpander.m31 Profile21SourceExpander.m31_loop at h
  have key := I1.loop_return_invariant
    (fun p => Profile21SourceExpander.m31_loop.body dg p.1 p.2)
    (fun _ => True)
    (fun out => ∀ c s', out = (core.result.Result.Ok c, s') → CanonM31 c)
    (by
      rintro ⟨it, s⟩ _ y hy
      dsimp only at hy
      unfold Profile21SourceExpander.m31_loop.body at hy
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

theorem p21_qm31_canon37 {H : Type} (dg : aspis_core.digest.Digest32 H) (self : Profile21SourceExpander H)
    (q : aspis_core.field.QM31) (self' : Profile21SourceExpander H)
    (h : Profile21SourceExpander.qm31 dg self = ok (core.result.Result.Ok q, self')) : CanonQM31 q := by
  unfold Profile21SourceExpander.qm31 at h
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
  have k0 := p21_m31_canon37 dg _ _ _ hr
  have k1 := p21_m31_canon37 dg _ _ _ hr1
  have k2 := p21_m31_canon37 dg _ _ _ hr2
  have k3 := p21_m31_canon37 dg _ _ _ hr3
  exact ⟨⟨k0, k1⟩, ⟨k2, k3⟩⟩

theorem sample_source_d_37 {H : Type} (dg : aspis_core.digest.Digest32 H)
    (expander : Profile21SourceExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (count : Usize)
    (hv : ∀ x ∈ values.val, CanonQM31 x) (e' : Profile21SourceExpander H) (v' : alloc.vec.Vec aspis_core.field.QM31)
    (h : sample_source_d dg expander values count = ok (core.result.Result.Ok (), e', v')) :
    v'.val.length = values.val.length + count.val ∧ ∀ x ∈ v'.val, CanonQM31 x := by
  unfold sample_source_d sample_source_d_loop at h
  have key := I1.loop_return_invariant
    (fun p => sample_source_d_loop.body dg count p.1 p.2.1 p.2.2)
    (fun p => p.2.2.val ≤ count.val ∧ p.2.1.val.length = values.val.length + p.2.2.val ∧ ∀ x ∈ p.2.1.val, CanonQM31 x)
    (fun out => out.1 = core.result.Result.Ok () →
      out.2.2.val.length = values.val.length + count.val ∧ ∀ x ∈ out.2.2.val, CanonQM31 x)
    (by
      rintro ⟨s, vs, idx⟩ ⟨hle, hlen, hcan⟩ r hr
      dsimp only at hle hlen hcan hr
      unfold sample_source_d_loop.body at hr
      by_cases hlt : idx < count
      · simp only [hlt, ite_true] at hr
        have hlt' : idx.val < count.val := (UScalar.lt_equiv idx count).mp hlt
        obtain ⟨⟨r1, s1⟩, hs1, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨cf, hcf, hr⟩ := I1.bind_returns _ _ _ hr
        rcases r1 with val | err
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          have e2 := Result.ok_injective hcf
          subst e2
          dsimp only at hr
          obtain ⟨vs1, hvs1, hr⟩ := I1.bind_returns _ _ _ hr
          simp only [lift, bind_ok] at hr
          have e := Result.ok_injective hr
          subst e
          have hq := p21_qm31_canon37 dg _ _ _ hs1
          have hp := vec_push_read26 _ _ _ hvs1
          have hw := wrap_succ37 idx count hlt'
          refine ⟨by rw [hw]; omega, ?_, ?_⟩
          · show vs1.val.length = _
            rw [hp, hw]; simp [hlen]; omega
          · show ∀ x ∈ vs1.val, CanonQM31 x
            rw [hp]
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hcan x hx
            · simp at hx; rw [hx]; exact hq
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          have e2 := Result.ok_injective hcf
          subst e2
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_ok, bind_tc_ok] at hr
          have e := Result.ok_injective hr
          subst e
          intro he
          simp at he
      · simp only [hlt, ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        intro _
        have hge : count.val ≤ idx.val := (UScalar.le_equiv count idx).mp (not_lt.mp hlt)
        refine ⟨?_, hcan⟩
        rw [hlen]; omega)
    (expander, values, 0#usize) ⟨by simp, by simp, hv⟩ _ h
  exact key rfl

/-- The profile-21 `first_inactive_row_or_rows` returns either the row count or an inactive row. -/
theorem first_inactive_37 (platform : I1.PlatformWord64) (active : Array Bool 1024#usize) (dep : Usize)
    (h : first_inactive_row_or_rows active = ok dep) :
    dep.val = 1024 ∨ (dep.val < 1024 ∧ active.val[dep.val]? = some false) := by
  unfold first_inactive_row_or_rows at h
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  obtain ⟨f, hf, h⟩ := I1.bind_returns _ _ _ h
  have hfz := Result.ok_injective (hf.symm.trans hzr)
  subst hfz
  unfold first_inactive_row_or_rows_loop at h
  have key := I1.loop_return_invariant
    (fun p => first_inactive_row_or_rows_loop.body f active p.1 p.2)
    (fun p => p.2.val ≤ 1024 ∧ (p.1.val = 1024 ∨ (p.1.val < 1024 ∧ active.val[p.1.val]? = some false)))
    (fun y => y.val = 1024 ∨ (y.val < 1024 ∧ active.val[y.val]? = some false))
    (by
      rintro ⟨f1, row⟩ ⟨hle, hinv⟩ r hr
      dsimp only at hle hinv hr
      unfold first_inactive_row_or_rows_loop.body at hr
      by_cases hlt : row < f
      · simp only [hlt, ite_true] at hr
        have hrow : row.val < 1024 := by have := (UScalar.lt_equiv row f).mp hlt; omega
        obtain ⟨b, hb, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨f2, hf2, hr⟩ := I1.bind_returns _ _ _ hr
        simp only [lift, bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        obtain ⟨hb1, hb2⟩ := array_index_false37 active row b hb
        have hw := wrap_succ37 row f (by omega)
        refine ⟨by rw [hw]; omega, ?_⟩
        unfold first_inactive_row_step at hf2
        obtain ⟨i, hi, hf2⟩ := I1.bind_returns _ _ _ hf2
        have hiz := Result.ok_injective (hi.symm.trans hzr)
        subst hiz
        by_cases hfe : f1 = i
        · simp only [hfe, ite_true] at hf2
          cases b
          · simp only [Bool.false_eq_true, ite_false] at hf2
            have e2 := Result.ok_injective hf2
            subst e2
            right; exact ⟨hrow, hb2⟩
          · simp only [ite_true] at hf2
            have e2 := Result.ok_injective hf2
            subst e2
            rw [hfe] at hinv
            exact hinv
        · simp only [hfe, ite_false] at hf2
          have e2 := Result.ok_injective hf2
          subst e2
          exact hinv
      · simp only [hlt, ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        exact hinv)
    (f, 0#usize) ⟨by simp, Or.inl vzr⟩ _ h
  exact key

/-- One list cell of the entropy-side sum. -/
def eterm37 (act : Act37) (l : List aspis_core.field.QM31) (dep : Nat) (k : Nat) : QM31Exact :=
  if act.val[k]? = some false ∧ k ≠ dep then absQM31 ((l[k]?).getD aspis_core.field.QM31.ZERO) else 0

theorem esum_37 (platform : I1.PlatformWord64) (values : Slice aspis_core.field.QM31) (active : Act37) (dep : Usize)
    (hlen : values.val.length = 1024) (hc : ∀ x ∈ values.val, CanonQM31 x) :
    ∃ z, inactive_qm31_sum_except values active dep = ok z ∧ CanonQM31 z ∧
      absQM31 z = ∑ k ∈ Finset.range 1024, eterm37 active values.val dep.val k := by
  unfold inactive_qm31_sum_except inactive_qm31_sum_except_loop
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  have hstep : ∀ x : aspis_core.field.QM31 × Usize,
      (x.2.val ≤ 1024 ∧ CanonQM31 x.1 ∧ absQM31 x.1 = ∑ k ∈ Finset.range x.2.val, eterm37 active values.val dep.val k) →
      ∃ r, inactive_qm31_sum_except_loop.body values active dep x.1 x.2 = ok r ∧
        match r with
        | .cont y => (y.2.val ≤ 1024 ∧ CanonQM31 y.1 ∧
            absQM31 y.1 = ∑ k ∈ Finset.range y.2.val, eterm37 active values.val dep.val k) ∧
            1024 - y.2.val < 1024 - x.2.val
        | .done z => CanonQM31 z ∧ absQM31 z = ∑ k ∈ Finset.range 1024, eterm37 active values.val dep.val k := by
    rintro ⟨sum, row⟩ ⟨hle, hcs, hsm⟩
    dsimp only at hle hcs hsm
    unfold inactive_qm31_sum_except_loop.body
    rw [hzr]
    simp only [bind_ok]
    by_cases hlt : row < zr
    · simp only [hlt, ite_true]
      have hrow : row.val < 1024 := by have := (UScalar.lt_equiv row zr).mp hlt; omega
      have hal : row.val < active.val.length := by rw [active.property]; exact hrow
      have hb : Array.index_usize active row = ok (active.val[row.val]!) := array_idx_ok37 active row hal
      have hrl : row.val < values.val.length := by rw [hlen]; exact hrow
      have hx : Slice.index_usize values row = ok (values.val[row.val]!) := by
        unfold Slice.index_usize
        have : values.val[row.val]? = some values.val[row.val] := List.getElem?_eq_getElem hrl
        simp [Slice.getElem?_Usize_eq, this, getElem!_pos values.val row.val hrl]
      have hw := wrap_succ37 row zr (by omega)
      have hcell : CanonQM31 (values.val[row.val]!) := by
        rw [getElem!_pos values.val row.val hrl]; exact hc _ (List.getElem_mem _)
      have hgd : (values.val[row.val]?).getD aspis_core.field.QM31.ZERO = values.val[row.val]! := by
        rw [List.getElem?_eq_getElem hrl, getElem!_pos values.val row.val hrl]; rfl
      have hterm : eterm37 active values.val dep.val row.val =
          (if active.val[row.val]! = false ∧ row.val ≠ dep.val then absQM31 (values.val[row.val]!) else 0) := by
        unfold eterm37
        have : active.val[row.val]? = some (active.val[row.val]!) := by
          rw [List.getElem?_eq_getElem hal, getElem!_pos active.val row.val hal]
        rw [this, hgd]
        simp
      unfold inactive_qm31_sum_except_step
      by_cases hact : active.val[row.val]! = true
      · refine ⟨.cont (sum, Usize.wrapping_add row 1#usize), ?_, ?_⟩
        · simp only [hb, hx, hact, lift, bind_ok, ite_true]
        · refine ⟨⟨by rw [hw]; omega, hcs, ?_⟩, by rw [hw]; omega⟩
          rw [hw, Finset.sum_range_succ, hsm, hterm]
          simp [hact]
      · have hact' : active.val[row.val]! = false := by simpa using hact
        by_cases hd : row = dep
        · subst hd
          refine ⟨.cont (sum, Usize.wrapping_add row 1#usize), ?_, ?_⟩
          · simp only [hb, hx, hact', lift, bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false]
          · refine ⟨⟨by rw [hw]; omega, hcs, ?_⟩, by rw [hw]; omega⟩
            rw [hw, Finset.sum_range_succ, hsm, hterm]
            simp
        · have hdv : row.val ≠ dep.val := fun h => hd (UScalar.eq_of_val_eq h)
          have hbne : (row != dep) = true := by simp [bne, hd]
          obtain ⟨z, hz1, hzc, hzd⟩ := qm31_add_refines sum _ hcs hcell
          refine ⟨.cont (z, Usize.wrapping_add row 1#usize), ?_, ?_⟩
          · simp only [hb, hx, hact', lift, bind_ok, hbne, Bool.false_eq_true, ite_false, ite_true, hz1]
          · refine ⟨⟨by rw [hw]; omega, hzc, ?_⟩, by rw [hw]; omega⟩
            rw [hw, Finset.sum_range_succ, hzd, hsm, hterm]
            simp [hact', hdv]
    · simp only [hlt, ite_false]
      have hge : 1024 ≤ row.val := by have := (UScalar.le_equiv zr row).mp (not_lt.mp hlt); omega
      have hrow : row.val = 1024 := by omega
      refine ⟨.done sum, rfl, hcs, ?_⟩
      rw [hsm, hrow]
  obtain ⟨y, hy, hcy, hay⟩ := I2.loop_ok_inv30
    (fun p => inactive_qm31_sum_except_loop.body values active dep p.1 p.2)
    (fun p => 1024 - p.2.val)
    (fun p => p.2.val ≤ 1024 ∧ CanonQM31 p.1 ∧ absQM31 p.1 = ∑ k ∈ Finset.range p.2.val, eterm37 active values.val dep.val k)
    (fun y => CanonQM31 y ∧ absQM31 y = ∑ k ∈ Finset.range 1024, eterm37 active values.val dep.val k)
    (aspis_core.field.QM31.ZERO, 0#usize)
    ⟨by simp, qm31_zero_canon, by simp [absQM31_zero]⟩
    (by
      intro x hx
      obtain ⟨r, hr, hp⟩ := hstep x hx
      exact ⟨r, hr, by cases r <;> simpa using hp⟩)
  exact ⟨y, hy, hcy, hay⟩

end I3
