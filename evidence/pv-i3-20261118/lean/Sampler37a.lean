import Writer37a
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase (M31Exact QM31Exact)
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! cref37 item (1): the mask samplers and the balancing writers, on every seed and every reservation.  Every
statement is of the form "if the emitted function returned `Ok`, then ..."; no statement mentions the later run. -/

/-- One loop increment cannot wrap while the index is below the bound. -/
theorem wrap_succ37 (i n : Usize) (h : i.val < n.val) : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have h4 : n.val < Usize.size := by scalar_tac
  rw [Nat.mod_eq_of_lt (by simp; omega)]
  simp

/-- A table of `M31` entries is balanced over the rows inactive in `a`: length 1024, canonical, and the
inactive rows sum to zero in the exact field. -/
def BalM37 (a : Act37) (l : List aspis_core.field.M31) : Prop :=
  l.length = 1024 ∧ (∀ x ∈ l, CanonM31 x) ∧
  ∑ k ∈ Finset.range 1024, (if a.val[k]? = some false then absM31 ((l[k]?).getD aspis_core.field.M31.ZERO) else 0) = 0

def BalQ37 (a : Act37) (l : List aspis_core.field.QM31) : Prop :=
  l.length = 1024 ∧ (∀ x ∈ l, CanonQM31 x) ∧
  ∑ k ∈ Finset.range 1024, (if a.val[k]? = some false then absQM31 ((l[k]?).getD aspis_core.field.QM31.ZERO) else 0) = 0

theorem canon_cells37 {α : Type} [Inhabited α] (P : α → Prop) (z : α) (hz : P z) (l : List α) (hl : l.length = 1024) :
    (∀ x ∈ l, P x) ↔ ∀ r, r < 1024 → P ((l[r]?).getD z) := by
  constructor
  · intro h r hr
    rw [List.getElem?_eq_getElem (by omega)]
    exact h _ (List.getElem_mem _)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i (by omega)
    rwa [List.getElem?_eq_getElem hi] at this

theorem array_index_false37 {n : Usize} (a : Array Bool n) (dep : Usize) (b : Bool)
    (hb : Array.index_usize a dep = ok b) : dep.val < a.val.length ∧ a.val[dep.val]? = some b := by
  have hbd := I2.array_index_bound24 a dep b hb
  refine ⟨hbd, ?_⟩
  have hr := I2.index_read a dep b hb
  rw [List.getElem?_eq_getElem hbd]
  rw [Array.getElem!_Nat_eq] at hr
  rw [hr]
  simp [getElem!_pos a.val dep.val hbd]

/-- `balance_m31_copy_inactive` returning `Ok`: the dependent index is in range and inactive, and the table is
balanced over the inactive rows. -/
theorem balance_m31_ok37 (platform : I1.PlatformWord64) (t t1 : Slice aspis_core.field.M31) (dep : Usize) (a : Act37)
    (hlen : t.val.length = 1024) (ht : ∀ x ∈ t.val, CanonM31 x)
    (h : balance_m31_copy_inactive t dep a = ok (core.result.Result.Ok (), t1)) :
    dep.val < 1024 ∧ a.val[dep.val]? = some false ∧ BalM37 a t1.val := by
  have hc := (canon_cells37 CanonM31 aspis_core.field.M31.ZERO m31_zero_canon t.val hlen).mp ht
  have key : dep.val < 1024 ∧ a.val[dep.val]? = some false := by
    unfold balance_m31_copy_inactive at h
    obtain ⟨i1, hi1, h⟩ := I1.bind_returns _ _ _ h
    by_cases hne : Slice.len t != i1
    · simp only [hne, ite_true] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      simp at e
    · simp only [hne, ite_false] at h
      obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨h1, h2⟩ := array_index_false37 a dep b hb
      cases b
      · refine ⟨by rw [a.property] at h1; simpa using h1, h2⟩
      · simp only [ite_true] at h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        simp at e
  obtain ⟨hdep, hna⟩ := key
  obtain ⟨t1', h1, hl1, hc1, hother, hdv⟩ := balance_spec37 platform t dep a hlen hdep hna hc
  obtain ⟨t1'', h1', hs⟩ := writer_sum_zero37 platform t dep a hlen hdep hna hc
  have e1 := Result.ok_injective (h1.symm.trans h)
  have e2 := Result.ok_injective (h1'.symm.trans h)
  simp only [Prod.mk.injEq] at e1 e2
  rw [e1.2] at hl1 hc1
  rw [e2.2] at hs
  refine ⟨hdep, hna, hl1, ?_, hs⟩
  exact (canon_cells37 CanonM31 aspis_core.field.M31.ZERO m31_zero_canon t1.val hl1).mpr hc1

theorem balance_qm31_ok37 (platform : I1.PlatformWord64) (t t1 : Slice aspis_core.field.QM31) (dep : Usize) (a : Act37)
    (hlen : t.val.length = 1024) (ht : ∀ x ∈ t.val, CanonQM31 x)
    (h : balance_qm31_copy_inactive t dep a = ok (core.result.Result.Ok (), t1)) :
    dep.val < 1024 ∧ a.val[dep.val]? = some false ∧ BalQ37 a t1.val := by
  have hc := (canon_cells37 CanonQM31 aspis_core.field.QM31.ZERO qm31_zero_canon t.val hlen).mp ht
  have key : dep.val < 1024 ∧ a.val[dep.val]? = some false := by
    unfold balance_qm31_copy_inactive at h
    obtain ⟨i1, hi1, h⟩ := I1.bind_returns _ _ _ h
    by_cases hne : Slice.len t != i1
    · simp only [hne, ite_true] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      simp at e
    · simp only [hne, ite_false] at h
      obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨h1, h2⟩ := array_index_false37 a dep b hb
      cases b
      · refine ⟨by rw [a.property] at h1; simpa using h1, h2⟩
      · simp only [ite_true] at h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        simp at e
  obtain ⟨hdep, hna⟩ := key
  obtain ⟨t1', h1, hl1, hc1, hother, hdv⟩ := qbalance_spec37 platform t dep a hlen hdep hna hc
  obtain ⟨t1'', h1', hs⟩ := qwriter_sum_zero37 platform t dep a hlen hdep hna hc
  have e1 := Result.ok_injective (h1.symm.trans h)
  have e2 := Result.ok_injective (h1'.symm.trans h)
  simp only [Prod.mk.injEq] at e1 e2
  rw [e1.2] at hl1 hc1
  rw [e2.2] at hs
  refine ⟨hdep, hna, hl1, ?_, hs⟩
  exact (canon_cells37 CanonQM31 aspis_core.field.QM31.ZERO qm31_zero_canon t1.val hl1).mpr hc1

/-- `sample_m31_into` returning `Ok`: it pushed exactly `count` canonical entries. -/
theorem sample_m31_into_37 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (expander : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.M31) (count : Usize)
    (hv : ∀ x ∈ values.val, CanonM31 x) (e' : SeedExpander H) (v' : alloc.vec.Vec aspis_core.field.M31)
    (h : sample_m31_into dg expander values count = ok (core.result.Result.Ok (), e', v')) :
    v'.val.length = values.val.length + count.val ∧ ∀ x ∈ v'.val, CanonM31 x := by
  unfold sample_m31_into sample_m31_into_loop at h
  have key := I1.loop_return_invariant
    (fun p => sample_m31_into_loop.body dg count p.1 p.2.1 p.2.2)
    (fun p => p.2.2.val ≤ count.val ∧ p.2.1.val.length = values.val.length + p.2.2.val ∧ ∀ x ∈ p.2.1.val, CanonM31 x)
    (fun out => out.1 = core.result.Result.Ok () →
      out.2.2.val.length = values.val.length + count.val ∧ ∀ x ∈ out.2.2.val, CanonM31 x)
    (by
      rintro ⟨s, vs, idx⟩ ⟨hle, hlen, hcan⟩ r hr
      dsimp only at hle hlen hcan hr
      unfold sample_m31_into_loop.body at hr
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
          have hq := m31_canon33 dg _ _ _ hs1
          have hp := vec_push_read26 _ _ _ hvs1
          have hw := wrap_succ37 idx count hlt'
          refine ⟨by rw [hw]; omega, ?_, ?_⟩
          · show vs1.val.length = _
            rw [hp, hw]; simp [hlen]; omega
          · show ∀ x ∈ vs1.val, CanonM31 x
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
        have hge : count.val ≤ idx.val := by
          have := (UScalar.le_equiv count idx).mp (not_lt.mp hlt)
          exact this
        refine ⟨?_, hcan⟩
        rw [hlen]; omega)
    (expander, values, 0#usize) ⟨by simp, by simp, hv⟩ _ h
  exact key rfl

theorem sample_qm31_into_37 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (expander : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (count : Usize)
    (hv : ∀ x ∈ values.val, CanonQM31 x) (e' : SeedExpander H) (v' : alloc.vec.Vec aspis_core.field.QM31)
    (h : sample_qm31_into dg expander values count = ok (core.result.Result.Ok (), e', v')) :
    v'.val.length = values.val.length + count.val ∧ ∀ x ∈ v'.val, CanonQM31 x := by
  unfold sample_qm31_into sample_qm31_into_loop at h
  have key := I1.loop_return_invariant
    (fun p => sample_qm31_into_loop.body dg count p.1 p.2.1 p.2.2)
    (fun p => p.2.2.val ≤ count.val ∧ p.2.1.val.length = values.val.length + p.2.2.val ∧ ∀ x ∈ p.2.1.val, CanonQM31 x)
    (fun out => out.1 = core.result.Result.Ok () →
      out.2.2.val.length = values.val.length + count.val ∧ ∀ x ∈ out.2.2.val, CanonQM31 x)
    (by
      rintro ⟨s, vs, idx⟩ ⟨hle, hlen, hcan⟩ r hr
      dsimp only at hle hlen hcan hr
      unfold sample_qm31_into_loop.body at hr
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
          have hq := qm31_expander_canon33 dg _ _ _ hs1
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
        have hge : count.val ≤ idx.val := by
          have := (UScalar.le_equiv count idx).mp (not_lt.mp hlt)
          exact this
        refine ⟨?_, hcan⟩
        rw [hlen]; omega)
    (expander, values, 0#usize) ⟨by simp, by simp, hv⟩ _ h
  exact key rfl

#print axioms wrap_succ37
#print axioms balance_m31_ok37
#print axioms balance_qm31_ok37
#print axioms sample_m31_into_37
#print axioms sample_qm31_into_37
end I3
