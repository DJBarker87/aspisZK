import CompilerRowPadCanon33d
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase (M31Exact QM31Exact)
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

abbrev M31v := aspis_core.field.M31
abbrev Q31v := aspis_core.field.QM31
abbrev Act37 := Array Bool 1024#usize

def tcell37 (t : Slice M31v) (r : ℕ) : M31v := (t.val[r]?).getD aspis_core.field.M31.ZERO
def term37 (t : Slice M31v) (a : Act37) (dep : ℕ) (r : ℕ) : M31Exact :=
  if a.val[r]? = some false ∧ r ≠ dep then absM31 (tcell37 t r) else 0
def qcell37 (t : Slice Q31v) (r : ℕ) : Q31v := (t.val[r]?).getD aspis_core.field.QM31.ZERO
def qterm37 (t : Slice Q31v) (a : Act37) (dep : ℕ) (r : ℕ) : QM31Exact :=
  if a.val[r]? = some false ∧ r ≠ dep then absQM31 (qcell37 t r) else 0

theorem step_ex37 (sum : M31v) (b : Bool) (row dep : Usize) (t : Slice M31v) (hs : CanonM31 sum)
    (hr : row.val < t.val.length) (ht : ∀ r, r < t.val.length → CanonM31 (tcell37 t r)) :
    ∃ z, aspis_prover.state_only_hiding.inactive_m31_sum_except_step sum b row dep t = ok z ∧
      CanonM31 z ∧ absM31 z = absM31 sum + (if b = false ∧ row.val ≠ dep.val then absM31 (tcell37 t row.val) else 0) := by
  unfold aspis_prover.state_only_hiding.inactive_m31_sum_except_step
  by_cases hb : b = true
  · subst hb
    exact ⟨sum, by simp, hs, by simp⟩
  · have hb' : b = false := by simpa using hb
    subst hb'
    by_cases hne : row = dep
    · subst hne
      exact ⟨sum, by simp [bne], hs, by simp⟩
    · have hne' : row.val ≠ dep.val := fun h => hne (UScalar.eq_of_val_eq h)
      have hbne : (row != dep) = true := by simp [bne, hne]
      obtain ⟨m, hm, hmv⟩ := I2.spec_return7 _ _ (Slice.index_usize_spec t row hr)
      have hmc : m = tcell37 t row.val := by
        rw [hmv, tcell37, List.getElem?_eq_getElem hr]; rfl
      obtain ⟨z, hz, hzc, hzd⟩ := m31_add_refines sum m hs (hmc ▸ ht _ hr)
      refine ⟨z, ?_, hzc, ?_⟩
      · simp [hbne, hm, hz]
      · rw [hzd, hmc]; simp [hne']

theorem sum_loop37 (w : I1.PlatformWord64) (t : Slice M31v) (a : Act37) (dep : Usize)
    (hlen : t.val.length = 1024) (ht : ∀ r, r < 1024 → CanonM31 (tcell37 t r)) :
    ∀ (m : ℕ) (row : Usize) (sum : M31v), 1024 - row.val = m → row.val ≤ 1024 → CanonM31 sum →
      ∃ z, aspis_prover.state_only_hiding.inactive_m31_sum_except_loop t a dep sum row = ok z ∧
        CanonM31 z ∧ absM31 z = absM31 sum + ∑ k ∈ Finset.Ico row.val 1024, term37 t a dep.val k := by
  obtain ⟨T, hT, hTv⟩ := trace_rows26 w
  intro m
  induction m with
  | zero =>
    intro row sum hm hle hs
    have hrow : row.val = 1024 := by omega
    refine ⟨sum, ?_, hs, by simp [hrow]⟩
    have hd : aspis_prover.state_only_hiding.inactive_m31_sum_except_loop.body t a dep sum row =
        ok (ControlFlow.done sum) := by
      unfold aspis_prover.state_only_hiding.inactive_m31_sum_except_loop.body
      simp [hT]
      intro hh; omega
    unfold aspis_prover.state_only_hiding.inactive_m31_sum_except_loop
    rw [loop]
    simp only [hd, bind_ok]
  | succ m ih =>
    intro row sum hm hle hs
    have hi : row.val < 1024 := by omega
    obtain ⟨b, hb, hbv⟩ := I2.spec_return7 _ _ (Array.index_usize_spec a row (by rw [Array.length]; simpa using hi))
    obtain ⟨z1, hz1, hz1c, hz1d⟩ := step_ex37 sum b row dep t hs (by omega)
      (fun r hr => ht r (by omega))
    have h1 : (1#usize).val = 1 := by simp
    have hw : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
      (I2.wrap_add_small w row 1#usize (by rw [h1]; omega)).trans (by rw [h1])
    obtain ⟨z, hz, hzc, hzd⟩ := ih (Usize.wrapping_add row 1#usize) z1 (by rw [hw]; omega)
      (by rw [hw]; omega) hz1c
    refine ⟨z, ?_, hzc, ?_⟩
    · have hbody : aspis_prover.state_only_hiding.inactive_m31_sum_except_loop.body t a dep sum row =
          ok (ControlFlow.cont (z1, Usize.wrapping_add row 1#usize)) := by
        unfold aspis_prover.state_only_hiding.inactive_m31_sum_except_loop.body
        have hlt2 : row < T := by rw [UScalar.lt_equiv]; omega
        simp only [hT, bind_ok, hlt2, ite_true, hb, hz1, lift]
      unfold aspis_prover.state_only_hiding.inactive_m31_sum_except_loop
      rw [loop]
      simp only [hbody, bind_ok]
      exact hz
    · rw [hzd, hz1d, hw, Finset.sum_eq_sum_Ico_succ_bot (by omega : row.val < 1024)]
      have : term37 t a dep.val row.val = (if b = false ∧ row.val ≠ dep.val then absM31 (tcell37 t row.val) else 0) := by
        unfold term37
        have hbb : a.val[row.val]? = some b := by
          rw [hbv]; exact List.getElem?_eq_getElem (by rw [a.property]; simpa using hi)
        rw [hbb]; simp
      rw [this]; ring


theorem balance_spec37 (w : I1.PlatformWord64) (t : Slice M31v) (dep : Usize) (a : Act37)
    (hlen : t.val.length = 1024) (hdep : dep.val < 1024) (hna : a.val[dep.val]? = some false)
    (ht : ∀ r, r < 1024 → CanonM31 (tcell37 t r)) :
    ∃ t1, aspis_prover.state_only_hiding.balance_m31_copy_inactive t dep a =
        ok (core.result.Result.Ok (), t1) ∧
      t1.val.length = 1024 ∧ (∀ r, r < 1024 → CanonM31 (tcell37 t1 r)) ∧
      (∀ r, r ≠ dep.val → tcell37 t1 r = tcell37 t r) ∧
      absM31 (tcell37 t1 dep.val) = - ∑ k ∈ Finset.range 1024, term37 t a dep.val k := by
  obtain ⟨T, hT, hTv⟩ := trace_rows26 w
  have hlenT : (Slice.len t).val = T.val := by rw [Slice.len_val]; simp [Slice.length]; omega
  have heq : Slice.len t = T := UScalar.eq_of_val_eq hlenT
  have hbd : dep.val < (a.val).length := by rw [a.property]; simpa using hdep
  obtain ⟨b, hb, hbv⟩ := I2.spec_return7 _ _ (Array.index_usize_spec a dep (by rw [Array.length]; simpa using hdep))
  have hbf : b = false := by
    have : a.val[dep.val]? = some b := by
      rw [hbv]; exact List.getElem?_eq_getElem hbd
    rw [hna] at this; exact (Option.some.inj this).symm
  obtain ⟨z, hz, hzc, hzd⟩ := sum_loop37 w t a dep hlen ht 1024 0#usize
    aspis_core.field.M31.ZERO (by simp) (by simp) m31_zero_canon
  obtain ⟨m, hm, hmc, hmd⟩ := m31_sub_refines aspis_core.field.M31.ZERO z
    m31_zero_canon hzc
  obtain ⟨t1, ht1, ht1v⟩ := I2.spec_return7 _ _ (Slice.update_spec t dep m (by show dep.val < t.val.length; omega))
  have hz0 : (0#usize).val = 0 := by simp
  have hcell : ∀ r, tcell37 t1 r = if r = dep.val then m else tcell37 t r := by
    intro r
    rw [ht1v]
    unfold tcell37
    rw [Slice.set_val_eq]
    by_cases h : r = dep.val
    · subst h; simp [List.getElem?_set_self (show dep.val < t.val.length by omega)]
    · simp [List.getElem?_set, h, Ne.symm h]
  refine ⟨t1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold aspis_prover.state_only_hiding.balance_m31_copy_inactive
    simp only [hT, bind_ok, heq, bne_self_eq_false, Bool.false_eq_true, ite_false, hb, hbf]
    unfold aspis_prover.state_only_hiding.inactive_m31_sum_except
    simp only [hz, bind_ok, hm, ht1]
  · rw [ht1v, Slice.set_val_eq]; simp [hlen]
  · intro r hr
    rw [hcell]
    by_cases h : r = dep.val
    · simp [h, hmc]
    · simp [h]; exact ht r hr
  · intro r hr
    rw [hcell]; simp [hr]
  · rw [hcell]
    simp only [if_true]
    rw [hmd, absM31_zero, hzd, absM31_zero, Finset.range_eq_Ico]
    simp [hz0]


/-- (c) The writer's equation: the output sums to zero over the rows inactive in `active`. -/
theorem writer_sum_zero37 (w : I1.PlatformWord64) (t : Slice M31v) (dep : Usize) (a : Act37)
    (hlen : t.val.length = 1024) (hdep : dep.val < 1024) (hna : a.val[dep.val]? = some false)
    (ht : ∀ r, r < 1024 → CanonM31 (tcell37 t r)) :
    ∃ t1, aspis_prover.state_only_hiding.balance_m31_copy_inactive t dep a =
        ok (core.result.Result.Ok (), t1) ∧
      ∑ k ∈ Finset.range 1024, (if a.val[k]? = some false then absM31 (tcell37 t1 k) else 0) = 0 := by
  obtain ⟨t1, h1, -, -, hother, hdv⟩ := balance_spec37 w t dep a hlen hdep hna ht
  refine ⟨t1, h1, ?_⟩
  have hpt : ∀ k ∈ Finset.range 1024,
      (if a.val[k]? = some false then absM31 (tcell37 t1 k) else 0) =
        term37 t a dep.val k + (if k = dep.val then absM31 (tcell37 t1 dep.val) else 0) := by
    intro k _
    by_cases hk : k = dep.val
    · subst hk; simp [term37, hna]
    · simp [term37, hk, hother k hk]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range 1024)]
  simp [hdep, hdv]


theorem qstep_ex37 (sum : Q31v) (b : Bool) (row dep : Usize) (t : Slice Q31v) (hs : CanonQM31 sum)
    (hr : row.val < t.val.length) (ht : ∀ r, r < t.val.length → CanonQM31 (qcell37 t r)) :
    ∃ z, aspis_prover.state_only_hiding.inactive_qm31_sum_except_step sum b row dep t = ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 sum + (if b = false ∧ row.val ≠ dep.val then absQM31 (qcell37 t row.val) else 0) := by
  unfold aspis_prover.state_only_hiding.inactive_qm31_sum_except_step
  by_cases hb : b = true
  · subst hb
    exact ⟨sum, by simp, hs, by simp⟩
  · have hb' : b = false := by simpa using hb
    subst hb'
    by_cases hne : row = dep
    · subst hne
      exact ⟨sum, by simp [bne], hs, by simp⟩
    · have hne' : row.val ≠ dep.val := fun h => hne (UScalar.eq_of_val_eq h)
      have hbne : (row != dep) = true := by simp [bne, hne]
      obtain ⟨m, hm, hmv⟩ := I2.spec_return7 _ _ (Slice.index_usize_spec t row hr)
      have hmc : m = qcell37 t row.val := by
        rw [hmv, qcell37, List.getElem?_eq_getElem hr]; rfl
      obtain ⟨z, hz, hzc, hzd⟩ := qm31_add_refines sum m hs (hmc ▸ ht _ hr)
      refine ⟨z, ?_, hzc, ?_⟩
      · simp [hbne, hm, hz]
      · rw [hzd, hmc]; simp [hne']

theorem qsum_loop37 (w : I1.PlatformWord64) (t : Slice Q31v) (a : Act37) (dep : Usize)
    (hlen : t.val.length = 1024) (ht : ∀ r, r < 1024 → CanonQM31 (qcell37 t r)) :
    ∀ (m : ℕ) (row : Usize) (sum : Q31v), 1024 - row.val = m → row.val ≤ 1024 → CanonQM31 sum →
      ∃ z, aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop t a dep sum row = ok z ∧
        CanonQM31 z ∧ absQM31 z = absQM31 sum + ∑ k ∈ Finset.Ico row.val 1024, qterm37 t a dep.val k := by
  obtain ⟨T, hT, hTv⟩ := trace_rows26 w
  intro m
  induction m with
  | zero =>
    intro row sum hm hle hs
    have hrow : row.val = 1024 := by omega
    refine ⟨sum, ?_, hs, by simp [hrow]⟩
    have hd : aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop.body t a dep sum row =
        ok (ControlFlow.done sum) := by
      unfold aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop.body
      simp [hT]
      intro hh; omega
    unfold aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop
    rw [loop]
    simp only [hd, bind_ok]
  | succ m ih =>
    intro row sum hm hle hs
    have hi : row.val < 1024 := by omega
    obtain ⟨b, hb, hbv⟩ := I2.spec_return7 _ _ (Array.index_usize_spec a row (by rw [Array.length]; simpa using hi))
    obtain ⟨z1, hz1, hz1c, hz1d⟩ := qstep_ex37 sum b row dep t hs (by omega)
      (fun r hr => ht r (by omega))
    have h1 : (1#usize).val = 1 := by simp
    have hw : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
      (I2.wrap_add_small w row 1#usize (by rw [h1]; omega)).trans (by rw [h1])
    obtain ⟨z, hz, hzc, hzd⟩ := ih (Usize.wrapping_add row 1#usize) z1 (by rw [hw]; omega)
      (by rw [hw]; omega) hz1c
    refine ⟨z, ?_, hzc, ?_⟩
    · have hbody : aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop.body t a dep sum row =
          ok (ControlFlow.cont (z1, Usize.wrapping_add row 1#usize)) := by
        unfold aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop.body
        have hlt2 : row < T := by rw [UScalar.lt_equiv]; omega
        simp only [hT, bind_ok, hlt2, ite_true, hb, hz1, lift]
      unfold aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop
      rw [loop]
      simp only [hbody, bind_ok]
      exact hz
    · rw [hzd, hz1d, hw, Finset.sum_eq_sum_Ico_succ_bot (by omega : row.val < 1024)]
      have : qterm37 t a dep.val row.val = (if b = false ∧ row.val ≠ dep.val then absQM31 (qcell37 t row.val) else 0) := by
        unfold qterm37
        have hbb : a.val[row.val]? = some b := by
          rw [hbv]; exact List.getElem?_eq_getElem (by rw [a.property]; simpa using hi)
        rw [hbb]; simp
      rw [this]; ring

theorem qbalance_spec37 (w : I1.PlatformWord64) (t : Slice Q31v) (dep : Usize) (a : Act37)
    (hlen : t.val.length = 1024) (hdep : dep.val < 1024) (hna : a.val[dep.val]? = some false)
    (ht : ∀ r, r < 1024 → CanonQM31 (qcell37 t r)) :
    ∃ t1, aspis_prover.state_only_hiding.balance_qm31_copy_inactive t dep a =
        ok (core.result.Result.Ok (), t1) ∧
      t1.val.length = 1024 ∧ (∀ r, r < 1024 → CanonQM31 (qcell37 t1 r)) ∧
      (∀ r, r ≠ dep.val → qcell37 t1 r = qcell37 t r) ∧
      absQM31 (qcell37 t1 dep.val) = - ∑ k ∈ Finset.range 1024, qterm37 t a dep.val k := by
  obtain ⟨T, hT, hTv⟩ := trace_rows26 w
  have hlenT : (Slice.len t).val = T.val := by rw [Slice.len_val]; simp [Slice.length]; omega
  have heq : Slice.len t = T := UScalar.eq_of_val_eq hlenT
  have hbd : dep.val < (a.val).length := by rw [a.property]; simpa using hdep
  obtain ⟨b, hb, hbv⟩ := I2.spec_return7 _ _ (Array.index_usize_spec a dep (by rw [Array.length]; simpa using hdep))
  have hbf : b = false := by
    have : a.val[dep.val]? = some b := by
      rw [hbv]; exact List.getElem?_eq_getElem hbd
    rw [hna] at this; exact (Option.some.inj this).symm
  obtain ⟨z, hz, hzc, hzd⟩ := qsum_loop37 w t a dep hlen ht 1024 0#usize
    aspis_core.field.QM31.ZERO (by simp) (by simp) qm31_zero_canon
  obtain ⟨m, hm, hmc, hmd⟩ := qm31_sub_refines aspis_core.field.QM31.ZERO z
    qm31_zero_canon hzc
  obtain ⟨t1, ht1, ht1v⟩ := I2.spec_return7 _ _ (Slice.update_spec t dep m (by show dep.val < t.val.length; omega))
  have hz0 : (0#usize).val = 0 := by simp
  have hcell : ∀ r, qcell37 t1 r = if r = dep.val then m else qcell37 t r := by
    intro r
    rw [ht1v]
    unfold qcell37
    rw [Slice.set_val_eq]
    by_cases h : r = dep.val
    · subst h; simp [List.getElem?_set_self (show dep.val < t.val.length by omega)]
    · simp [List.getElem?_set, h, Ne.symm h]
  refine ⟨t1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold aspis_prover.state_only_hiding.balance_qm31_copy_inactive
    simp only [hT, bind_ok, heq, bne_self_eq_false, Bool.false_eq_true, ite_false, hb, hbf]
    unfold aspis_prover.state_only_hiding.inactive_qm31_sum_except
    simp only [hz, bind_ok, hm, ht1]
  · rw [ht1v, Slice.set_val_eq]; simp [hlen]
  · intro r hr
    rw [hcell]
    by_cases h : r = dep.val
    · simp [h, hmc]
    · simp [h]; exact ht r hr
  · intro r hr
    rw [hcell]; simp [hr]
  · rw [hcell]
    simp only [ite_true]
    rw [hmd, absQM31_zero, hzd, absQM31_zero, Finset.range_eq_Ico]
    simp [hz0]

/-- The writer's equation in `QM31Exact`: the output sums to zero over the rows inactive in `active`. -/
theorem qwriter_sum_zero37 (w : I1.PlatformWord64) (t : Slice Q31v) (dep : Usize) (a : Act37)
    (hlen : t.val.length = 1024) (hdep : dep.val < 1024) (hna : a.val[dep.val]? = some false)
    (ht : ∀ r, r < 1024 → CanonQM31 (qcell37 t r)) :
    ∃ t1, aspis_prover.state_only_hiding.balance_qm31_copy_inactive t dep a =
        ok (core.result.Result.Ok (), t1) ∧
      ∑ k ∈ Finset.range 1024, (if a.val[k]? = some false then absQM31 (qcell37 t1 k) else 0) = 0 := by
  obtain ⟨t1, h1, -, -, hother, hdv⟩ := qbalance_spec37 w t dep a hlen hdep hna ht
  refine ⟨t1, h1, ?_⟩
  have hpt : ∀ k ∈ Finset.range 1024,
      (if a.val[k]? = some false then absQM31 (qcell37 t1 k) else 0) =
        qterm37 t a dep.val k + (if k = dep.val then absQM31 (qcell37 t1 dep.val) else 0) := by
    intro k _
    by_cases hk : k = dep.val
    · subst hk; simp [qterm37, hna]
    · simp [qterm37, hk, hother k hk]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range 1024)]
  simp [hdep, hdv]


#print axioms writer_sum_zero37
#print axioms qwriter_sum_zero37
end I3
