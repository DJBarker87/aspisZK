import Site37n
import CompilerRowTermPad31
import CompilerRowHelperSum34b
import CompilerRowOptEq35d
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

theorem qm31_is_zero_zero38 : qm31_is_zero aspis_core.field.QM31.ZERO = ok true := by
  unfold qm31_is_zero
  simp [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, aspis_core.field.QM31.ZERO,
    aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO, lift, bind_tc_eq, bind_ok]

theorem any_masked_step_false38 (masked is_active : Bool) (v : aspis_core.field.QM31) (r : Bool)
    (h : any_active_row_masked_step masked is_active v = ok r) (hm : masked = false)
    (hv : is_active = true → v = aspis_core.field.QM31.ZERO) : r = false := by
  unfold any_active_row_masked_step at h
  cases is_active
  · simp at h
    rw [← h]; exact hm
  · simp only [ite_true] at h
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
    have hv0 := hv rfl
    subst hv0
    rw [qm31_is_zero_zero38] at hb
    have := Result.ok_injective hb
    subst this
    simp only [ite_true] at h
    rw [← Result.ok_injective h]; exact hm

/-- `any_active_row_masked` returns `false` when the padding is zero on every active row (Ok direction). -/
theorem any_masked_false38 (platform : I1.PlatformWord64) (padding : Slice aspis_core.field.QM31)
    (active : Array Bool 1024#usize) (b : Bool)
    (h : any_active_row_masked padding active = ok b)
    (hz : ∀ j, j < 1024 → active.val[j]! = true → padding.val[j]! = aspis_core.field.QM31.ZERO) : b = false := by
  unfold any_active_row_masked any_active_row_masked_loop at h
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  have key := I1.loop_return_invariant
    (fun p => any_active_row_masked_loop.body padding active p.1 p.2)
    (fun p => p.2.val ≤ 1024 ∧ p.1 = false)
    (fun b => b = false)
    (by
      rintro ⟨masked, row⟩ ⟨hle, hinv⟩ r hr
      dsimp only at hle hinv hr
      unfold any_active_row_masked_loop.body at hr
      obtain ⟨i, hi, hr⟩ := I1.bind_returns _ _ _ hr
      have hiz := Result.ok_injective (hi.symm.trans hzr)
      subst hiz
      by_cases hrow : row < i
      · simp only [hrow, ite_true] at hr
        have hr1 : row.val < 1024 := by
          have := hrow; simp [UScalar.lt_equiv, vzr] at this; exact this
        obtain ⟨b, hb, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨q, hq, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨m1, hm, hr⟩ := I1.bind_returns _ _ _ hr
        simp only [lift, bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        have eb := I2.index_read active row b hb
        have eq := slice_index_read26 padding row q hq
        refine ⟨by rw [hw]; simp; omega, ?_⟩
        refine any_masked_step_false38 masked b q m1 hm hinv ?_
        rw [eq]
        intro hb1
        apply hz row.val hr1
        rw [← Array.getElem!_Nat_eq, ← eb]; exact hb1
      · simp only [hrow, ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        exact hinv)
    (false, 0#usize) ⟨by simp, rfl⟩ b h
  exact key

/-- A table balanced over the inactive rows of `active` read back in the form the emitted row-sum loop computes. -/
theorem balq_rows38 (active : Array Bool 1024#usize) (s : Slice aspis_core.field.QM31) (l : List aspis_core.field.QM31)
    (hs : s.val = l) (hb : BalQ37 active l) :
    (∀ r, r < 1024 → CanonQM31 s.val[r]!) ∧
    ∑ r ∈ Finset.range 1024, (if active.val[r]! = true then 0 else absQM31 s.val[r]!) = 0 := by
  obtain ⟨hlen, hcan, hsum⟩ := hb
  have hal : active.val.length = 1024 := by simpa using active.property
  refine ⟨?_, ?_⟩
  · intro r hr
    rw [hs]
    rw [getElem!_pos l r (by omega)]
    exact hcan _ (List.getElem_mem _)
  · refine Eq.trans (Finset.sum_congr rfl ?_) hsum
    intro r hr
    have hr' : r < 1024 := Finset.mem_range.mp hr
    have e1 : active.val[r]? = some active.val[r] := List.getElem?_eq_getElem (by omega)
    have e2 : active.val[r]! = active.val[r] := getElem!_pos _ r (by omega)
    have e3 : (l[r]?).getD aspis_core.field.QM31.ZERO = s.val[r]! := by
      rw [hs, getElem!_pos l r (by omega), List.getElem?_eq_getElem (by omega)]
      rfl
    rw [e1, e2, e3]
    cases active.val[r] <;> simp

/-- The emitted inactive-row sum of a balanced canonical table is `ZERO` (Ok direction). -/
theorem inactive_rows_sum_zero38 (platform : I1.PlatformWord64) (active : Array Bool 1024#usize)
    (table : Slice aspis_core.field.QM31) (q : aspis_core.field.QM31)
    (h : inactive_qm31_rows_sum table active = ok q)
    (hc : ∀ r, r < 1024 → CanonQM31 table.val[r]!)
    (hs : ∑ r ∈ Finset.range 1024, (if active.val[r]! = true then 0 else absQM31 table.val[r]!) = 0) :
    q = aspis_core.field.QM31.ZERO := by
  obtain ⟨hcq, hq⟩ := inactive_sum_spec31 platform table active q h hc
  exact qm31_decode_injective _ _ hcq qm31_zero_canon (by rw [hq, hs, absQM31_zero])

/-- `add_qm31_rows` preserves the length of its target (Ok direction). -/
theorem add_rows_len38 (platform : I1.PlatformWord64) (target mask out : Slice aspis_core.field.QM31)
    (h : add_qm31_rows target mask = ok out) : out.val.length = target.val.length := by
  unfold add_qm31_rows add_qm31_rows_loop at h
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  have key := I1.loop_return_invariant
    (fun p => add_qm31_rows_loop.body mask p.1 p.2)
    (fun p => p.2.val ≤ 1024 ∧ p.1.val.length = target.val.length)
    (fun out => out.val.length = target.val.length)
    (by
      rintro ⟨s, row⟩ ⟨hle, hinv⟩ r hr
      dsimp only at hle hinv hr
      unfold add_qm31_rows_loop.body at hr
      obtain ⟨i, hi, hr⟩ := I1.bind_returns _ _ _ hr
      have hiz := Result.ok_injective (hi.symm.trans hzr)
      subst hiz
      by_cases hrow : row < i
      · simp only [hrow, ite_true] at hr
        have hr1 : row.val < 1024 := by
          have := hrow; simp [UScalar.lt_equiv, vzr] at this; exact this
        obtain ⟨q, hq, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨q1, hq1, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨q2, hq2, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨s', hs', hr⟩ := I1.bind_returns _ _ _ hr
        simp only [lift, bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        obtain ⟨hlen, hset⟩ := slice_update_read26 s row q2 s' hs'
        refine ⟨by rw [hw]; simp; omega, ?_⟩
        rw [hset, List.length_set]; exact hinv
      · simp only [hrow, ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        exact hinv)
    (target, 0#usize) ⟨by simp, rfl⟩ out h
  exact key

#print axioms any_masked_false38
#print axioms balq_rows38
#print axioms inactive_rows_sum_zero38
#print axioms add_rows_len38
end I3
