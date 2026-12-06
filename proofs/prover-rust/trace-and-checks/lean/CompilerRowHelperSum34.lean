import CompilerRowPadCanon33a
import CompilerRowPadActive26
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

theorem trace_rows34 (platform : I1.PlatformWord64) :
    ∃ z, aspis_statement.trace_v4.TRACE_ROWS = ok z ∧ z.val = 1024 := by
  have h := trace_rows26 platform
  unfold aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS at h
  unfold aspis_statement.trace_v4.TRACE_ROWS
  exact h

/-- Readback of the emitted helper-column total (`state_only_copy_helper_sum_loop`): on a canonical table of length
1024 the loop returns the canonical field sum of the entries. -/
theorem helper_sum_loop34 (platform : I1.PlatformWord64) (i : Usize) (hi : i.val = 1024)
    (h1 : Slice aspis_core.field.QM31) (hc : ∀ x ∈ h1.val, CanonQM31 x) (hl : h1.val.length = 1024)
    (q : aspis_core.field.QM31)
    (h : aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop i h1 aspis_core.field.QM31.ZERO 0#usize = ok q) :
    CanonQM31 q ∧ absQM31 q = ∑ r ∈ Finset.range 1024, absQM31 h1.val[r]! := by
  unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop at h
  have key := I1.loop_return_invariant
    (fun p => aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop.body i h1 p.1 p.2)
    (fun p => p.2.val ≤ 1024 ∧ CanonQM31 p.1 ∧ absQM31 p.1 = ∑ r ∈ Finset.range p.2.val, absQM31 h1.val[r]!)
    (fun out => CanonQM31 out ∧ absQM31 out = ∑ r ∈ Finset.range 1024, absQM31 h1.val[r]!)
    (by
      rintro ⟨s, row⟩ ⟨hle, hcs, hes⟩ r hr
      dsimp only at hle hcs hes hr
      unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop.body at hr
      by_cases hrow : row < i
      · simp only [hrow, ite_true] at hr
        have hr1 : row.val < 1024 := by
          have := hrow; simp [UScalar.lt_equiv, hi] at this; exact this
        obtain ⟨q', hq', hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨s1, hs1, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨row1, hrow1, hr⟩ := I1.bind_returns _ _ _ hr
        have e := Result.ok_injective hr
        subst e
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        have hrow1' := Result.ok_injective (by simpa [lift] using hrow1 : ok (row.wrapping_add 1#usize) = ok row1)
        have hqc : CanonQM31 q' := I1.slice_index_preserves _ _ _ _ hc hq'
        have hqv : q' = h1.val[row.val]! := slice_index_read26 h1 row q' hq'
        obtain ⟨z, hz1, cz, ez⟩ := qm31_add_refines s q' hcs hqc
        have : s1 = z := Result.ok_injective (hs1.symm.trans hz1)
        subst this
        subst hrow1'
        have h1v : (1#usize).val = 1 := rfl
        rw [h1v] at hw
        show (row.wrapping_add 1#usize).val ≤ 1024 ∧ CanonQM31 s1 ∧
          absQM31 s1 = ∑ r ∈ Finset.range (row.wrapping_add 1#usize).val, absQM31 h1.val[r]!
        rw [hw]
        refine ⟨by omega, cz, ?_⟩
        rw [ez, hes, hqv, Finset.sum_range_succ]
      · simp only [hrow, ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        have hge : ¬ row.val < 1024 := by
          intro hlt
          apply hrow
          simp [UScalar.lt_equiv, hi]; exact hlt
        have hrv : row.val = 1024 := by omega
        refine ⟨hcs, ?_⟩
        rw [hes, hrv])
    (aspis_core.field.QM31.ZERO, 0#usize) ⟨by simp, qm31_zero_canon, by simp [absQM31_zero]⟩ q h
  exact key

/-- CHECK SITE `helper sum` (the `state_only_copy_helper_sum != Some ZERO` test of `build_with_helper_mode` and the
`h1_total_balanced` test of `prove_masked_with_attempt`), at the site, in REACHED form: on a canonical length-1024 helper
column whose field total is zero, whenever the emitted total returned `o`, `o = Some ZERO`.  (The test itself compares
with `Option::eq` on `QM31`, a std external; the test's boolean outcome needs the Option-equality row and is NOT claimed
here.) -/
theorem helper_sum_site34 (platform : I1.PlatformWord64) (h1 : Slice aspis_core.field.QM31)
    (hc : ∀ x ∈ h1.val, CanonQM31 x) (hl : h1.val.length = 1024)
    (hsum : ∑ r ∈ Finset.range 1024, absQM31 h1.val[r]! = 0)
    (o : Option aspis_core.field.QM31)
    (ho : aspis_statement.state_only_semantic.state_only_copy_helper_sum h1 = ok o) :
    o = some aspis_core.field.QM31.ZERO := by
  obtain ⟨z, hz, vz⟩ := trace_rows34 platform
  unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum at ho
  have hlen : Slice.len h1 = z := by
    apply UScalar.eq_of_val_eq
    rw [vz]
    simpa [Slice.len] using hl
  simp only [hz, bind_tc_eq, bind_ok, hlen, bne_self_eq_false, Bool.false_eq_true, ite_false] at ho
  obtain ⟨sum, hs, ho⟩ := I1.bind_returns _ _ _ ho
  have e := Result.ok_injective ho
  subst e
  obtain ⟨cs, es⟩ := helper_sum_loop34 platform z vz h1 hc hl sum hs
  have : sum = aspis_core.field.QM31.ZERO :=
    qm31_decode_injective sum aspis_core.field.QM31.ZERO cs qm31_zero_canon (by rw [es, hsum, absQM31_zero])
  rw [this]

#print axioms trace_rows34
#print axioms helper_sum_loop34
#print axioms helper_sum_site34
end I3
