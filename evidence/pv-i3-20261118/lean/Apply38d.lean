import Local38c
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

/-- The two tests inside `apply_pool_v1_pair_forest_h1_padding_mask_v1` (and its two shape tests) on every randomness that
reaches them: for the constant active-row array `active`, a helper table of length 1024, and a padding table of length 1024,
zero on the active rows, canonical, summing to zero over the inactive rows, the emitted function returning `ok (r7, s6)` has
`r7 = Ok ()`, `add_qm31_rows` returned `s6`, and `s6` has the length 1024. -/
theorem apply_pad_pass38 (platform : I1.PlatformWord64) (active : Array Bool 1024#usize)
    (hact : pool_v1_pair_forest_copy_active_rows = ok (core.result.Result.Ok active))
    (s4 padding s6 : Slice aspis_core.field.QM31) (r7 : core.result.Result Unit StateOnlyMaskBuildError)
    (hs4 : s4.val.length = 1024) (hpl : padding.val.length = 1024)
    (hz : ∀ j, j < 1024 → active.val[j]! = true → padding.val[j]! = aspis_core.field.QM31.ZERO)
    (hpc : ∀ r, r < 1024 → CanonQM31 padding.val[r]!)
    (hps : ∑ r ∈ Finset.range 1024, (if active.val[r]! = true then 0 else absQM31 padding.val[r]!) = 0)
    (h : apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 padding = ok (r7, s6)) :
    r7 = core.result.Result.Ok () ∧ add_qm31_rows s4 padding = ok s6 ∧ s6.val.length = 1024 := by
  unfold apply_pool_v1_pair_forest_h1_padding_mask_v1 at h
  rw [hact] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  unfold apply_h1_padding_mask_for_active at h
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  obtain ⟨i1, hi1, h⟩ := I1.bind_returns _ _ _ h
  have hiz := Result.ok_injective (hi1.symm.trans hzr)
  subst hiz
  have e1 : Slice.len s4 = i1 := UScalar.eq_of_val_eq (by rw [slice_len_val26, vzr]; exact hs4)
  have e2 : Slice.len padding = i1 := UScalar.eq_of_val_eq (by rw [slice_len_val26, vzr]; exact hpl)
  simp only [e1, e2, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  have hb0 := any_masked_false38 platform padding active b hb hz
  subst hb0
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨q, hq, h⟩ := I1.bind_returns _ _ _ h
  have hq0 := inactive_rows_sum_zero38 platform active padding q hq hpc hps
  subst hq0
  obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
  rw [qm31_is_zero_zero38] at hb1
  have hb1' := Result.ok_injective hb1
  subst hb1'
  simp only [ite_true] at h
  obtain ⟨h11, hh11, h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  have e' := Prod.mk.inj e
  obtain ⟨er, es⟩ := e'
  subst er es
  exact ⟨rfl, hh11, by rw [add_rows_len38 platform _ _ _ hh11]; exact hs4⟩

/-- The slice-to-array conversion at the end of the helper table construction passes for a slice of length 1024. -/
theorem try_from_slice_pass38 {T : Type} (s : Slice T) (hs : s.val.length = 1024) (r : core.result.Result (Array T 1024#usize) core.array.TryFromSliceError)
    (h : core.array.TryFromSharedArraySlice.try_from 1024#usize s = ok r) :
    ∃ a : Array T 1024#usize, r = core.result.Result.Ok a ∧ a.val = s.val := by
  unfold core.array.TryFromSharedArraySlice.try_from at h
  split at h
  · rename_i hlen
    have e := Result.ok_injective h
    subst e
    exact ⟨_, rfl, Array.from_val _ _⟩
  · rename_i hlen
    exfalso
    apply hlen
    exact UScalar.eq_of_val_eq (by rw [slice_len_val26]; simpa using hs)

/-- The helper-sum test (`state_only_copy_helper_sum != Some ZERO`) does not fire for a canonical table of length 1024 whose
absolute-value sum is zero, under the adopted `StdOptionEqQM31` row. -/
theorem helper_sum_pass38 (row : StdOptionEqQM31) (platform : I1.PlatformWord64) (h1 : Slice aspis_core.field.QM31)
    (hl : h1.val.length = 1024) (hc : ∀ r, r < 1024 → CanonQM31 h1.val[r]!)
    (hsum : ∑ r ∈ Finset.range 1024, absQM31 h1.val[r]! = 0)
    (o : Option aspis_core.field.QM31)
    (ho : aspis_statement.state_only_semantic.state_only_copy_helper_sum h1 = ok o) (b : Bool)
    (hb : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31) o
      (some aspis_core.field.QM31.ZERO) = ok b) : b = false := by
  refine helper_sum_test_false35 row o ?_ b hb
  apply helper_sum_site34 platform h1 _ hl hsum o ho
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := hc i (by omega)
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  simpa using this

#print axioms apply_pad_pass38
#print axioms try_from_slice_pass38
#print axioms helper_sum_pass38
end I3
