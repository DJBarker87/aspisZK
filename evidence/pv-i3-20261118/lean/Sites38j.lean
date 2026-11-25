import Builder38i
import Apply38d
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_prover.state_only_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000


/-- HELPER SITES 2, 3, 4 of `build_with_helper_mode` on every randomness that reaches them.  Reached state: the helper
builder closure returned `Ok hv` for canonical challenges on a spend input (the pole, where `no_pole` is false, is the
separate `ActivePole` refusal that fires before the builder), the padding array is canonical, zero on the active rows and
sums to zero over the inactive rows (`prefix_facts_38`), and the emitted calls returned `happ` (the padding application),
`hs7` (`Vec::as_slice`, adopted) and `hr9` (the slice-to-array conversion).  Conclusions: (2) the padding application
returned `Ok ()` (its two shape tests, `any_active_row_masked` and the inactive-sum test do not fire); (3) the conversion
returned `Ok a` (the helper length test does not fire); (4) the helper-sum test returns `false` for every returned total
and comparison. -/
theorem helper_sites_38 (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (contents : StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31) (optEq : StdOptionEqQM31)
    (asSlice : StdVecAsSliceQM31Adopted16Nov)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (pub : r0.Public) (compiled : I1.Compilation) (hspend : SpendInputPair28 pub compiled)
    (lam chi : aspis_core.field.QM31) (hlam : CanonQM31 lam) (hchi : CanonQM31 chi)
    (hv : alloc.vec.Vec aspis_core.field.QM31)
    (hcall : (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg ci).call_once
      (compiled, pub) (lam, chi) = ok (core.result.Result.Ok hv))
    (h1p : Array aspis_core.field.QM31 1024#usize) (active : Array Bool 1024#usize)
    (hactc : pool_v1_pair_forest_copy_active_rows = ok (core.result.Result.Ok active))
    (hpc : ∀ r, r < 1024 → CanonQM31 (Array.to_slice h1p).val[r]!)
    (hz : ∀ j, j < 1024 → active.val[j]! = true → (Array.to_slice h1p).val[j]! = aspis_core.field.QM31.ZERO)
    (hps : ∑ r ∈ Finset.range 1024, (if active.val[r]! = true then 0 else absQM31 (Array.to_slice h1p).val[r]!) = 0)
    (s4 : Slice aspis_core.field.QM31) (back : Slice aspis_core.field.QM31 → alloc.vec.Vec aspis_core.field.QM31)
    (hps4 : lift (alloc.vec.Vec.deref_mut hv) = ok (s4, back))
    (s6 : Slice aspis_core.field.QM31) (r7 : core.result.Result Unit StateOnlyMaskBuildError)
    (happ : apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 (Array.to_slice h1p) = ok (r7, s6))
    (s7 : Slice aspis_core.field.QM31)
    (hs7 : alloc.vec.Vec.as_slice alloc.alloc.Global (back s6) = ok s7)
    (r9 : core.result.Result (Array aspis_core.field.QM31 1024#usize) core.array.TryFromSliceError)
    (hr9 : core.array.TryFromSharedArraySlice.try_from 1024#usize s7 = ok r9) :
    r7 = core.result.Result.Ok () ∧
    ∃ a : Array aspis_core.field.QM31 1024#usize, r9 = core.result.Result.Ok a ∧
      ∀ (o : Option aspis_core.field.QM31) (b : Bool),
        aspis_statement.state_only_semantic.state_only_copy_helper_sum (Array.to_slice a) = ok o →
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31) o
          (some aspis_core.field.QM31.ZERO) = ok b → b = false := by
  obtain ⟨hlen, hcan, hsum⟩ := helper_builder_facts38 platform std contents mapRow dg ci pub compiled hspend lam chi hlam hchi hv hcall
  have hps' := Result.ok_injective hps4
  have h4 : s4 = hv.slice := (congrArg Prod.fst hps').symm
  have hback : back = fun s => ({ slice := s } : alloc.vec.Vec aspis_core.field.QM31) := (congrArg Prod.snd hps').symm
  have hs4v : s4.val = hv.val := by rw [h4]; rfl
  have hpl : (Array.to_slice h1p).val.length = 1024 := by simp [Array.to_slice]
  obtain ⟨hr7, hadd, hs6len⟩ := apply_pad_pass38 platform active hactc s4 (Array.to_slice h1p) s6 r7
    (by rw [hs4v]; exact hlen) hpl hz hpc hps happ
  have key := add_rows_sum31 platform s4 (Array.to_slice h1p) s6 hadd
  have hcan4 : ∀ r, r < 1024 → CanonQM31 s4.val[r]! := by
    intro r hr; rw [hs4v]; exact hcan r hr
  have hpad0 : ∑ r ∈ Finset.range 1024, absQM31 (Array.to_slice h1p).val[r]! = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hps
    intro r hr
    by_cases ha : active.val[r]! = true
    · rw [if_pos ha, hz r (Finset.mem_range.mp hr) ha, absQM31_zero]
    · rw [if_neg ha]
  have hs6c : ∀ r, r < 1024 → CanonQM31 s6.val[r]! := fun r hr => (key r hr (hcan4 r hr) (hpc r hr)).1
  have hs6sum : ∑ r ∈ Finset.range 1024, absQM31 s6.val[r]! = 0 := by
    rw [Finset.sum_congr rfl (fun r hr => (key r (Finset.mem_range.mp hr) (hcan4 r (Finset.mem_range.mp hr))
      (hpc r (Finset.mem_range.mp hr))).2), Finset.sum_add_distrib, hpad0, add_zero]
    rw [show (fun r => absQM31 s4.val[r]!) = (fun r => absQM31 hv.val[r]!) by funext r; rw [hs4v]]
    exact hsum
  obtain ⟨s', hs'a, hs'b⟩ := asSlice (back s6)
  have hs7e : s7 = s' := Result.ok_injective (hs7.symm.trans hs'a)
  subst hs7e
  have hs7v : s7.val = s6.val := by rw [hs'b, hback]; rfl
  obtain ⟨a, hra, hav⟩ := try_from_slice_pass38 s7 (by rw [hs7v]; exact hs6len) r9 hr9
  refine ⟨hr7, a, hra, ?_⟩
  intro o b ho hb
  have hasl : (Array.to_slice a).val = s6.val := by rw [← hs7v, ← hav]; simp [Array.to_slice]
  exact helper_sum_pass38 optEq platform (Array.to_slice a) (by rw [hasl]; exact hs6len)
    (by intro r hr; rw [hasl]; exact hs6c r hr) (by rw [hasl]; exact hs6sum) o ho b hb

#print axioms helper_sites_38
end I3
