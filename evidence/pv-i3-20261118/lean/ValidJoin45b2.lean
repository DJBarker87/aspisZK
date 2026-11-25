import ValidJoin45b

noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open I2
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- The registry rational helper is zero outside the emitted active table.
This does not identify the model's accumulated-row helper with this function. -/
theorem registry_rational_off_active45 (platform : I1.PlatformWord64)
    (contents : StdVecReserveContents) (trace : CTrace) (append : U64)
    (lambda : aspis_core.field.QM31) (chi : QM31Exact)
    (R : alloc.vec.Vec CLink)
    (added_registry_success45 : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R))
    (r : Nat) (hr : r < 1024) (hinactive : ¬ Endpoint31 r) :
    regP chi trace append lambda R.val 136 r - regC chi trace append lambda R.val 136 r = 0 := by
  have hP : ∀ j, j < 136 → ∀ l, R.val[j]? = some l → l.producer.row.val ≠ r := by
    intro j hj l hl he
    obtain ⟨s, hs, hp, _⟩ := registry_rows31 platform contents R added_registry_success45 j hj l hl
    exact hinactive ⟨s, hs, Or.inl (by omega)⟩
  have hC : ∀ j, j < 136 → ∀ l, R.val[j]? = some l → l.consumer.row.val ≠ r := by
    intro j hj l hl he
    obtain ⟨s, hs, _, hc⟩ := registry_rows31 platform contents R added_registry_success45 j hj l hl
    exact hinactive ⟨s, hs, Or.inr (by omega)⟩
  unfold regP regC
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  all_goals
    intro j hj
    cases he : R.val[j]? with
    | none => rfl
    | some l =>
      first
        | exact if_neg (hP j (Finset.mem_range.mp hj) l he)
        | exact if_neg (hC j (Finset.mem_range.mp hj) l he)

/-- Both rational helper sums for the registry, at every lambda and chi.
The guard helperClear is unnecessary for this cancellation identity.
ADDED added_paired45 remains explicit; no source/model readback is claimed. -/
theorem registry_rational_sums45 (platform : I1.PlatformWord64)
    (contents : StdVecReserveContents) (c : I1.Compilation)
    (added_paired45 : RegistryPaired c)
    (lambda : aspis_core.field.QM31) (chi : QM31Exact) :
    ∃ R : alloc.vec.Vec CLink,
      build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R) ∧
      let h := fun r =>
        regP chi c.trace c.public_statement.live_snapshot.next_pair_index lambda R.val 136 r -
        regC chi c.trace c.public_statement.live_snapshot.next_pair_index lambda R.val 136 r
      (∑ r ∈ Finset.range 1024, h r) = 0 ∧
      (∑ r ∈ Finset.range 1024,
        if (activeRowMasks[r / 16]!).val.testBit (r % 16) = true then 0 else h r) = 0 := by
  obtain ⟨R, hR, hsum⟩ := registry_rational_balance45 platform contents c added_paired45 lambda chi
  refine ⟨R, hR, hsum, ?_⟩
  apply Finset.sum_eq_zero
  intro r hr
  by_cases ha : (activeRowMasks[r / 16]!).val.testBit (r % 16) = true
  · exact if_pos ha
  · rw [if_neg ha]
    exact registry_rational_off_active45 platform contents c.trace _ lambda chi R hR r
      (Finset.mem_range.mp hr) (fun he => ha ((table_endpoint_iff31 r (Finset.mem_range.mp hr)).mpr he))

/-- CompileReturn32 supplies the I2 enabled-link pairing on a returned
registry. ADDED registry-success is kept visible: contents preservation
constrains successful reserve returns and does not assert allocation success. -/
theorem compile_registry_pairing45 (std : StdRangeInclusiveContains)
    (contents : StdVecReserveContents) (mapRow : StdArrayMapIdentityM31)
    (platform : I1.PlatformWord64) (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) (R : alloc.vec.Vec CLink)
    (added_registry_success45 : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R)) :
    RegistryPaired compiled := by
  have h := i2_target_on_registry_success12 std contents mapRow R added_registry_success45 platform
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, he⟩ := hcompile
    exact h.1 p w ctx s compiled he
  | Withdrawal p =>
    obtain ⟨w, ctx, s, he⟩ := hcompile
    exact h.2 p w ctx s compiled he

#print axioms registry_rational_off_active45
#print axioms registry_rational_sums45
#print axioms compile_registry_pairing45
end I3
