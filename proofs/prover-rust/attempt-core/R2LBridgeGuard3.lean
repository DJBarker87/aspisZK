import R2LBridgeGuard3Minor
import R2LAttemptCGuard3Result

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Named hypothesis binding the dynamic active-row-mask builder
`pool_v1_pair_forest_copy_active_row_masks_v1` to the pinned
`COPY_ACTIVE_ROW_MASKS` table. In Rust, this constant pure function is
asserted equal to the pinned masks; in Lean, the adopted `sort_unstable` and
`dedup` library specs do not supply totality. -/
def DynamicActiveMasksMatchPinned : Prop :=
  aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
    ok (.Ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS)

/-- Complete guard3 emitted result at the code-determined issued record,
under PlatformWord64, canonical alpha, and the named dynamic-mask hypothesis. -/
theorem B_guard3_result {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha)
    (hMasks : DynamicActiveMasksMatchPinned) :
    prover.guard3.round_guard3 alpha = ok (decide
      (PTOP.GuardModel.earlySearch (issuedEarlyRecord payload alpha))) := by
  have hzero_bit : (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS[0]! &&& 1#u16) = 0#u16 := by
    unfold aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
    change (6144#u16 &&& 1#u16) = 0#u16
    decide
  have hzero_inact : PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) 0 := by
    have h0 := (issued_early_inactive payload alpha 0#usize (by change 0 < 1024; omega)).mpr early_native_zero
    exact h0
  have hactive : ∀ (r : Usize) (hr : r.val < 1024),
      ((aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS[(inactiveWord r).val]! &&&
        U16.wrapping_shl 1#u16 (UScalar.ofNatCore (r.val % 16) (by
          change r.val % 16 < 2 ^ 32; have := Nat.mod_lt r.val (by decide : 0 < 16); omega))) = 0#u16) ↔
        PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) ⟨r.val, hr⟩ := by
    intro r hr
    have hi := (issued_early_inactive payload alpha r hr).symm
    have hw : (inactiveWord r).val = r.val / 16 := (inactive_word_spec r).2
    have hb : UScalar.ofNatCore (r.val % 16) (by
        change r.val % 16 < 2 ^ 32; have := Nat.mod_lt r.val (by decide : 0 < 16); omega) =
        guardRowBit r := by
      apply UScalar.eq_of_val_eq; rfl
    simpa only [guardNativeInactive, hw, hb] using hi
  obtain ⟨matOut, hminor⟩ := coverage_minor_bridge platform payload alpha ca
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hactive
  rw [guard3_round_guard3_finite platform alpha, hMasks, bind_ok]
  simp only [hzero_bit, bne_self_eq_false, Bool.false_eq_true, ite_false, hminor, bind_ok]
  dsimp! only
  congr 1
  have heq : PTOP.GuardModel.earlySearch (issuedEarlyRecord payload alpha) ↔
      PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (issuedEarlyRecord payload alpha)) := by
    unfold PTOP.GuardModel.earlySearch
    exact ⟨fun h => h.2, fun h => ⟨hzero_inact, h⟩⟩
  simp only [heq]

/-- Named bridge B_guard3 in the completeness model's exact earlySearch vocabulary. -/
theorem B_guard3 {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha)
    (hMasks : DynamicActiveMasksMatchPinned) :
    prover.guard3.round_guard3 alpha = ok true ↔
      PTOP.GuardModel.earlySearch (issuedEarlyRecord payload alpha) := by
  rw [B_guard3_result platform payload alpha ca hMasks]
  simp only [Result.ok.injEq, decide_eq_true_eq]

theorem B_guard3_false {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha)
    (hMasks : DynamicActiveMasksMatchPinned) :
    prover.guard3.round_guard3 alpha = ok false ↔
      ¬ PTOP.GuardModel.earlySearch (issuedEarlyRecord payload alpha) := by
  rw [B_guard3_result platform payload alpha ca hMasks]
  simp only [Result.ok.injEq, decide_eq_false_iff_not]

#print axioms B_guard3_result
#print axioms B_guard3
#print axioms B_guard3_false
end PTOP.R2L.C
end
