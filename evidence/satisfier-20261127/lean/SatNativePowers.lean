import CompilerRowCopySummand25
noncomputable section
open scoped BigOperators
namespace PTOP.Satisfier.NativePole
open I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open I2 Aeneas.Std.WP
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

/-- Bounded source arithmetic needs only the core lower bound on pointer width. -/
theorem wrap_add_bounded (a b : Usize) (h : a.val+b.val < 65536) :
    (Usize.wrapping_add a b).val = a.val+b.val := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have hp := Nat.pow_le_pow_right (n:=2) (by omega) System.Platform.le_numBits
  simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
  omega

/-- The pattern power table of the emitted terminal is `lambda^(k+1)` (discharges `hpow`). -/
theorem pattern_power_table (lambda : aspis_core.field.QM31)
    (hl : CanonQM31 lambda) :
    ∀ k, k < 16 → absQM31 (patternPowerTable lambda)[k]! = (absQM31 lambda)^(k+1) := by
  have total : aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0 lambda
      (Array.repeat 16#usize aspis_core.field.QM31.ZERO) lambda 0#usize ⦃ r =>
        ∀ j, j < 16 → absQM31 r.1[j]! = (absQM31 lambda)^(j+1) ⦄ := by
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0
    apply loop.spec_decr_nat (fun s => 16 - s.2.2.val)
      (fun s => s.2.2.val ≤ 16 ∧ CanonQM31 s.2.1 ∧ absQM31 s.2.1 = (absQM31 lambda)^(s.2.2.val+1) ∧
        ∀ j, j < s.2.2.val → absQM31 s.1[j]! = (absQM31 lambda)^(j+1))
    · rintro ⟨a,p,limb⟩ ⟨hle,hpc,hpe,hj⟩
      dsimp only at hle hpc hpe hj ⊢
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0.body
      have hw : (aspis_statement.poseidon2.POSEIDON2_WIDTH).val = 16 := by
        simp [aspis_statement.poseidon2.POSEIDON2_WIDTH]
      by_cases hlt : limb < aspis_statement.poseidon2.POSEIDON2_WIDTH
      · have hlimb : limb.val < 16 := by
          have : limb.val < (aspis_statement.poseidon2.POSEIDON2_WIDTH).val := hlt
          omega
        have hb : limb.val < a.length := by simpa [Array.length] using hlimb
        simp only [hlt,↓reduceIte]
        obtain ⟨a1,hu,_⟩ := spec_return7 _ _ (Array.update_spec a limb p hb)
        rw [hu]
        simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
        obtain ⟨z,hz,cz,ez⟩ := qm31_mul_refines p lambda hpc hl
        rw [hz]
        simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry,lift]
        have step := wrap_add_bounded limb 1#usize (by simp; omega)
        have step' : (Usize.wrapping_add limb 1#usize).val = limb.val+1 := by simpa using step
        simp only [spec_ok]
        refine ⟨⟨by rw [step']; omega,cz,?_,?_⟩,?_⟩
        · rw [ez,hpe,step']
          ring
        · intro j hj'
          rw [step'] at hj'
          have hd := array_update_decode_i3 a a1 limb p (by simpa using hlimb) hu j
          rw [hd]
          by_cases hjl : j = limb.val
          · rw [if_pos hjl,hjl,hpe]
          · rw [if_neg hjl]
            exact hj j (by omega)
        · show 16 - (Usize.wrapping_add limb 1#usize).val < 16 - limb.val
          rw [step']
          omega
      · simp only [hlt,↓reduceIte]
        have hge : 16 ≤ limb.val := by
          have : ¬ limb.val < (aspis_statement.poseidon2.POSEIDON2_WIDTH).val := hlt
          omega
        have : limb.val = 16 := by omega
        simp only [spec_ok]
        intro j hj'
        exact hj j (by omega)
    · exact ⟨by simp,hl,by simp,fun j hj => by simp at hj⟩
  obtain ⟨r,hr,post⟩ := spec_return7 _ _ total
  intro k hk
  unfold patternPowerTable
  rw [successfulValue_eq _ r hr]
  exact post k hk

#print axioms wrap_add_bounded
#print axioms pattern_power_table
end PTOP.Satisfier.NativePole
