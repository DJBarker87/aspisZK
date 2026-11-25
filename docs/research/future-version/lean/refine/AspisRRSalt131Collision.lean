import AspisRRSalt22Presampling
import AspisRRSalt10Collide
import AspisRRSalt130Alias

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt131
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17
attribute [local instance] Classical.propDecidable

/-- Two distinct campaign derivation inputs receive the same oracle answer. -/
def SaltOutputCollision {n : Nat} (D : R3Data) (t : Fin (8*n) → NZ)
    (H : Bytes → State) : Prop :=
  ∃ i j, derivAddress D t i ≠ derivAddress D t j ∧
    H (derivAddress D t i) = H (derivAddress D t j)

/-- Distinct seeds make the campaign's derivation addresses distinct. -/
theorem derivation_inputs_distinct {n : Nat} (D : R3Data) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) : Function.Injective (derivAddress D t) :=
  (inj_derivAll D t ht).comp (Fintype.equivFin (DerivIndex n)).symm.injective

/-- Under pre-sampling, the event is exactly a collision in the uniform vector. -/
theorem installed_collision_iff {n : Nat} (D : R3Data) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) (v : Fin (Fintype.card (DerivIndex n)) → State)
    (H : Bytes → State) :
    SaltOutputCollision D t (complete (Round102.install (derivAddress D t) v emptyTable) H) ↔
      ¬ Function.Injective v := by
  have hat : ∀ i, complete (Round102.install (derivAddress D t) v emptyTable) H
      (derivAddress D t i) = v i := by
    intro i
    exact complete_cached _ H _ _ (Round102.install_at (derivAddress D t)
      (derivation_inputs_distinct D t ht) v emptyTable i)
  constructor
  · rintro ⟨i, j, hne, heq⟩ hv
    apply hne
    apply congrArg (derivAddress D t)
    apply hv
    simpa only [hat] using heq
  · intro hv
    simp only [Function.Injective, not_forall] at hv
    obtain ⟨i, j, heq, hne⟩ := hv
    refine ⟨i, j, fun e => hne ((derivation_inputs_distinct D t ht) e), ?_⟩
    simpa only [hat] using heq

/-- The installed collision event has the uniform birthday bound. -/
theorem installed_collision_mass {n : Nat} (D : R3Data) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) (H : Bytes → State) :
    mean (fun v : Fin (Fintype.card (DerivIndex n)) → State =>
      if SaltOutputCollision D t (complete (Round102.install (derivAddress D t) v emptyTable) H)
      then (1 : ℚ) else 0) ≤
      ((Fintype.card (DerivIndex n)).choose 2 : ℚ) / (2 : ℚ)^256 := by
  have he : (fun v : Fin (Fintype.card (DerivIndex n)) → State =>
      if SaltOutputCollision D t (complete (Round102.install (derivAddress D t) v emptyTable) H)
      then (1 : ℚ) else 0) =
      (fun v : Fin (Fintype.card (DerivIndex n)) → State =>
        if Function.Injective v then (0 : ℚ) else 1) := by
    funext v
    by_cases hv : Function.Injective v <;> simp [installed_collision_iff D t ht v H, hv]
  rw [he]
  exact RoundSalt10.vf_not_inj _

#print axioms derivation_inputs_distinct
#print axioms installed_collision_iff
#print axioms installed_collision_mass
end AspisRR.RoundSalt131
end
