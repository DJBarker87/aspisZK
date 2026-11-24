import AspisRRSalt17Lazy

/-! Pointwise transport from an installed derivation table to the round 16 oracle. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt18
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundSalt13
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17
attribute [local instance] Classical.propDecidable

def indexedValues {n : Nat} (w : Fin n → Fin 24 → Om1) :
    Fin (Fintype.card (DerivIndex n)) → State :=
  fun i => let x := (Fintype.equivFin (DerivIndex n)).symm i
    w x.1 x.2.1 x.2.2

/-- Installed derivation answers and `ovAll` define the identical complete oracle. -/
theorem installed_eq_ovAll {n : Nat} (D : R3Data) (t : Fin (8 * n) → NZ)
    (ht : Function.Injective t) (H : Bytes → State) (w : Fin n → Fin 24 → Om1) :
    complete (Round102.install (derivAddress D t) (indexedValues w) emptyTable) H =
      ovAll D (tapeOf t) H w := by
  funext a
  by_cases ha : ∃ x : DerivIndex n, derivAll D (tapeOf t) x = a
  · obtain ⟨x, rfl⟩ := ha
    let i := Fintype.equivFin (DerivIndex n) x
    have hi : derivAddress D t i = derivAll D (tapeOf t) x := by
      simp [derivAddress, i]
    rw [← hi]
    have hd : Function.Injective (derivAddress D t) :=
      (inj_derivAll D t ht).comp (Fintype.equivFin (DerivIndex n)).symm.injective
    rw [complete_cached _ H _ _ (Round102.install_at (derivAddress D t) hd
      (indexedValues w) emptyTable i)]
    rw [hi, ovAll_at D (tapeOf t) (inj_derivAll D t ht) H w x]
    simp [indexedValues, i]
  · have ho : ∀ i, derivAddress D t i ≠ a := by
      intro i eq
      exact ha ⟨_, eq⟩
    rw [complete, Round102.install_outside _ _ _ _ ho]
    rw [ovAll_off D (tapeOf t) H w a (fun x => fun hx => ha ⟨x,hx⟩)]
    rfl

#print axioms installed_eq_ovAll
end AspisRR.RoundSalt18
end
