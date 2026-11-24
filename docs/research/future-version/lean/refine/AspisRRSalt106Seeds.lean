import AspisRRSalt2Fixture

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt106
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisRR.RoundSalt2

/-- Eight explicit nonzero seeds for one call, encoded by constant bytes 1 through 8. -/
def seeds (i : Fin 8) : NZ :=
  ⟨fun _ => ⟨i.val + 1, by omega⟩, by
    intro h
    have h0 := congrFun h 0
    have hv := congrArg Fin.val h0
    simp [zeroSeed] at hv⟩

/-- The eight attempt seeds of this fixture are pairwise distinct. -/
theorem seeds_injective : Function.Injective seeds := by
  intro i j h
  apply Fin.ext
  have hs := congrArg Subtype.val h
  have h0 := congrFun hs 0
  have hv := congrArg Fin.val h0
  simp only [seeds] at hv
  omega

#print axioms seeds_injective
end AspisRR.RoundSalt106
end
