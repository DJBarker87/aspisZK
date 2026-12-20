import F2WitnessIdeal

/-! Necessary conditions on auxiliary data for the existing F2 key law. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open HonestCall
open AspisE2E.WitnessHardnessN1
open AspisE2E.F2WitnessIdeal (mass_true)
open HonestCall.Rev2 (mass_congr_support)

/-- Every positive-mass auxiliary event has a positive-weight occurrence
of each key. Zero-weight entries cannot witness this condition. -/
theorem auxEvent_supports_every_key {Ω Aux : Type} (law : Law Ω)
    (key : Ω → Key) (aux : Ω → Aux) (hU : KeyUniformIndep law key aux)
    (E : Aux → Prop) (hE : 0 < law.mass (fun ω => E (aux ω))) (k : Key) :
    ∃ entry ∈ law.weights, 0 < entry.2 ∧ key entry.1 = k ∧ E (aux entry.1) := by
  classical
  by_contra h
  have hz : law.mass (fun ω => key ω = k ∧ E (aux ω)) = 0 := by
    unfold Law.mass
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hv
    split
    · rename_i he
      exact le_antisymm (le_of_not_gt (fun hp => h ⟨entry, hm, hp, he⟩))
        (law.nonnegative entry hm)
    · rfl
  have hp := div_pos hE p8_pos
  rw [← hU k E, hz] at hp
  exact (lt_irrefl 0) hp

/-- Copying enough of a tape into auxiliary data to recover its challenged
key makes uniform independence impossible for the existing law. -/
theorem no_keyUniformIndep_of_recoverable {Ω Aux : Type} (law : Law Ω)
    (key : Ω → Key) (aux : Ω → Aux) (recover : Aux → Key)
    (hRecover : ∀ ω ∈ law.weights.map Prod.fst, recover (aux ω) = key ω) :
    ¬ KeyUniformIndep law key aux := by
  intro hU
  let zeroKey : Key := fun _ => 0
  let oneKey : Key := fun _ => 1
  have hne : oneKey ≠ zeroKey := fun he => one_ne_zero (congrFun he 0)
  have hm : law.mass (fun ω => key ω = zeroKey) = 1 / p8 := by
    have he := hU zeroKey (fun _ => True)
    rw [mass_true] at he
    simpa only [and_true] using he
  have hf : law.mass (fun ω => recover (aux ω) = zeroKey) =
      law.mass (fun ω => key ω = zeroKey) := by
    apply mass_congr_support
    intro ω hω
    rw [hRecover ω hω]
  have hpos : 0 < law.mass (fun ω => recover (aux ω) = zeroKey) := by
    rw [hf, hm]
    exact div_pos one_pos p8_pos
  obtain ⟨entry, hm, _, hk, hrecover⟩ :=
    auxEvent_supports_every_key law key aux hU (fun a => recover a = zeroKey) hpos oneKey
  have hω := hRecover entry.1 (List.mem_map_of_mem hm)
  exact hne (hk.symm.trans (hω.symm.trans hrecover))

#print axioms auxEvent_supports_every_key
#print axioms no_keyUniformIndep_of_recoverable

end AspisE2E.F2Night
