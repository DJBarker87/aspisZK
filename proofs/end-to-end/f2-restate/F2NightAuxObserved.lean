import F2NightAuxFibre
import E2EUtxoConservationNonVacuity

/-! Tests for deterministic disclosures in the auxiliary input of the
existing uniform-key experiment. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open HonestCall
open AspisE2E.WitnessHardnessN1
open AspisE2E.F2WitnessIdeal (mass_true)
open AspisRR.RealDelivered (mass_mono_support)

/-- A singleton auxiliary fibre that excludes a key cannot carry positive
mass under the release independence condition. -/
theorem no_keyUniformIndep_of_excluded_fibre {Ω Aux : Type} (law : Law Ω)
    (key : Ω → Key) (aux : Ω → Aux) (a : Aux) (k : Key)
    (hpos : 0 < law.mass (fun ω => aux ω = a))
    (hexcl : ∀ entry ∈ law.weights, 0 < entry.2 → aux entry.1 = a → key entry.1 ≠ k) :
    ¬ KeyUniformIndep law key aux := by
  intro hU
  obtain ⟨entry, hm, hp, hk, ha⟩ :=
    auxEvent_supports_every_key law key aux hU (fun b => b = a) hpos k
  exact hexcl entry hm hp ha hk

/-- The same singleton test applies when a salt occurrence and its
challenge nullifier are both readable within the fibre. -/
theorem no_keyUniformIndep_of_nullifier_fibre {Ω Aux : Type} (law : Law Ω)
    (key : Ω → Key) (aux : Ω → Aux) (a : Aux) (k salt nf : Key)
    (hpos : 0 < law.mass (fun ω => aux ω = a))
    (hread : ∀ entry ∈ law.weights, 0 < entry.2 → aux entry.1 = a →
      R0P.nullifierHash (key entry.1) salt = nf)
    (hne : R0P.nullifierHash k salt ≠ nf) :
    ¬ KeyUniformIndep law key aux :=
  no_keyUniformIndep_of_excluded_fibre law key aux a k hpos (by
    intro entry hm hp ha hk
    exact hne (hk ▸ hread entry hm hp ha))

private theorem no_keyUniformIndep_of_readout {Ω Aux Value : Type} (law : Law Ω)
    (key : Ω → Key) (aux : Ω → Aux) (readout : Aux → Value) (f : Key → Value)
    (k₀ k₁ : Key) (hne : f k₀ ≠ f k₁)
    (hread : ∀ ω ∈ law.weights.map Prod.fst, readout (aux ω) = f (key ω)) :
    ¬ KeyUniformIndep law key aux := by
  intro hU
  have hm := hU k₀ (fun _ => True)
  simp only [and_true, mass_true] at hm
  have hle : law.mass (fun ω => key ω = k₀) ≤
      law.mass (fun ω => readout (aux ω) = f k₀) :=
    mass_mono_support law _ _ (fun ω hω hk => (hread ω hω).trans (congrArg f hk))
  have hp := (div_pos one_pos p8_pos).trans_le (hm ▸ hle)
  obtain ⟨entry, he, _, hk, hv⟩ := auxEvent_supports_every_key law key aux hU
    (fun b => readout b = f k₀) hp k₁
  exact hne (hv.symm.trans ((hread entry.1 (List.mem_map_of_mem he)).trans (congrArg f hk)))

open AspisE2E.UtxoConservationNonVacuity
open AspisE2E.Poseidon16 (D8)

/-- The pinned Poseidon2 owner-key map takes at least two different values.
Only the short digest comparison is decided here. -/
theorem ownerKey_readouts_distinct :
    R0P.ownerKey skA_d.toDigest ≠ R0P.ownerKey skB_d.toDigest := by
  change UtxoConservation.ownerKey skA_d.toDigest ≠ UtxoConservation.ownerKey skB_d.toDigest
  rw [ownerKey_skA, ownerKey_skB]
  exact D8.toDigest_ne_of_canon_ne (by decide)

/-- The auxiliary data cannot carry the challenged owner's actual public
key on support. This result uses the concrete owner-key map. -/
theorem no_keyUniformIndep_of_ownerKey_readout {Ω Aux : Type} (law : Law Ω)
    (key : Ω → Key) (aux : Ω → Aux) (readout : Aux → Key)
    (hread : ∀ ω ∈ law.weights.map Prod.fst, readout (aux ω) = R0P.ownerKey (key ω)) :
    ¬ KeyUniformIndep law key aux :=
  no_keyUniformIndep_of_readout law key aux readout R0P.ownerKey
    skA_d.toDigest skB_d.toDigest ownerKey_readouts_distinct hread

#print axioms no_keyUniformIndep_of_excluded_fibre
#print axioms no_keyUniformIndep_of_nullifier_fibre
#print axioms ownerKey_readouts_distinct
#print axioms no_keyUniformIndep_of_ownerKey_readout

end AspisE2E.F2Night
