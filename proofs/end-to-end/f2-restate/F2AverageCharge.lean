import F2AverageTrigger

/-! A single charge for a win outside the long-prefix event, a collision
and the long prefix. The supplied collision event and total count stay fixed. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall
open AspisE2E.WitnessHardnessN1
open AspisE2E.UtxoConservation (epsP2Coll)
attribute [local irreducible] Finset.univ

theorem campaign_charge {Ω : Type} (L : Law Ω) (W G Z F : Ω → Prop)
    (step : ∀ a ∈ L.weights.map Prod.fst, ¬ Z a → W a → G a ∨ F a)
    (Q P E B U : Nat) (heq : Q = P + 8000 * E + B)
    (hp : P ≤ 2^112) (he : E ≤ 2^20) (hb : B ≤ 2^112) (hu : U ≤ 2^32)
    (hg : L.mass G ≤ epsB4 U Q)
    (hCR : Poseidon2CR4Bound L.mass Q epsP2Coll F)
    (A C : ℚ) (htail : 3/8 * A ≤ C + 3/8 * (1/2^219)) :
    L.mass (fun a => W a ∨ Z a) ≤
      (((Q : ℚ)+1)/2^115 + 3*(Q : ℚ)/2^34)/2^100 +
      excess L Z A + 8/3 * deficit L Z F C := by
  have hf := covered_union L F Z F (fun _ _ h => h)
  have hz : L.mass (fun a => Z a ∧ F a) ≤ L.mass F :=
    AspisRR.RealDelivered.mass_mono_support _ _ _ (fun _ _ h => h.2)
  have ha : L.mass Z - A ≤ excess L Z A := le_max_right _ _
  have hd : C - L.mass (fun a => Z a ∧ F a) ≤ deficit L Z F C := le_max_right _ _
  have hzf : L.mass Z ≤ L.mass (fun a => F a ∨ Z a) :=
    AspisRR.RealDelivered.mass_mono_support _ _ _ (fun _ _ h => Or.inr h)
  have hwf : L.mass (fun a => W a ∨ Z a) ≤ L.mass (fun a => G a ∨ (F a ∨ Z a)) := by
    apply AspisRR.RealDelivered.mass_mono_support
    intro a ha h
    by_cases hz : Z a
    · exact Or.inr (Or.inr hz)
    exact (step a ha hz (h.resolve_right hz)).imp_right Or.inl
  have hc := AspisRR.RealComposition.mass_or_le L G (fun a => F a ∨ Z a)
  have ht : epsB4 U Q + 8/3 * epsP2Coll Q + 1/2^219 ≤
      (((Q : ℚ)+1)/2^115 + 3*(Q : ℚ)/2^34)/2^100 :=
    component_budget Q P E B U heq hp he hb hu
  linarith only [hf,hz,ha,hd,htail,hzf,hwf,hc,ht,hg,hCR.2.2]

#print axioms campaign_charge
end AspisE2E.F2Average
