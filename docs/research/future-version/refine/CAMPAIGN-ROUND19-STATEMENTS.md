# Round 19 full statements and axioms

Final successful compiler stdout, verbatim. All parameters are data; there are no propositional premises. No complete emitted verifier or modelRun counterexample theorem is claimed.

```text
AspisCampaign.RejectedClaimsWitness.selected_position : ∀ (j : Fin 22),
  AspisR1.OraclePortStoredDecisionDraftC4.selectedPosition AspisRefine.secondSiblingQueries 2 (↑j / 4) =
    Option.some ↑(AspisCampaign.RejectedClaimsWitness.first j)
'AspisCampaign.RejectedClaimsWitness.selected_position' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisCampaign.RejectedClaimsWitness.first_ne_one : ∀ (j : Fin 22), AspisCampaign.RejectedClaimsWitness.first j ≠ 1
'AspisCampaign.RejectedClaimsWitness.first_ne_one' depends on axioms: [propext, Quot.sound]
AspisCampaign.RejectedClaimsWitness.recovered_zero : ∀ (j : Fin 22) (slot : Fin 4),
  AspisCampaign.RejectedClaimsWitness.payload (AspisCampaign.RejectedClaimsWitness.first j) slot = 0
'AspisCampaign.RejectedClaimsWitness.recovered_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisCampaign.RejectedClaimsWitness.selected_zero : ∀ (j : Fin 22),
  AspisCampaign.RejectedClaimsWitness.payload j ⟨↑j % 4, ⋯⟩ = 0
'AspisCampaign.RejectedClaimsWitness.selected_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisCampaign.RejectedClaimsWitness.occurrence_sum : ∑ j,
    AspisRefine.finalCubic 0 (AspisRefine.finalSharedChannels 0 0 0 (AspisCampaign.RejectedClaimsWitness.payload j)) =
  1 / 4
'AspisCampaign.RejectedClaimsWitness.occurrence_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisCampaign.RejectedClaimsWitness.recovered_sum : ∑ j,
    AspisRefine.finalCubic 0
      (AspisRefine.finalSharedChannels 0 0 0
        (AspisCampaign.RejectedClaimsWitness.payload (AspisCampaign.RejectedClaimsWitness.first j))) =
  0
'AspisCampaign.RejectedClaimsWitness.recovered_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisCampaign.RejectedClaimsWitness.recovered_dot : ∀ (alpha rho : AspisCampaign.RejectedClaimsWitness.E)
  (ix iy iz : Fin 22 → AspisCampaign.RejectedClaimsWitness.E),
  ∑ j,
      rho ^ ↑j *
        AspisRefine.finalCubic alpha
          (AspisRefine.finalSharedChannels (ix j) (iy j) (iz j)
            (AspisCampaign.RejectedClaimsWitness.payload (AspisCampaign.RejectedClaimsWitness.first j))) =
    0
'AspisCampaign.RejectedClaimsWitness.recovered_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
```
