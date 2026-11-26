import AspisPrivacyCertificate63_69ci

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- On the distinct-key set, an entropy-successful attempt's precommit is
absent from output unless that SAME attempt publishes. ADDED facts name
public validity, distinctness, entropy and that native index condition.
Other attempts may publish; no run is evaluated concretely. -/
theorem other_precommit_absent_output69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (sec : Secrets) (guard_added : sourcePublicCheck s0.publicInput = true)
    (distinct_added : NonceDistinct65 (jointCoins62 u))
    (entropy_added : getSecrets ((withCoins50 s0 (jointCoins62 u)).data k.val).coins
      ((withCoins50 s0 (jointCoins62 u)).data k.val).available = .ok sec)
    (notpublished_added : ∀ p, (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k.val p) :
    match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
    | none => True
    | some o => ∀ e ∈ outputReads62 o, e.1 ≠
      (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant
        (answer (nativeHash68 s0 store x u) (.statement s0.publicInput.pubBytes)) sec.nonce).address := by
  rw [sim_native_emission69]
  dsimp only
  cases outcome_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
    (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome <;>
    simp only [nativeEmitX62,outcome_added]
  case published l p =>
    by_cases range_added : l < CallLawPivot.K
    · rw [dif_pos range_added]
      intro e member_added address_added
      have index_added := native_precommit_replay_index69 s0 store x u k ⟨l,range_added⟩ sec p
        guard_added distinct_added entropy_added outcome_added e member_added address_added
      have val_added := congrArg Fin.val index_added
      change k.val = l at val_added
      rw [← val_added] at outcome_added
      exact notpublished_added p outcome_added
    · rw [dif_neg range_added]
      simp only [outputReads62,List.not_mem_nil,false_implies,implies_true]
  all_goals simp only [outputReads62,List.not_mem_nil,false_implies,implies_true]

#print axioms other_precommit_absent_output69
end PTOP.AspisPrivacyCertificate62
