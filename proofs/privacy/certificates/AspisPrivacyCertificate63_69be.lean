import AspisPrivacyCertificate63_69bg

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeInstance43P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Exact material-entry criterion for every actual attempt: precisely the
absence of the three environment terminal tags. No Good, distinctness,
class, output or inventory premise is used. -/
theorem attempt_material_iff69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) :
    Nonempty (MaterialEntry35 H (attemptData7 (backbone21 s).data k store) s.publicInput) ↔
      (eval H (attemptCode21 s k store)).2.outcome ≠ .terminal .entropyOS ∧
      (eval H (attemptCode21 s k store)).2.outcome ≠ .terminal .entropyZero ∧
      (eval H (attemptCode21 s k store)).2.outcome ≠ .terminal .reservation := by
  constructor
  · rintro ⟨entry_added⟩
    have environment_added := material_entry_environment69 H _ s.publicInput entry_added
    have exclude_added (tag : Terminal21)
        (kind_added : tag = .entropyOS ∨ tag = .entropyZero ∨ tag = .reservation)
        (outcome_added : (eval H (attemptCode21 s k store)).2.outcome = .terminal tag) : False := by
      have stopped_added := env_exit43 H k store tag kind_added outcome_added
      change environment31 (s.data k).coins (s.data k).available store = none at environment_added
      rw [environment_added] at stopped_added
      cases stopped_added
    exact ⟨exclude_added _ (Or.inl rfl),exclude_added _ (Or.inr (Or.inl rfl)),
      exclude_added _ (Or.inr (Or.inr rfl))⟩
  · intro absent_added
    obtain ⟨sec,entropy_added⟩ := (attempt_entropy_iff69 H s k store).mpr ⟨absent_added.1,absent_added.2.1⟩
    let d := attemptData7 (backbone21 s).data k store
    cases reservation_added : reserve (PTOP.ComposeObligations26P.preludeContext26 H ⟨s.publicInput,d.variant⟩ sec).digest
        sec.nonce d.store with
    | some nextStore => exact ⟨⟨sec,nextStore,entropy_added,reservation_added⟩⟩
    | none =>
      have rejection_added := entropy_reservation_rejected69 H d s.publicInput sec entropy_added reservation_added
      exact False.elim (absent_added.2.2 (attempt_prelude_rejected31 H s k store .reservation rejection_added))

#print axioms attempt_material_iff69
end PTOP.AspisPrivacyCertificate62
