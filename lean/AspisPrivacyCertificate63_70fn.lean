import AspisPrivacyCertificate63_70fm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35


/-- Original arithmetic chains preserve exclusion of nonadvance transcript answers at every
received state and their end state. ADDED first_added is isolated here and
will be supplied by the original semantic rail endpoint. -/
theorem transcript_row_chain_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (nonadvance_added : p.kind ≠ .advance) :
    ∀ (row : Nat) (state : State) (rows : List Row4),
      RowChain35 s.publicInput (sourceHash35 s store cut u sigma) row state rows →
      RowDomain35 s.publicInput (sourceWhole35 s store cut u sigma) rows →
      (sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ≠ state) →
      (∀ z ∈ rows, sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ≠ z.before) ∧
      sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ≠ rowEnd35 state rows := by
  intro row state rows chain
  induction chain with
  | nil row state =>
    intro _ first_added
    exact ⟨by simp,first_added⟩
  | cons row state tag payload tail next ih =>
    intro domain_added first_added
    have head_domain := domain_added _ List.mem_cons_self
    have advance_ne := transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _ head_domain.2
      .advance nonadvance_added.symm
      (advance_shape35 _ _)
    have rest := ih (fun z member => domain_added z (List.mem_cons_of_mem _ member)) advance_ne
    constructor
    · intro z member
      rcases List.mem_cons.mp member with rfl | later
      · exact first_added
      · exact rest.1 z later
    · exact rest.2

#print axioms transcript_row_chain_ne70
end PTOP.AspisPrivacyCertificate62
