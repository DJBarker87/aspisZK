import AspisPrivacyCertificate63_70ft
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33




/-- The exact stability-worker request, with original endpoints and actual
matched reads. This definition is an open proposition, not a new row. -/
def PublishingExposurePair70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (cell_added : AspisRR.Round150.StableSelection.Cell
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
        x (classMap62 s0 store x u)) u v)
    (e f : (Occurrence33 × Bytes) × State)
    (left_read_added : e ∈ nativeHistory68 s0 store x u)
    (right_read_added : f ∈ nativeHistory68 s0 store x v)
    (site_added : callSite36s e.1.1 = callSite36s f.1.1) ,
    (callSite36s e.1.1).2 ≠ .statement →
      ((match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ e.1.2) ↔
       (match (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ f.1.2))

/-- Exact additional construction needed after output equality: exposure of
the two matched addresses in the COMMON left output. Only publishing branches
are quantified; no extra nonpublishing transport is required. -/
def PublishedExposureTransport70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (cell_added : AspisRR.Round150.StableSelection.Cell
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
        x (classMap62 s0 store x u)) u v)
    (e f : (Occurrence33 × Bytes) × State)
    (left_read_added : e ∈ nativeHistory68 s0 store x u)
    (right_read_added : f ∈ nativeHistory68 s0 store x v)
    (site_added : callSite36s e.1.1 = callSite36s f.1.1) ,
    (callSite36s e.1.1).2 ≠ .statement →
    ∀ (k : Nat) (pub : Publication),
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k pub →
      ∀ o, (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 = some o →
      ((∃ a ∈ outputReads62 o, a.1 = e.1.2) ↔ (∃ a ∈ outputReads62 o, a.1 = f.1.2))

/-- Exact necessity and sufficiency, with the sole output-construction
premise publishing_overlap_added. The common-output membership transport is
not discharged. Nonpublication is discharged internally. -/
theorem publishing_exposure_pair_iff_transport70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (publishing_overlap_added : PublishingOverlap70 s0 store publish0) :
    PublishingExposurePair70 s0 store publish0 ↔ PublishedExposureTransport70 s0 store publish0 := by
  constructor
  · intro pair_added x u v gu gv class_added cell_added e f he hf site_added nonstatement_added k pub published_added o view_added
    have absence_added := pair_added x u v gu gv class_added cell_added e f he hf site_added nonstatement_added
    have output_added := cellOutputGood70 s0 store publish0 publishing_overlap_added x u v gu gv class_added cell_added
    rw [← output_added,view_added] at absence_added
    change (∀ a ∈ outputReads62 o, a.1 ≠ e.1.2) ↔ (∀ a ∈ outputReads62 o, a.1 ≠ f.1.2) at absence_added
    rw [no_output_read_iff70,no_output_read_iff70] at absence_added
    exact not_iff_not.mp absence_added
  · intro transport_added x u v gu gv class_added cell_added e f he hf site_added nonstatement_added
    apply publishing_exposure_pair70 s0 store publish0 publishing_overlap_added x u v gu gv class_added cell_added
      e f he hf site_added _ nonstatement_added
    intro o view_added
    by_cases branch_added : ∃ k pub, (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k pub
    · obtain ⟨k,pub,published_added⟩ := branch_added
      exact transport_added x u v gu gv class_added cell_added e f he hf site_added nonstatement_added k pub published_added o view_added
    · have nonpublished_added : ∀ k pub, (eval (nativeHash68 s0 store x u)
          (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k pub := by
        intro k pub published_added
        apply branch_added
        refine ⟨k,pub,?_⟩
        rw [labelled_guarded_native36s] at published_added
        exact published_added
      rw [native_nonpublished_sim69 s0 store publish0 x u nonpublished_added] at view_added
      have observation_added := Option.some.inj view_added
      rw [← observation_added]
      cases outcome_added : (eval (nativeHash68 s0 store x u)
        (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome <;>
        simp only [nonpublishedView69,outputReads62,List.not_mem_nil,false_and,exists_false,iff_self]

#print axioms publishing_exposure_pair_iff_transport70
end PTOP.AspisPrivacyCertificate62
