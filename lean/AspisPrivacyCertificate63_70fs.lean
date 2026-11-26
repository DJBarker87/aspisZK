import AspisPrivacyCertificate63_70fq
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33



/-- Family assembly. ADDED consumer_exposure_added remains the named
missing reverse-use publicity fact; this does not discharge it. -/
theorem native_starts_unselected_of_exposure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k t : Nat) (family_added : (t = 0 ∨ t = 82))
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k,transcriptCoordinateX t))
    (consumer_exposure_added : RemainingConsumerExposure70 s0 store publish0 x u i) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  apply native_remaining_unselected_of_exposure70 s0 store publish0 x u guard_added c2width_added good_added
    k t _ i a read_added coordinate_added consumer_exposure_added
  simp only [remainingTranscriptIndices70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range]
  rcases family_added with rfl | rfl <;> tauto

#print axioms native_starts_unselected_of_exposure70

/-- Family assembly. ADDED consumer_exposure_added remains the named
missing reverse-use publicity fact; this does not discharge it. -/
theorem native_semantic_advances_unselected_of_exposure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k t : Nat) (family_added : (∃ r < 27, t = 3+3*r))
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k,transcriptCoordinateX t))
    (consumer_exposure_added : RemainingConsumerExposure70 s0 store publish0 x u i) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  apply native_remaining_unselected_of_exposure70 s0 store publish0 x u guard_added c2width_added good_added
    k t _ i a read_added coordinate_added consumer_exposure_added
  simp only [remainingTranscriptIndices70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range]
  obtain ⟨r,bound_added,rfl⟩ := family_added
  have member_added : ∃ a < 27, 3+3*a = 3+3*r := ⟨r,bound_added,rfl⟩
  exact Or.inl (Or.inl (Or.inl (Or.inr member_added)))

#print axioms native_semantic_advances_unselected_of_exposure70

/-- Family assembly. ADDED consumer_exposure_added remains the named
missing reverse-use publicity fact; this does not discharge it. -/
theorem native_opening_advances_unselected_of_exposure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k t : Nat) (family_added : (t = 85 ∨ t = 88 ∨ t = 91 ∨ t = 94))
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k,transcriptCoordinateX t))
    (consumer_exposure_added : RemainingConsumerExposure70 s0 store publish0 x u i) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  apply native_remaining_unselected_of_exposure70 s0 store publish0 x u guard_added c2width_added good_added
    k t _ i a read_added coordinate_added consumer_exposure_added
  simp only [remainingTranscriptIndices70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range]
  rcases family_added with rfl | rfl | rfl | rfl <;> tauto

#print axioms native_opening_advances_unselected_of_exposure70

/-- Family assembly. ADDED consumer_exposure_added remains the named
missing reverse-use publicity fact; this does not discharge it. -/
theorem native_scanner_advances_unselected_of_exposure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k t : Nat) (family_added : ((∃ j < 8, t = 97+2*j) ∨ t = 114))
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k,transcriptCoordinateX t))
    (consumer_exposure_added : RemainingConsumerExposure70 s0 store publish0 x u i) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  apply native_remaining_unselected_of_exposure70 s0 store publish0 x u guard_added c2width_added good_added
    k t _ i a read_added coordinate_added consumer_exposure_added
  simp only [remainingTranscriptIndices70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range]
  rcases family_added with ⟨j,bound_added,rfl⟩ | rfl
  · have member_added : ∃ a < 8, 97+2*a = 97+2*j := ⟨j,bound_added,rfl⟩
    exact Or.inl (Or.inr member_added)
  · tauto

#print axioms native_scanner_advances_unselected_of_exposure70
end PTOP.AspisPrivacyCertificate62
