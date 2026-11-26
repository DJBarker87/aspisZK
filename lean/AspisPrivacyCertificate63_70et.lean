import AspisPrivacyCertificate63_70em

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- All 33 absorb indices: 27 semantic, four opening, scanner and rho. -/
def absorbTranscriptIndices70 : List Nat :=
  (List.range 27).map (fun r => 1+3*r) ++ (List.range 4).map (fun j => 83+3*j) ++ [95,112]

theorem absorbTranscriptIndices_length70 : absorbTranscriptIndices70.length = 33 := by
  simp only [absorbTranscriptIndices70,List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil]

theorem absorbTranscriptIndices_spec70 (i : Nat) : i ∈ absorbTranscriptIndices70 ↔ AbsorbSlot70 i := by
  simp only [absorbTranscriptIndices70,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro member_added
    rcases member_added with (⟨r,bound_added,same_added⟩ | ⟨j,bound_added,same_added⟩) | same_added | same_added
    · exact Or.inl ⟨r,bound_added,same_added.symm⟩
    · exact Or.inr (Or.inl ⟨j,bound_added,same_added.symm⟩)
    · exact Or.inr (Or.inr (Or.inl same_added))
    · exact Or.inr (Or.inr (Or.inr same_added))
  · intro slot_added
    rcases slot_added with ⟨r,bound_added,same_added⟩ | ⟨j,bound_added,same_added⟩ | same_added | same_added
    · exact Or.inl (Or.inl ⟨r,bound_added,same_added.symm⟩)
    · exact Or.inl (Or.inr ⟨j,bound_added,same_added.symm⟩)
    · exact Or.inr (Or.inl same_added)
    · exact Or.inr (Or.inr same_added)

/-- Coordinates still requiring a native supplier after absorb closure:
40 advances and the semantic/opening starts. This definition claims no supplier. -/
def remainingTranscriptIndices70 : List Nat :=
  [0,82] ++ (List.range 27).map (fun r => 3+3*r) ++ [85,88,91,94] ++
    (List.range 8).map (fun j => 97+2*j) ++ [114]

theorem remainingTranscriptIndices_length70 : remainingTranscriptIndices70.length = 42 := by
  simp only [remainingTranscriptIndices70,List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil]

#print axioms absorbTranscriptIndices_length70
#print axioms absorbTranscriptIndices_spec70
#print axioms remainingTranscriptIndices_length70
end PTOP.AspisPrivacyCertificate62
