import AspisPrivacyCertificate63_69bs

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Every reconstructed parent address excludes root-seed reads, for any
path length and any answers. -/
theorem mask_ne_parent_reads69 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (c : Context) (root : State) (siblings : List State) :
    ∀ level pos current e, e ∈ parentReadsX x tr block base level pos current siblings →
      e.1 ≠ (maskFrame c root).address := by
  induction siblings with
  | nil => simp [parentReadsX]
  | cons sibling rest ih =>
    intro level pos current e member_added
    simp only [parentReadsX,List.mem_cons] at member_added
    rcases member_added with rfl | member_added
    · split <;> exact Ne.symm (mask_ne_parent69 _ _ _ _)
    · exact ih _ _ _ e member_added

theorem mask_ne_path_reads69 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (c : Context) (root : State) (p : TreeOpening8) :
    ∀ e ∈ pathReadsX x tr block base p, e.1 ≠ (maskFrame c root).address := by
  intro e member_added
  simp only [pathReadsX,List.mem_cons] at member_added
  rcases member_added with rfl | member_added
  · exact Ne.symm (mask_ne_leaf69 _ _ _ _ _)
  · exact mask_ne_parent_reads69 x tr block base c root p.siblings _ _ _ e member_added

theorem mask_ne_forest_reads69 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (c : Context) (root : State) (p : Publication) :
    ∀ e ∈ forestReadsX x tr p, e.1 ≠ (maskFrame c root).address := by
  intro e member_added
  simp only [forestReadsX,List.mem_flatMap,queryPathsX,List.mem_append] at member_added
  obtain ⟨q,_,(member_added | member_added) | member_added⟩ := member_added
  · exact mask_ne_path_reads69 x tr _ _ c root _ e member_added
  · exact mask_ne_path_reads69 x tr _ _ c root _ e member_added
  · exact mask_ne_path_reads69 x tr _ _ c root _ e member_added

#print axioms mask_ne_parent_reads69
#print axioms mask_ne_path_reads69
#print axioms mask_ne_forest_reads69
end PTOP.AspisPrivacyCertificate62
