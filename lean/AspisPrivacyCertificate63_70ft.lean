import AspisPrivacyCertificate63_70fr
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33



/-- Absence at an address is exactly the negation of membership exposure. -/
theorem no_output_read_iff70 {A V : Type} (reads : List (A × V)) (address : A) :
    (∀ a ∈ reads, a.1 ≠ address) ↔ ¬∃ a ∈ reads, a.1 = address := by
  constructor
  · intro absent_added ⟨a,member_added,address_added⟩
    exact absent_added a member_added address_added
  · intro absent_added a member_added address_added
    exact absent_added ⟨a,member_added,address_added⟩

/-- Output equality alone is insufficient for two DIFFERENT queried
addresses. This tiny abstract example is not a native-model counterexample. -/
theorem equal_output_different_exposure70 :
    let reads : List (Nat × Nat) := [(0,0)]
    reads = reads ∧ ¬((∀ a ∈ reads, a.1 ≠ 0) ↔ (∀ a ∈ reads, a.1 ≠ 1)) := by
  simp

/-- Requested exact matched-native-read shape. The original Good/class/cell
and actual-read/site hypotheses are retained. ADDED matched_exposure_added is
precisely the unresolved membership transport IN THE COMMON OUTPUT. Equal
outputs do not discharge it; no literal address equality is assumed. -/
theorem publishing_exposure_pair70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (publishing_overlap_added : PublishingOverlap70 s0 store publish0)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (cell_added : AspisRR.Round150.StableSelection.Cell
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
        x (classMap62 s0 store x u)) u v)
    (e f : (Occurrence33 × Bytes) × State)
    (left_read_added : e ∈ nativeHistory68 s0 store x u)
    (right_read_added : f ∈ nativeHistory68 s0 store x v)
    (site_added : callSite36s e.1.1 = callSite36s f.1.1)
    (matched_exposure_added : ∀ o,
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 = some o →
      ((∃ a ∈ outputReads62 o, a.1 = e.1.2) ↔ (∃ a ∈ outputReads62 o, a.1 = f.1.2))) :
    (callSite36s e.1.1).2 ≠ .statement →
      ((match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ e.1.2) ↔
       (match (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ f.1.2)) := by
  have output_added := cellOutputGood70 s0 store publish0 publishing_overlap_added
    x u v left_good_added right_good_added class_added cell_added
  intro nonstatement_added
  rw [← output_added]
  cases view_added : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
  | none => trivial
  | some o =>
    change (∀ a ∈ outputReads62 o, a.1 ≠ e.1.2) ↔ (∀ a ∈ outputReads62 o, a.1 ≠ f.1.2)
    rw [no_output_read_iff70,no_output_read_iff70]
    exact not_congr (matched_exposure_added o view_added)

#print axioms no_output_read_iff70
#print axioms equal_output_different_exposure70
#print axioms publishing_exposure_pair70
end PTOP.AspisPrivacyCertificate62
