import AspisPrivacyCertificate63_70eu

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


/-- A canonical extension cell on domain endpoints has a domain witness
whose original complementary coordinates agree with both endpoints. No
compatibility, selection invariance or stability assumption is required. -/
theorem extension_cell_witness70 {J A : Type} [Fintype J] [DecidableEq J]
    (D : (J → A) → Prop) (sel : (J → A) → Finset J) (u v : J → A)
    (domain_added : D u)
    (cell_added : AspisRR.Round150.StableSelection.Cell (stableExtension65 D sel) u v) :
    ∃ w, D w ∧ (∀ j, j ∉ sel w → u j = w j) ∧ (∀ j, j ∉ sel w → v j = w j) := by
  have witness_added : RestWitness65 D sel u := ⟨u,domain_added,fun _ _ => rfl⟩
  have selection_added : stableExtension65 D sel u = sel witness_added.choose := by
    unfold stableExtension65
    rw [dif_pos witness_added]
  refine ⟨witness_added.choose,witness_added.choose_spec.1,witness_added.choose_spec.2,?_⟩
  intro j unselected_added
  exact (cell_added.2 j (by rwa [selection_added])).trans (witness_added.choose_spec.2 j unselected_added)

/-- Pairwise output equality on overlapping original cylinders suffices
for canonical extension cells, even before inventory stability is supplied.
ADDED output_overlap_added is explicitly the outstanding output condition. -/
theorem extension_cell_output70 {J A O : Type} [Fintype J] [DecidableEq J]
    (D : (J → A) → Prop) (sel : (J → A) → Finset J) (output : (J → A) → O)
    (output_overlap_added : ∀ u v, D u → D v →
      (∀ j, j ∉ sel u → j ∉ sel v → u j = v j) → output u = output v)
    (u v : J → A) (left_added : D u) (right_added : D v)
    (cell_added : AspisRR.Round150.StableSelection.Cell (stableExtension65 D sel) u v) :
    output u = output v := by
  obtain ⟨w,domain_added,left_rest_added,right_rest_added⟩ :=
    extension_cell_witness70 D sel u v left_added cell_added
  have left_output_added := output_overlap_added w u domain_added left_added
    (fun j hw _ => (left_rest_added j hw).symm)
  have right_output_added := output_overlap_added w v domain_added right_added
    (fun j hw _ => (right_rest_added j hw).symm)
  exact left_output_added.symm.trans right_output_added

#print axioms extension_cell_witness70
#print axioms extension_cell_output70
end PTOP.AspisPrivacyCertificate62
