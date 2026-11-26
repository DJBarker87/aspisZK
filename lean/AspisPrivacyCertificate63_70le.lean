import AspisPrivacyCertificate63_70ld
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Exact RAW-overlap stability-worker exposure goal, only a proposition
here. No canonical-cell replacement and no matched-exposure assumption. -/
def PublishingRawExposurePair70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State),
    Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
    ∀ (e f : (Occurrence33 × Bytes) × State),
      e ∈ nativeHistory68 s0 store x u → f ∈ nativeHistory68 s0 store x v →
      callSite36s e.1.1 = callSite36s f.1.1 → (callSite36s e.1.1).2 ≠ .statement →
      ((match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ e.1.2) ↔
       (match (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ f.1.2))

#check PublishingReplaySiteCensus70
#check PublishingRawExposurePair70
#print axioms native_publishing_opening_inputs70
#print axioms native_publishing_tree_all_path_answers70
#print axioms material_salt_tail70
#print axioms native_material_salt_alignment70
#print axioms native_publishing_salt_answers70
#print axioms folded_event_payload70
#print axioms opening_list_ext70
#print axioms native_stage_material_salt_readers70
#print axioms native_publishing_openings70
#print axioms native_publishing_publication70
#print axioms native_publishing_opening_assembly70
#print axioms native_publishing_precommit_head70
#print axioms successful_prelude_first_binding70
#print axioms native_publishing_binding_head_fresh70
#print axioms native_material_mask_length70
#print axioms native_publishing_binding_head70
#print axioms native_publishing_replay_readers70
#print axioms native_publishing_head_assembly70
#print axioms native_publishing_replay70
#print axioms native_publishing_overlap70
#print axioms native_publishing_same_cell70
#print axioms native_cellOutputGood70
#print axioms native_same_site_address70
#print axioms native_nonstatement_address_iff_site70
end PTOP.AspisPrivacyCertificate62
