import AspisPrivacyCertificate63_70bt

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The exhaustive classification implies a literal parent-byte shape for
any nonroot tree consumer. The C1 semantic-start exception is excluded by
level, without global stability or an output premise. -/
theorem forest_nonroot_consumer_shape70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (domain : Set Bytes) (p : ForestPoint36s H s store domain)
    (nonroot_added : p.level < 18) (b : Bytes) (consumer_added : ForestConsumer70 H s store domain p b) :
    Shape35 s.publicInput.pubBytes.length .parent b := by
  rcases consumer_added with ⟨q,address_added,_,_,level_added,_⟩ | ⟨_,_,_,_,level_added,_⟩
  · have sh := forest_point_shape36s H s store domain q
    have positive_added : q.level ≠ 0 := by omega
    simp only [forestPointKind36s,if_neg positive_added] at sh
    rwa [address_added] at sh
  · omega

#print axioms forest_nonroot_consumer_shape70
end PTOP.AspisPrivacyCertificate62
