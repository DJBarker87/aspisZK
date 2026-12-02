import AspisPrivacyCertificate63_69lt
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- WINDOW comparison for ACTUAL matched native opening row consumers.
Original point extraction, producer values and eligibility, and source
labels are discharged internally. ADDED actual reads and their matched
label/family tests are local history facts; output exposure remains
separate, so no hidden-use or stability claim is made here. -/
theorem native_read_window_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : a ∈ nativeHistory68 s0 store x u)
    (right_read_added : b ∈ nativeHistory68 s0 store x v)
    (label_added : a.1.1 = b.1.1)
    (free_added : siteCoin69 (callSite36s a.1.1).2 = none)
    (i : Fin 28423216)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length a.1.2) ↔
    (v (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length b.1.2) := by
  have ordinal_added := native_ordinals68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added a left_read_added
  have family_added := native_consumer_family69 a.1.1.2.1 a.1.1.2.2 ordinal_added free_added
  rcases family_added with prelude_added | arithmetic_added | forest_added | semantic_start_added |
    semantic_added | opening_start_added | opening_added | query_added | rho_added
  · exact native_prelude_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added prelude_added free_added i producer_added
  · exact native_arithmetic_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added arithmetic_added i producer_added
  · exact native_forest_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added forest_added i producer_added
  · exact native_semantic_start_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added semantic_start_added i producer_added
  · exact native_semantic_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added semantic_added i producer_added
  · exact native_opening_start_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added opening_start_added i producer_added
  · exact native_opening_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added opening_added i producer_added
  · exact native_query_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added query_added i producer_added
  · exact native_rho_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added rho_added i producer_added
#print axioms native_read_window_pair69
end PTOP.AspisPrivacyCertificate62
