import AspisPrivacyCertificate63_69cw
import AspisPrivacyCertificate63_68be

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35

/-- Unclassified native reads (sampler blocks and squeezes in particular)
are NEVER selected tape producers of the fixed inventory. ADDED facts are
the actual indexed read and its byte-kind test. No Good premise is needed. -/
theorem native_unclassified_unselected69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (unclassified_added : wholeKind35 (kindOf35 s0.publicInput.pubBytes.length a.1.2) = none) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  intro selected_added
  obtain ⟨kind,kind_added⟩ := native_producer_kind69 s0 store x u i a _ read_added
    ((common_tape_selected_iff69 s0 store publish0 x u i).mp selected_added).1
  rw [unclassified_added] at kind_added
  cases kind_added

/-- Complementary-coordinate agreement fixes the physical draw at matched
unclassified native reads. Both nonselection suppliers are discharged.
ADDED facts name the two indexed reads, their kinds and overlap only. -/
theorem native_unclassified_draw69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (i : Fin 28427056) (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (right_read_added : (nativeHistory68 s0 store x v)[i.val]? = some b)
    (left_kind_added : wholeKind35 (kindOf35 s0.publicInput.pubBytes.length a.1.2) = none)
    (right_kind_added : wholeKind35 (kindOf35 s0.publicInput.pubBytes.length b.1.2) = none)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    u (.inl i) = v (.inl i) :=
  overlap_added _ (native_unclassified_unselected69 s0 store publish0 x u i a left_read_added left_kind_added)
    (native_unclassified_unselected69 s0 store publish0 x v i b right_read_added right_kind_added)

#print axioms native_unclassified_unselected69
#print axioms native_unclassified_draw69
end PTOP.AspisPrivacyCertificate62
