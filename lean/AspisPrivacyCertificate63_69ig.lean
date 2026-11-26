import AspisPrivacyCertificate63_69if
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- COMPLETE actual native prelude consumer/window-use comparison under
ONLY the original Good/class/overlap relation and producer coordinate.
Consumer existence, label matching, producer eligibility and operand
comparison are supplied. This is the prelude restriction of window use;
hidden-output exposure and the other native families remain separate. -/
theorem native_prelude_window_use_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
    (i : Fin 28427056)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (∃ a ∈ nativeHistory68 s0 store x u, PreludeBlock50 a.1.1.2.1 ∧
      siteCoin69 (callSite36s a.1.1).2 = none ∧
      u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length a.1.2) ↔
    (∃ b ∈ nativeHistory68 s0 store x v, PreludeBlock50 b.1.1.2.1 ∧
      siteCoin69 (callSite36s b.1.1).2 = none ∧
      v (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length b.1.2) := by
  have labels_added := native_history_labels69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added class_added overlap_added
  constructor
  · rintro ⟨a,left_read_added,prelude_added,free_added,window_added⟩
    have member_added : a.1.1 ∈ (nativeHistory68 s0 store x v).map (fun e => e.1.1) := by
      rw [← labels_added]
      exact List.mem_map.mpr ⟨a,left_read_added,rfl⟩
    obtain ⟨b,right_read_added,label_added⟩ := List.mem_map.mp member_added
    refine ⟨b,right_read_added,?_,?_,?_⟩
    · rw [label_added]; exact prelude_added
    · rw [label_added]; exact free_added
    · exact (native_prelude_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
        left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
        label_added.symm prelude_added free_added i producer_added).mp window_added
  · rintro ⟨b,right_read_added,prelude_added,free_added,window_added⟩
    have member_added : b.1.1 ∈ (nativeHistory68 s0 store x u).map (fun e => e.1.1) := by
      rw [labels_added]
      exact List.mem_map.mpr ⟨b,right_read_added,rfl⟩
    obtain ⟨a,left_read_added,label_added⟩ := List.mem_map.mp member_added
    have prelude_left_added : PreludeBlock50 a.1.1.2.1 := by rw [label_added]; exact prelude_added
    have free_left_added : siteCoin69 (callSite36s a.1.1).2 = none := by rw [label_added]; exact free_added
    refine ⟨a,left_read_added,prelude_left_added,free_left_added,?_⟩
    exact (native_prelude_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added prelude_left_added free_left_added i producer_added).mpr window_added
#print axioms native_prelude_window_use_pair69
end PTOP.AspisPrivacyCertificate62
