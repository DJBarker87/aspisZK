import AspisPrivacyCertificate63_69lu
import AspisPrivacyCertificate63_69il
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
/-- Exact remaining local exposure factor after ALL original window-use families.
ADDED exposure_added is explicitly OPEN on publishing branches; it is not adopted as a native supplier. -/
theorem native_hidden_use_pair_of_exposure69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
    (exposure_added : ∀ a ∈ nativeHistory68 s0 store x u, ∀ b ∈ nativeHistory68 s0 store x v,
      a.1.1 = b.1.1 → (callSite36s a.1.1).2 ≠ .statement →
      ((match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
        | none => True | some o => ∀ e ∈ outputReads62 o, e.1 ≠ a.1.2) ↔
       (match (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 with
        | none => True | some o => ∀ e ∈ outputReads62 o, e.1 ≠ b.1.2)))
    (i : Fin 28427056)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    ((∃ a ∈ nativeHistory68 s0 store x u,
      hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a.1.2 ∧
      u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length a.1.2 ∧
      siteCoin69 (callSite36s a.1.1).2 = none) ↔
     (∃ b ∈ nativeHistory68 s0 store x v,
      hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) v) b.1.2 ∧
      v (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length b.1.2 ∧
      siteCoin69 (callSite36s b.1.1).2 = none)) := by
  have labels_added := native_history_labels69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added class_added overlap_added
  constructor
  · rintro ⟨a,left_read_added,hidden_added,window_added,free_added⟩
    have member_added : a.1.1 ∈ (nativeHistory68 s0 store x v).map (fun e => e.1.1) := by
      rw [← labels_added]
      exact List.mem_map.mpr ⟨a,left_read_added,rfl⟩
    obtain ⟨b,right_read_added,label_added⟩ := List.mem_map.mp member_added
    have hidden_pair_added := (native_hidden_pair_iff_exposure69 s0 store publish0 x u v guard_added precheck_added
      c2width_added a b left_read_added right_read_added (congrArg callSite36s label_added.symm)).mpr
      (exposure_added a left_read_added b right_read_added label_added.symm)
    have window_pair_added := native_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added.symm free_added i producer_added
    exact ⟨b,right_read_added,hidden_pair_added.mp hidden_added,window_pair_added.mp window_added,
      by rw [label_added]; exact free_added⟩
  · rintro ⟨b,right_read_added,hidden_added,window_added,free_added⟩
    have member_added : b.1.1 ∈ (nativeHistory68 s0 store x u).map (fun e => e.1.1) := by
      rw [labels_added]
      exact List.mem_map.mpr ⟨b,right_read_added,rfl⟩
    obtain ⟨a,left_read_added,label_added⟩ := List.mem_map.mp member_added
    have free_left_added : siteCoin69 (callSite36s a.1.1).2 = none := by rw [label_added]; exact free_added
    have hidden_pair_added := (native_hidden_pair_iff_exposure69 s0 store publish0 x u v guard_added precheck_added
      c2width_added a b left_read_added right_read_added (congrArg callSite36s label_added)).mpr
      (exposure_added a left_read_added b right_read_added label_added)
    have window_pair_added := native_read_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
      label_added free_left_added i producer_added
    exact ⟨a,left_read_added,hidden_pair_added.mpr hidden_added,window_pair_added.mpr window_added,free_left_added⟩
#print axioms native_hidden_use_pair_of_exposure69
end PTOP.AspisPrivacyCertificate62
