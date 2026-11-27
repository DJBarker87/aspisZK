import AspisPrivacyCertificate63_70dj

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 guarded33

/-- A reached original labelled prelude read has a bounded actual native
index and its literal reader value. Only precheck, reachability and local
prelude membership are ADDED; no cross-run synchronization is assumed. -/
theorem native_prelude_read70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target)
    (a : (Occurrence33 × Bytes) × State)
    (member_added : a ∈ (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (labelledPrelude36s (withCoins50 s0 (jointCoins62 u)) k target)).1) :
    (∃ i : Fin 28427056, (nativeHistory68 s0 store x u)[i.val]? = some a) ∧
      nativeReader62 (nativeHistory68 s0 store x u) a.1.1.1 a.1.1.2.1 a.1.1.2.2 = a.2 := by
  obtain ⟨before,after,segment_added⟩ := native_reached_attempt_segment69 s0 store x u k target
    precheck_added reached_added
  rw [labelled_attempt_reads36s] at segment_added
  have whole_added : a ∈ nativeHistory68 s0 store x u := by
    rw [segment_added]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ member_added))
  obtain ⟨i,bound_added,value_added⟩ := List.mem_iff_getElem.mp whole_added
  have slot_added := List.getElem?_eq_some_iff.mpr ⟨bound_added,value_added⟩
  have cap_added := native_history_length69 s0 store x u
  exact ⟨⟨⟨i,by omega⟩,slot_added⟩,nativeReader_index70 s0 store x u i a slot_added⟩

#print axioms native_prelude_read70
end PTOP.AspisPrivacyCertificate62
