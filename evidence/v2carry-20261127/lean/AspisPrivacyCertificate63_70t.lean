import AspisPrivacyCertificate63_70s

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P PTOP.ComposeMemo29P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33 sourceHash35

/-- A genuine producer at an actual native index has the producer's value,
including binding producers. Unlike the nonbinding freshness supplier, this
needs neither Good nor public validity. ADDED facts attach the actual index
and its genuine source producer; cached fallbacks are not called producers. -/
theorem native_producer_value70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State) (w : State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) w i) : a.2 = w := by
  let s := withCoins50 s0 (jointCoins62 u)
  obtain ⟨b,kind,touch_added,_,value_added⟩ := producer_added
  have address_added := native_touch_address69 s0 store x u i a b read_added touch_added
  have encode_added : ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store) b.val = b := by
    apply Subtype.ext
    exact recode_val69 _ _ b.val b.property
  have source_value_added := touch_hash35 (sourceShared35 s store) (enc38 s store) 28423216
    (honestCallGuarded21 s store) (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) i b touch_added
  have literal_value_added : nativeHash68 s0 store x u b.val = w := by
    change sourceHash35 s store (cut38 store) _ _ b.val = w
    unfold sourceHash35
    rw [encode_added]
    exact source_value_added.trans value_added
  have raw_added := labelled_source_read36s (nativeHash68 s0 store x u) s store a
    (List.mem_of_getElem? read_added)
  have actual_added := eval_value65 (nativeHash68 s0 store x u) (honestCallGuarded21 s store)
    (a.1.2,a.2) raw_added
  rw [← address_added,literal_value_added] at actual_added
  exact actual_added.symm

/-- Every selected tape coordinate is its actual native answer. ADDED local
inputs are the indexed read and fixed-inventory selection only. -/
theorem native_selected_value70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (selected_added : Sum.inl i ∈ commonInventory69 s0 store publish0 x u) :
    a.2 = u (.inl i) := by
  exact native_producer_value70 s0 store x u i a _ read_added
    ((common_tape_selected_iff69 s0 store publish0 x u i).mp selected_added).1

#print axioms native_producer_value70
#print axioms native_selected_value70
end PTOP.AspisPrivacyCertificate62
