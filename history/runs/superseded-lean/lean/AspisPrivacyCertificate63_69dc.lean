import AspisPrivacyCertificate63_69de

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- Every ACTUAL native mask/source stream read is unclassified. Its point,
shape and constructor suppliers are discharged. ADDED facts are public
validity, actual read membership and its sampler block tag only. -/
theorem native_stream_kind69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ nativeHistory68 s0 store x u)
    (block_added : a.1.1.2.1 = .maskStream ∨ a.1.1.2.1 = .dStream) :
    wholeKind35 (kindOf35 s0.publicInput.pubBytes.length a.1.2) = none := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck_added,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store a read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,site_added,address_added⟩ := labelled_prelude_point36s H s store a.1.1.1 target reached_added a prelude_added
    have stream_added := (stream_block_site69 a.1.1.2.1 a.1.1.2.2 block_added).1
    change (∃ j, (callSite36s a.1.1).2 = .maskBlock j) ∨
      (∃ j, (callSite36s a.1.1).2 = .dBlock j) at stream_added
    rw [← site_added] at stream_added
    rw [← address_added]
    change wholeKind35 (kindOf35 s.publicInput.pubBytes.length (preludePointFrame36s p).address) = none
    exact prelude_stream_shape69 H s store guard_added p stream_added
  · rcases labelled_after_block36s H s a.1.1.1 target a after_added with after_added | after_added | after_added <;>
      rcases block_added with block_added | block_added <;> simp_all

/-- Sampler slots are unselected in the SAME fixed inventory, for every
native point. ADDED facts are validity, indexed read and sampler block tag;
no Good, selection, cache, answer or cross-run premise is retained. -/
theorem native_stream_unselected69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (block_added : a.1.1.2.1 = .maskStream ∨ a.1.1.2.1 = .dStream) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  exact native_unclassified_unselected69 s0 store publish0 x u i a read_added
    (native_stream_kind69 s0 store x u guard_added a (List.mem_of_getElem? read_added) block_added)

#print axioms native_stream_kind69
#print axioms native_stream_unselected69
end PTOP.AspisPrivacyCertificate62
