import AspisPrivacyCertificate63_68s

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Extract the canonical entry for every actual native binding read.
The ordinal and point-classifier suppliers are applied internally. -/
theorem native_binding_entry68 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (binding_added : (callSite36s a.1.1).2 = .poolBinding) :
    ∃ e : SourceEntry36s (sourceHash35 s store cut tape sigma) s store,
      e.attempt = a.1.1.1 ∧
      (bindingFrame (entryContext35 (sourceHash35 s store cut tape sigma)
        (sourceEntryData36s _ s store e) s.publicInput e.entry)).address = a.1.2 := by
  let H := sourceHash35 s store cut tape sigma
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store a read_added
  let k := a.1.1.1
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,site_added,address_added⟩ := labelled_prelude_point36s H s store k target reached_added a prelude_added
    have pool_added : (preludePointSite36s p).2 = .poolBinding := by rw [site_added]; exact binding_added
    obtain ⟨e,key_added,frame_added⟩ := prelude_binding_origin68 H s store p pool_added
    refine ⟨e,key_added.trans (congrArg (fun z : Nat × Site33 => z.1) site_added),?_⟩
    exact (congrArg ExtraFrame.address frame_added).symm.trans address_added
  · rcases labelled_after_block36s H s k target a after_added with prefix_added | arith_added | opening_added
    · obtain ⟨p,site_added,_⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added k target reached_added a after_added prefix_added
      exact False.elim (prefix_not_binding68 H s store _ p (by rw [site_added]; exact binding_added))
    · obtain ⟨p,site_added,_⟩ := labelled_after_arith_point36s s store cut tape sigma
        k target reached_added a after_added arith_added
      have impossible_added : (arithPointSite36s p).2 = .poolBinding := by rw [site_added]; exact binding_added
      simp [arithPointSite36s] at impossible_added
    · obtain ⟨p,site_added,address_added⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added k target reached_added a after_added opening_added
      have pool_added : (openingSlotSite36s p).2 = .poolBinding := by rw [site_added]; exact binding_added
      obtain ⟨e,key_added,frame_added⟩ := opening_binding_origin68 H s store _ p pool_added
      refine ⟨e,key_added.trans (congrArg (fun z : Nat × Site33 => z.1) site_added),?_⟩
      exact frame_added.symm.trans address_added

theorem native_binding_address68 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (binding_added : (callSite36s a.1.1).2 = .poolBinding) :
    a.1.2 = (canonicalBindingFrame68 (sourceHash35 s store cut tape sigma) s a.1.1.1).address := by
  obtain ⟨e,attempt_added,address_added⟩ := native_binding_entry68 s store cut tape sigma
    guard_added precheck_added c2width_added a read_added binding_added
  rw [entry_canonical_binding68,attempt_added] at address_added
  exact address_added.symm

#print axioms native_binding_entry68
#print axioms native_binding_address68
end PTOP.AspisPrivacyCertificate62
