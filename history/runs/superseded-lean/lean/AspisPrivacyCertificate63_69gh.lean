import AspisPrivacyCertificate63_69gg
import AspisPrivacyCertificate63_68cb
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33
/-- Every ACTUAL native byte's whole-answer classification is determined
by its original label. ADDED facts are the original validity/width checks
and actual read membership. No Good or comparison premise. -/
theorem native_whole_kind69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s).encodeC2 r hs i).length = 128)
    (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1) :
    wholeKind35 (kindOf35 s.publicInput.pubBytes.length a.1.2) = siteWhole69 (callSite36s a.1.1).2 := by
  let H := sourceHash35 s store cut tape sigma
  have width_added := (public_guard35 s.publicInput guard_added).1
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store a read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,site_added,address_added⟩ := labelled_prelude_point36s H s store _ target reached_added a prelude_added
    rw [← address_added,kindOf_eq35 _ _ _ width_added (prelude_point_shape36s H s store guard_added p),
      prelude_site_whole69 p,site_added]
  · rcases labelled_after_block36s H s _ target a after_added with prefix_added | arith_added | opening_added
    · obtain ⟨p,site_added,address_added⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added a after_added prefix_added
      rw [← address_added,kindOf_eq35 _ _ _ width_added (prefix_point_shape36s H s store _ p),
        prefix_site_whole69 p,site_added]
    · obtain ⟨p,site_added,address_added⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added a after_added arith_added
      rw [← address_added,kindOf_eq35 _ _ _ width_added (arith_point_shape36s H s store p),
        arith_site_whole69 p,site_added]
    · obtain ⟨p,site_added,address_added⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added a after_added opening_added
      rw [← address_added,kindOf_eq35 _ _ _ width_added (opening_slot_shape36s H s store _ guard_added p),
        opening_site_whole69 p,site_added]
#print axioms native_whole_kind69
end PTOP.AspisPrivacyCertificate62
