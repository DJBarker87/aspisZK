import AspisPrivacyCertificate63_69ih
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
/-- Any actual native read at an original forest address carries that
forest's original label. Reachability, family classification and all
cross-family exclusions are supplied; ADDED address equality is local. -/
theorem native_forest_read_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : ForestPoint36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma))
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (address_added : e.1.2 = forestPointAddress36s p) :
    callSite36s e.1.1 = forestPointSite36s p := by
  let H := sourceHash35 s store cut tape sigma
  have shape_added := forest_point_shape36s H s store _ p
  have width_added := (public_guard35 s.publicInput guard_added).1
  have forest_class_added := forest_class36s p
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨q,_,qa⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    exact False.elim (source_prelude_forest_ne36s s store cut tape sigma guard_added q p (qa.trans address_added))
  · rcases labelled_after_block36s H s _ target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨q,qs,qa⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added e after_added prefix_added
      exact qs.symm.trans (source_prefix_point_keys36s s store cut tape sigma guard_added precheck_added
        safe_added q (.forest p) (qa.trans address_added))
    · obtain ⟨q,_,qa⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added e after_added arith_added
      have classes_added := arith_class36s q
      have unequal_added : arithPointKind36s q ≠ forestPointKind36s p := by
        intro same_added
        have same_class_added := congrArg classOf36s same_added
        rcases classes_added with c | c <;> omega
      exact False.elim (different_kinds35 _ width_added _ _ _ _
        (arith_point_shape36s H s store q) shape_added unequal_added (qa.trans address_added))
    · obtain ⟨q,qs,qa⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added e after_added opening_added
      have keys_added := source_opening_slot_keys36s s store cut tape sigma guard_added precheck_added
        safe_added q (.tree p) (qa.trans address_added)
      rcases keys_added with same_added | shared_added | binding_added
      · exact qs.symm.trans same_added
      · have bad_added := shared_added.2
        change (forestPointSite36s p).2 = .statement at bad_added
        simp only [forestPointSite36s,treeSite33] at bad_added
        split_ifs at bad_added <;> cases bad_added
      · have bad_added := binding_added.2.1
        change (forestPointSite36s p).2 = .precommit at bad_added
        simp only [forestPointSite36s,treeSite33] at bad_added
        split_ifs at bad_added <;> cases bad_added
#print axioms native_forest_read_site69
end PTOP.AspisPrivacyCertificate62
