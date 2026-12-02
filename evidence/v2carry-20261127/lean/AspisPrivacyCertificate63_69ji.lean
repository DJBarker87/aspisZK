import AspisPrivacyCertificate63_69ja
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
/-- Every actual read of an original semantic-start address has its
original start label. All cross-family exclusions are supplied internally. -/
theorem native_semantic_start_read_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : SemanticRail36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma))
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (address_added : e.1.2 = semanticRoot36s p) :
    callSite36s e.1.1 = (p.attempt,.semanticStart) := by
  let H := sourceHash35 s store cut tape sigma
  have width_added := (public_guard35 s.publicInput guard_added).1
  have start_shape_added : Shape35 s.publicInput.pubBytes.length .semanticStart (semanticRoot36s p) :=
    prefix_point_shape36s H s store _ (.start p)
  have exclude_added (kind : Kind35) (addr : Bytes)
      (shape : Shape35 s.publicInput.pubBytes.length kind addr)
      (different : kind ≠ .semanticStart) (same : addr = semanticRoot36s p) : False :=
    different_kinds35 _ width_added _ _ _ _ shape start_shape_added different same
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨q,_,qa⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    exact False.elim (source_prelude_prefix_ne36s s store cut tape sigma guard_added q (.start p)
      (qa.trans address_added))
  · rcases labelled_after_block36s H s _ target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨q,qs,qa⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added e after_added prefix_added
      exact qs.symm.trans (source_prefix_point_keys36s s store cut tape sigma guard_added precheck_added
        safe_added q (.start p) (qa.trans address_added))
    · obtain ⟨q,_,qa⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added e after_added arith_added
      exact False.elim (exclude_added _ _ (arith_point_shape36s H s store q)
        (by unfold arithPointKind36s rawPhaseKind36s semanticKind35; split_ifs <;> exact Kind35.noConfusion)
        (qa.trans address_added))
    · obtain ⟨q,_,qa⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added e after_added opening_added
      exact False.elim (exclude_added _ _ (opening_slot_shape36s H s store _ guard_added q)
        (by intro eq; have c := opening_slot_class36s q; rw [eq] at c;
            cases q <;> simp only [classOf36s,slotCtorClass36s] at c <;> omega)
        (qa.trans address_added))
#print axioms native_semantic_start_read_site69
end PTOP.AspisPrivacyCertificate62
