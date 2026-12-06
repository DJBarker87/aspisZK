import AspisPrivacyCertificate63_70bm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 guarded33

/-- A literal original tree read supplies BOTH its source forest point and
its original site. Non-tree alternatives are excluded by byte shape, not by
assuming a consumer/output attachment or source safety. -/
theorem source_tree_read_point70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s).encodeC2 r hs i).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (kind : Kind35) (shape_added : Shape35 s.publicInput.pubBytes.length kind e.1.2)
    (class_added : classOf36s kind = 1) :
    ∃ p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      forestPointAddress36s p = e.1.2 ∧ forestPointSite36s p = callSite36s e.1.1 := by
  let H := sourceHash35 s store cut u sigma
  have shape_class (other : Kind35) (shape_other : Shape35 s.publicInput.pubBytes.length other e.1.2) :
      classOf36s other = 1 := by
    have pw := (public_guard35 s.publicInput guard_added).1
    exact (congrArg classOf36s ((kindOf_eq35 _ _ other pw shape_other).symm.trans
      (kindOf_eq35 _ _ kind pw shape_added))).trans class_added
  obtain ⟨precheck_added,target,reached_added,seen_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at seen_added
  rcases seen_added with prelude_added | after_added
  · obtain ⟨p,_,address_added⟩ := labelled_prelude_point36s H s store e.1.1.1 target reached_added e prelude_added
    have sh := prelude_point_shape36s H s store guard_added p
    rw [address_added] at sh
    have classes := shape_class _ sh
    cases p <;> simp only [preludePointKind36s,classOf36s] at classes <;> omega
  · rcases labelled_after_block36s H s e.1.1.1 target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨p,site_added,address_added⟩ := labelled_after_prefix_point36s s store cut u sigma guard_added
        precheck_added c2width_added e.1.1.1 target reached_added e after_added prefix_added
      have sh := prefix_point_shape36s H s store _ p
      rw [address_added] at sh
      have classes := shape_class _ sh
      cases p with
      | forest p => exact ⟨p,address_added,site_added⟩
      | start p => simp only [prefixPointKind36s,classOf36s] at classes; omega
      | row p i ib phase =>
        have alternatives := prefix_row_class36s i phase
        change classOf36s (rawPhaseKind36s (semanticKind35 i) phase) = 1 at classes
        omega
    · obtain ⟨p,_,address_added⟩ := labelled_after_arith_point36s s store cut u sigma e.1.1.1 target reached_added
        e after_added arith_added
      have sh := arith_point_shape36s H s store p
      rw [address_added] at sh
      have classes := shape_class _ sh
      have alternatives := prefix_row_class36s p.z.row p.phase
      change classOf36s (rawPhaseKind36s (semanticKind35 p.z.row) p.phase) = 1 at classes
      omega
    · obtain ⟨p,site_added,address_added⟩ := labelled_after_opening_point36s s store cut u sigma guard_added
        precheck_added e.1.1.1 target reached_added e after_added opening_added
      have sh := opening_slot_shape36s H s store _ guard_added p
      rw [address_added] at sh
      have classes := shape_class _ sh
      have alternatives := opening_slot_class36s p
      rw [classes] at alternatives
      cases p with
      | tree p => exact ⟨p,address_added,site_added⟩
      | start p => simp only [slotCtorClass36s] at alternatives; omega
      | salt p => simp only [slotCtorClass36s] at alternatives; omega
      | tail p => simp only [slotCtorClass36s] at alternatives; omega

#print axioms source_tree_read_point70
end PTOP.AspisPrivacyCertificate62
