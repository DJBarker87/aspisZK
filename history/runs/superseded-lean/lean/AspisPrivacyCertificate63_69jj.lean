import AspisPrivacyCertificate63_69ja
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
/-- Any actual native read at an original prefix semantic-row address
carries its original semantic label. Reachability, family classification and all
cross-family exclusions are supplied; ADDED address equality is local. -/
theorem native_semantic_row_read_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : SemanticRail36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma))
    (row : Nat) (bound_added : row < p.cap) (prefix_added : row < 15) (phase : Fin 3)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (address_added : e.1.2 = rawPhase36s (sourceHash35 s store cut tape sigma) (semanticAbsorb36s p row) phase) :
    callSite36s e.1.1 = (p.attempt,Site33.semantic row phase.val) := by
  let H := sourceHash35 s store cut tape sigma
  have shape_added := prefix_point_shape36s H s store _ (.row p row bound_added phase)
  have width_added := (public_guard35 s.publicInput guard_added).1

  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨q,_,qa⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    exact False.elim (source_prelude_prefix_ne36s s store cut tape sigma guard_added q (.row p row bound_added phase) (qa.trans address_added))
  · rcases labelled_after_block36s H s _ target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨q,qs,qa⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added e after_added prefix_added
      exact qs.symm.trans (source_prefix_point_keys36s s store cut tape sigma guard_added precheck_added
        safe_added q (.row p row bound_added phase) (qa.trans address_added))
    · obtain ⟨q,_,qa⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added e after_added arith_added
      exact False.elim (source_semantic_arithmetic_raw_ne_lt15_36s s store cut tape sigma
        guard_added precheck_added safe_added p q.attempt q.target q.reached q.pre row q.row bound_added
        prefix_added q.z q.seen phase q.phase (qa.trans address_added).symm)
    · obtain ⟨q,_,qa⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added e after_added opening_added
      have same_added : rawPhase36s H (semanticAbsorb36s p row) phase = openingSlotAddress36s q :=
        (qa.trans address_added).symm
      have classes_added := opening_slot_class36s q
      have semantic_class_added : classOf36s (prefixPointKind36s (.row p row bound_added phase)) = 3 ∨
          classOf36s (prefixPointKind36s (.row p row bound_added phase)) = 4 := prefix_row_class36s row phase
      have exclude_added (different_added : classOf36s (prefixPointKind36s (.row p row bound_added phase)) ≠
          classOf36s (openingSlotKind36s q)) : False :=
        prefix_opening_kind_ne36s H s store _ guard_added (.row p row bound_added phase) q
          different_added same_added
      cases q with
      | start q => exact False.elim (exclude_added (by
          rcases semantic_class_added with c | c <;> rw [c,classes_added] <;> simp only [slotCtorClass36s] <;> omega))
      | salt q => exact False.elim (exclude_added (by
          rcases semantic_class_added with c | c <;> rw [c,classes_added] <;> simp only [slotCtorClass36s] <;> omega))
      | tree q => exact False.elim (exclude_added (by
          rcases semantic_class_added with c | c <;> rw [c,classes_added] <;> simp only [slotCtorClass36s] <;> omega))
      | tail q =>
        cases q with
        | row q => exact False.elim (source_semantic_opening_raw_ne36s s store cut tape sigma
            guard_added safe_added p q.rail row q.row bound_added q.bound phase q.phase same_added)
        | rho q => exact False.elim (source_rho_semantic_raw_ne36s s store cut tape sigma
            guard_added precheck_added safe_added q.source p q.positions q.state q.accepted
            row bound_added phase q.phase same_added)
        | query q =>
          cases q with
          | root q => exact False.elim (different_kinds35 _ width_added _ _ _ _ shape_added
              (scanner_root_shape36s H s store q)
              (by show rawPhaseKind36s (semanticKind35 row) phase ≠ .open31
                  unfold rawPhaseKind36s semanticKind35
                  split_ifs <;> exact Kind35.noConfusion) same_added)
          | pair q j jb advance =>
            have other_added := source_scanner_other_raw_ne36s s store cut tape sigma guard_added precheck_added safe_added q
              (semanticAbsorb36s p row) (p.reads.2 row bound_added).1 (semanticKind35 row)
              (semantic_shape35 _ _ row _ _ (by have := p.capBound; omega) (p.payloadWidth row bound_added))
              (by unfold semanticKind35; split_ifs <;> exact Kind35.noConfusion)
              (by simp only [semanticAbsorb36s,semanticRail35,semantic_length35]; omega) j (by omega) advance phase
            exact False.elim (other_added same_added.symm)
#print axioms native_semantic_row_read_site69
end PTOP.AspisPrivacyCertificate62
