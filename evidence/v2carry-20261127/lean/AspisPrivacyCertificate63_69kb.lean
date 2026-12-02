import AspisPrivacyCertificate63_69ja
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Every actual read at an ORIGINAL arithmetic-point address has that
point's exact native label. Cross-family exclusions are discharged internally. -/
theorem native_arithmetic_read_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : ArithPoint36s (sourceHash35 s store cut tape sigma) s store)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (address_added : e.1.2 = arithPointAddress36s p) :
    callSite36s e.1.1 = arithPointSite36s p := by
  let H := sourceHash35 s store cut tape sigma
  have shape_added := arith_point_shape36s H s store p
  have width_added := (public_guard35 s.publicInput guard_added).1
  have classes_added := arith_class36s p
  have exclude_added (kind : Kind35) (addr : Bytes)
      (shape : Shape35 s.publicInput.pubBytes.length kind addr)
      (different : kind ≠ arithPointKind36s p) (same : addr = arithPointAddress36s p) : False :=
    different_kinds35 _ width_added _ _ _ _ shape shape_added different same
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨q,_,qa⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    exact False.elim (exclude_added _ _ (prelude_point_shape36s H s store guard_added q)
      (by intro eq; have c : classOf36s (preludePointKind36s q) = 0 := by cases q <;> rfl
          rw [eq] at c; rcases classes_added with c' | c' <;> omega) (qa.trans address_added))
  · rcases labelled_after_block36s H s _ target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨q,_,qa,lt_added⟩ := labelled_after_prefix_point_lt15_36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added e after_added prefix_added
      cases q with
      | forest q => exact False.elim (exclude_added _ _ (forest_point_shape36s H s store _ q)
          (by intro eq; have c := forest_class36s q; rw [eq] at c
              rcases classes_added with c' | c' <;> omega) (qa.trans address_added))
      | start q => exact False.elim (exclude_added _ _ (semantic_start_shape35 s.publicInput _)
          (by unfold arithPointKind36s rawPhaseKind36s semanticKind35; split_ifs <;> exact Kind35.noConfusion)
          (qa.trans address_added))
      | row q row bound phase =>
          exact False.elim (source_semantic_arithmetic_raw_ne_lt15_36s s store cut tape sigma
            guard_added precheck_added safe_added q p.attempt p.target p.reached p.pre row p.row bound
            (lt_added row phase.val rfl) p.z p.seen phase p.phase (qa.trans address_added))
    · obtain ⟨q,qs,qa⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added e after_added arith_added
      exact qs.symm.trans (source_arith_point_keys36s s store cut tape sigma guard_added precheck_added
        safe_added q p (qa.trans address_added))
    · obtain ⟨q,_,qa⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added e after_added opening_added
      have same_added : arithPointAddress36s p = openingSlotAddress36s q := (qa.trans address_added).symm
      have clsq := opening_slot_class36s q
      have byKind (hne : arithPointKind36s p ≠ openingSlotKind36s q) : False :=
        different_kinds35 _ width_added _ _ _ _ shape_added
          (opening_slot_shape36s H s store _ guard_added q) hne same_added
      have mem := List.mem_of_getElem? p.seen
      have az := (row_chain_answers35 s.publicInput H 15 _ _
        (arithmetic_rows_chain35 H s p.attempt p.target p.pre) p.z mem).1
      have zd := (source_arithmetic_rows_domain35 s store cut tape sigma precheck_added
        p.attempt p.target p.reached p.pre) p.z mem
      have zb := arithmetic_rows_bounds35 H s p.attempt p.target p.pre p.z mem
      have zw := arithmetic_rows_width36s H s p.attempt p.target p.pre p.z mem
      simp only [AspisRR.Repaired.frameAddress] at zd
      have raw_added : arithPointAddress36s p = rawPhase36s H
          (semanticAbsorbAddress p.z.before p.z.row p.z.tag p.z.payload) p.phase :=
        row_slot_address36s _ H p.z az p.phase
      cases q with
      | start g =>
        exact False.elim (byKind (by
          intro eq
          rw [eq] at classes_added
          rw [clsq] at classes_added
          simp only [slotCtorClass36s] at classes_added
          omega))
      | salt g =>
        exact False.elim (byKind (by
          intro eq
          rw [eq] at classes_added
          rw [clsq] at classes_added
          simp only [slotCtorClass36s] at classes_added
          omega))
      | tree g =>
        exact False.elim (byKind (by
          intro eq
          rw [eq] at classes_added
          rw [clsq] at classes_added
          simp only [slotCtorClass36s] at classes_added
          omega))
      | tail g =>
        cases g with
        | row g => exact False.elim (source_arithmetic_opening_raw_ne36s s store cut tape sigma
            guard_added precheck_added safe_added g.rail p.attempt p.target p.reached p.pre
            g.row p.row g.bound p.z p.seen p.phase g.phase same_added)
        | rho g => exact False.elim (source_rho_arith_raw_ne36s s store cut tape sigma
            guard_added precheck_added safe_added g.source g.positions g.state g.accepted p g.phase same_added.symm)
        | query g =>
          cases g with
          | root g => exact False.elim (byKind (by
              unfold arithPointKind36s rawPhaseKind36s semanticKind35; split_ifs <;> exact Kind35.noConfusion))
          | pair g j jb advance =>
            have other_added := source_scanner_other_raw_ne36s s store cut tape sigma guard_added precheck_added safe_added g
              (semanticAbsorbAddress p.z.before p.z.row p.z.tag p.z.payload) zd.1 (semanticKind35 p.z.row)
              (semantic_shape35 _ _ _ _ _ zb.2 zw)
              (by unfold semanticKind35; split_ifs <;> exact Kind35.noConfusion)
              (by rw [semantic_length35]; omega) j (by omega) advance p.phase
            exact False.elim (other_added (same_added.symm.trans raw_added))
#print axioms native_arithmetic_read_site69
end PTOP.AspisPrivacyCertificate62
