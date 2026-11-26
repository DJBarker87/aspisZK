import AspisPrivacyCertificate63_69kz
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
/-- Pure rho phase classification without an unused source-domain parameter. -/
theorem rho_phase_class69 (phase : Fin 3) : classOf36s (rawPhaseKind36s .open32 phase) = 3 := by
  unfold rawPhaseKind36s
  split_ifs <;> rfl

/-- Every original rho point has its original site at EVERY
actual native read of its literal address. Family exclusions use the original
source safety, retaining all rejecting and exhausted native branches. -/
theorem native_rho_read_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : RhoPoint36s (sourceHash35 s store cut tape sigma) s store)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (address_added : e.1.2 = rhoPointAddress36s p) :
    callSite36s e.1.1 = rhoPointSite36s p := by
  let H := sourceHash35 s store cut tape sigma
  have shape_added := rho_point_shape36s H s store p
  have width_added := (public_guard35 s.publicInput guard_added).1
  have class_added : classOf36s (rawPhaseKind36s .open32 p.phase) = 3 :=
    rho_phase_class69 p.phase
  have exclude_added (kind : Kind35) (addr : Bytes)
      (shape : Shape35 s.publicInput.pubBytes.length kind addr)
      (different : classOf36s kind ≠ 3) (same : addr = rhoPointAddress36s p) : False :=
    different_kinds35 _ width_added _ _ _ _ shape shape_added
      (fun eq => different ((congrArg classOf36s eq).trans class_added)) same
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨q,_,qa⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    exact False.elim (exclude_added _ _ (prelude_point_shape36s H s store guard_added q)
      (by cases q <;> simp only [preludePointKind36s,classOf36s] <;> omega) (qa.trans address_added))
  · rcases labelled_after_block36s H s _ target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨q,_,qa⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added e after_added prefix_added
      cases q with
      | forest q => exact False.elim (exclude_added _ _ (forest_point_shape36s H s store _ q)
          (by rw [forest_class36s q]; decide) (qa.trans address_added))
      | start q => exact False.elim (exclude_added _ _ (semantic_start_shape35 s.publicInput _)
          (by decide) (qa.trans address_added))
      | row q row bound phase =>
          exact False.elim (source_rho_semantic_raw_ne36s s store cut tape sigma guard_added precheck_added safe_added
            p.source q p.positions p.state p.accepted row bound phase p.phase (qa.trans address_added))
    · obtain ⟨q,_,qa⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added e after_added arith_added
      exact False.elim (source_rho_arith_raw_ne36s s store cut tape sigma guard_added precheck_added safe_added
        p.source p.positions p.state p.accepted q p.phase (qa.trans address_added).symm)
    · obtain ⟨q,qs,qa⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added e after_added opening_added
      have keys_added := source_opening_slot_keys36s s store cut tape sigma guard_added precheck_added
        safe_added q (.tail (.rho p)) (qa.trans address_added)
      rcases keys_added with same_added | shared_added | binding_added
      · exact qs.symm.trans same_added
      · have impossible_added := shared_added.2
        change (rhoPointSite36s p).2 = .statement at impossible_added
        cases impossible_added
      · have impossible_added := binding_added.2.1
        change (rhoPointSite36s p).2 = .precommit at impossible_added
        cases impossible_added
#print axioms rho_phase_class69
#print axioms native_rho_read_site69
end PTOP.AspisPrivacyCertificate62
