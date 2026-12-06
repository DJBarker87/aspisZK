import AspisPrivacyCertificate63_70ga

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeCollision30P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33




/-- Exact output nonabsence for every original native published start/advance
read. Cache membership and nonstatement status are discharged internally. -/
theorem native_remaining_not_absent70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (t : Nat) (slot_added : t ∈ remainingTranscriptIndices70)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k.val,transcriptCoordinateX t)) :
    ¬(match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
      | none => True | some o => ∀ e ∈ outputReads62 o, e.1 ≠ a.1.2) := by
  intro absent_added
  have public_added := native_remaining_read_public70 s0 store publish0 x u guard_added c2width_added good_added
    k pub published_added t slot_added i a read_added coordinate_added
  have site_added : StartAdvanceSite70 (callSite36s a.1.1).2 := by
    rw [coordinate_added]
    exact remaining_transcript_site70 t slot_added
  obtain ⟨kind,kind_added,shape_added⟩ := native_start_advance_site_shape70 s0 store x u guard_added c2width_added a
    (List.mem_of_getElem? read_added) site_added
  have nonshared_added : a.1.2 ≠ s0.publicInput.pubBytes := by
    intro equal_added
    have statement_added := shared_only_statement35 s0.publicInput guard_added kind a.1.2 shape_added equal_added
    rcases kind_added with kind_added | kind_added | kind_added <;> rw [kind_added] at statement_added <;> cases statement_added
  apply public_added
  refine ⟨nonshared_added,?_,absent_added⟩
  simp only [AspisRR.Round139.freshCache,if_neg nonshared_added]
  apply (AspisRR.Round147.cache_domain _ _).mpr
  refine ⟨a.2,?_⟩
  rw [sim_native_history68]
  exact List.mem_map.mpr ⟨a,List.mem_of_getElem? read_added,rfl⟩

/-- The stability worker's exact matched-read conclusion is discharged
for all 42 sites of the published attempt. The one-run family attachment is
explicit; no output equality, exposure or stability premise is introduced. -/
theorem published_remaining_exposure_pair70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (e f : (Occurrence33 × Bytes) × State)
    (left_read_added : e ∈ nativeHistory68 s0 store x u)
    (right_read_added : f ∈ nativeHistory68 s0 store x v)
    (site_added : callSite36s e.1.1 = callSite36s f.1.1)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (t : Nat) (slot_added : t ∈ remainingTranscriptIndices70)
    (coordinate_added : e.1.1 = (k.val,transcriptCoordinateX t)) :
    (callSite36s e.1.1).2 ≠ .statement →
      ((match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ e.1.2) ↔
       (match (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ f.1.2)) := by
  intro nonstatement_added
  obtain ⟨right_pub,right_published_added⟩ := published_same_class69 s0 store x u v k pub class_added published_added
  have left_precheck := (labelled_guarded_read_attempt36s _ _ store e left_read_added).1
  have right_precheck := (labelled_guarded_read_attempt36s _ _ store f right_read_added).1
  have valid_left := native_ordinals68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added left_precheck c2width_added e left_read_added
  have valid_right := native_ordinals68 (withCoins50 s0 (jointCoins62 v)) store (cut38 store)
    (fun j => v (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added right_precheck c2width_added f right_read_added
  have start_site : StartAdvanceSite70 (callSite36s e.1.1).2 := by
    rw [coordinate_added]
    exact remaining_transcript_site70 t slot_added
  have same_occurrence : e.1.1 = f.1.1 := by
    rcases site_key68 _ _ _ _ valid_left valid_right (congrArg Prod.snd site_added) with keys_added | binding_added
    · exact Prod.ext (congrArg (fun r : Nat × Site33 => r.1) site_added) (Prod.ext keys_added.1 keys_added.2)
    · change (callSite36s e.1.1).2 = .poolBinding at binding_added
      rw [binding_added] at start_site
      exact False.elim start_site
  obtain ⟨i,ib,ie⟩ := List.getElem_of_mem left_read_added
  obtain ⟨j,jb,jf⟩ := List.getElem_of_mem right_read_added
  have left_index : (nativeHistory68 s0 store x u)[i]? = some e := by rw [List.getElem?_eq_getElem ib,ie]
  have right_index : (nativeHistory68 s0 store x v)[j]? = some f := by rw [List.getElem?_eq_getElem jb,jf]
  have left_bound : i < 28427056 := lt_of_lt_of_le ib (native_history_length69 s0 store x u)
  have right_bound : j < 28427056 := lt_of_lt_of_le jb (native_history_length69 s0 store x v)
  exact iff_of_false
    (native_remaining_not_absent70 s0 store publish0 x u guard_added c2width_added left_good_added
      k pub published_added t slot_added ⟨i,left_bound⟩ e left_index coordinate_added)
    (native_remaining_not_absent70 s0 store publish0 x v guard_added c2width_added right_good_added
      k right_pub right_published_added t slot_added ⟨j,right_bound⟩ f right_index (same_occurrence.symm.trans coordinate_added))

#print axioms native_remaining_not_absent70
#print axioms published_remaining_exposure_pair70
end PTOP.AspisPrivacyCertificate62
