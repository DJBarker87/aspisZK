import AspisPrivacyCertificate63_70en
import AspisPrivacyCertificate63_70ep
import AspisPrivacyCertificate63_70eq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- The 33 literal publishing absorb answers are unselected in the fixed
inventory, at every actual physical occurrence. Their original byte shapes,
whole-domain attachments and both public phase consumers are supplied
internally; no stability, output comparison or replay-equality premise occurs. -/
theorem native_published_absorb_slots70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (t : Nat) (slot_added : AbsorbSlot70 t)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k.val,transcriptCoordinateX t)) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  have public_added : s.publicInput = s0.publicInput := (withCoins_public50 s0 (jointCoins62 u)).1
  let tc := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
  have bound_added : t < 115 := by
    rcases slot_added with ⟨r,bound,rfl⟩ | ⟨j,bound,rfl⟩ | rfl | rfl <;> omega
  have site_added : AbsorbSite70 (callSite36s a.1.1).2 := by
    rw [coordinate_added]
    exact absorb_coordinate_site70 t slot_added
  obtain ⟨kind,kind_added,shape_added⟩ := native_absorb_site_shape70 s0 store x u guard_added c2width_added a
    (List.mem_of_getElem? read_added) site_added
  have whole_added : wholeKind35 kind = some .transcriptState := by
    cases kind <;> simp only [AbsorbKind70] at kind_added <;> first | contradiction | rfl
  have domain_added := native_classified_domain70 s0 store x u a (List.mem_of_getElem? read_added)
    kind .transcriptState shape_added whole_added
  let p : AbsorbPoint70 H s store (sourceWhole35 s store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))) :=
    ⟨a.1.2,kind,kind_added,(by rw [public_added]; exact shape_added),domain_added⟩
  have answer_added : a.2 = g.answer10 t := by
    have reader_added := nativeReader_index70 s0 store x u i.val a read_added
    rw [coordinate_added] at reader_added
    exact reader_added.symm.trans (transcript_answer_coordinate70 pub tc t bound_added).symm
  have value_added : H (absorbPointAddress70 p) = g.answer10 t :=
    (eval_value65 H (honestCallGuarded21 s store) (a.1.2,a.2)
      (labelled_source_read36s H s store a (List.mem_of_getElem? read_added))).trans answer_added
  have phases_added := absorb_slot_phases_replay70 s0.publicInput g t slot_added
  have public_phase_added : ∀ e ∈ transcriptReads10 s0.publicInput g,
      ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1 := by
    intro e member_added
    apply published_replay_not_hidden70 s0 store publish0 x u k pub published_added e
    change e ∈ transcriptLogX s0.publicInput pub tc ++ _ ++ _ ++ _
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl member_added))
  have squeeze_public_added := public_phase_added _ phases_added.1
  have advance_public_added := public_phase_added _ phases_added.2
  rw [← value_added] at squeeze_public_added advance_public_added
  intro selected_added
  apply native_absorb_value_unselected70 s0 store publish0 x u guard_added c2width_added good_added i p
    _ squeeze_public_added advance_public_added selected_added
  exact (eval_value65 H (honestCallGuarded21 s store) (a.1.2,a.2)
      (labelled_source_read36s H s store a (List.mem_of_getElem? read_added))).trans
    (native_selected_value70 s0 store publish0 x u i a read_added selected_added)

#print axioms native_published_absorb_slots70
end PTOP.AspisPrivacyCertificate62
