import AspisPrivacyCertificate63_70fy
import AspisPrivacyCertificate63_70fz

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



/-- All 42 actual start/advance producer addresses are carried in the
literal publishing replay. This closes producer publicity, not the separate
reverse-use closure required for unselection. -/
theorem native_remaining_read_public70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (t : Nat) (slot_added : t ∈ remainingTranscriptIndices70)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k.val,transcriptCoordinateX t)) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a.1.2 := by
  let tc := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
  have bound_added : t < 115 := by
    simp only [remainingTranscriptIndices70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map,List.mem_range,or_assoc] at slot_added
    rcases slot_added with rfl | rfl | ⟨r,bound,rfl⟩ | rfl | rfl | rfl | rfl | ⟨j,bound,rfl⟩ | rfl <;> omega
  have site_added : StartAdvanceSite70 (callSite36s a.1.1).2 := by
    rw [coordinate_added]
    exact remaining_transcript_site70 t slot_added
  obtain ⟨kind,kind_added,shape_added⟩ := native_start_advance_site_shape70 s0 store x u guard_added c2width_added a
    (List.mem_of_getElem? read_added) site_added
  obtain ⟨e,member_e,value_e,replay_kind,replay_kind_added,replay_shape_added⟩ :=
    remaining_replay_whole_answer70 s0.publicInput g t slot_added
  have reader_added := nativeReader_index70 s0 store x u i.val a read_added
  rw [coordinate_added] at reader_added
  have answer_added : a.2 = e.2 := reader_added.symm.trans
    ((transcript_answer_coordinate70 pub tc t bound_added).symm.trans value_e.symm)
  apply native_replay_whole_answer_public70 s0 store publish0 x u guard_added good_added k pub published_added
    a (List.mem_of_getElem? read_added) kind .transcriptState shape_added _ e _
    replay_kind .transcriptState replay_shape_added _ answer_added
  · rcases kind_added with rfl | rfl | rfl <;> rfl
  · change e ∈ transcriptLogX s0.publicInput pub tc ++ _ ++ _ ++ _
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member_e))
  · rcases replay_kind_added with rfl | rfl | rfl <;> rfl

#print axioms native_remaining_read_public70
end PTOP.AspisPrivacyCertificate62
