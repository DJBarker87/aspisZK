import AspisPrivacyCertificate63_70gq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP




open PTOP.ComposeReplayX PTOP.ComposeChallenge40P

/-- Both original published start coordinates are unselected at every
physical occurrence. No consumer callback or output/stability premise remains. -/
theorem native_published_starts_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (t : Nat) (family_added : t = 0 ∨ t = 82)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k.val,transcriptCoordinateX t)) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  have slot_added : t ∈ remainingTranscriptIndices70 := by
    simp only [remainingTranscriptIndices70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    rcases family_added with rfl | rfl <;> tauto
  have start_added : (callSite36s a.1.1).2 = .semanticStart ∨ (callSite36s a.1.1).2 = .openingStart := by
    rw [coordinate_added]
    rcases family_added with rfl | rfl
    · exact Or.inl (by norm_num [callSite36s,transcriptCoordinateX,posPrefix40,A40,site33,prefixSite33])
    · exact Or.inr (by norm_num [callSite36s,transcriptCoordinateX,site33,openingSite33])
  intro selected_added
  obtain ⟨b,hidden_added,consumer_added,window_added⟩ := native_remaining_selected_consumer70 s0 store publish0 x u
    guard_added c2width_added good_added k.val t slot_added i a read_added coordinate_added selected_added
  obtain ⟨w,log_added⟩ := hidden_log_mem64 _ _ b hidden_added
  rw [sim_native_history68] at log_added
  obtain ⟨e,member_added,pair_added⟩ := List.mem_map.mp log_added
  have address_e : e.1.2 = b := congrArg Prod.fst pair_added
  have public_added := native_published_start_consumer_public70 s0 store publish0 x u guard_added c2width_added
    good_added k pub published_added a e (List.mem_of_getElem? read_added) member_added
    (by rw [coordinate_added]; rfl) start_added (by rwa [address_e]) (by rwa [address_e])
  rw [address_e] at public_added
  exact public_added hidden_added

#print axioms native_published_starts_unselected70
end PTOP.AspisPrivacyCertificate62
