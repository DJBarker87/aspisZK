import AspisPrivacyCertificate63_70hd

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Every step of the SINGLE chronological chain is a faithful native read
and is carried by the published replay. The existential index is local to this
run: no cross-run physical alignment or inventory nonselection is claimed. -/
theorem native_published_chain_read70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (t : Fin 115) :
    let reader := nativeReader62 (nativeHistory68 s0 store x u) k.val
    let game : GamePublication := ⟨pub,transcriptAnswersX reader⟩
    let address := transcriptChainAddress70 s0.publicInput game t
    nativeHash68 s0 store x u address = game.answer10 t.val ∧
    (∃ (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State),
      (nativeHistory68 s0 store x u)[i.val]? = some a ∧ a.1.2 = address ∧ a.2 = game.answer10 t.val) ∧
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) address := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let reader := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let game : GamePublication := ⟨pub,transcriptAnswersX reader⟩
  let address := transcriptChainAddress70 s0.publicInput game t
  let e : Bytes × State := (address,game.answer10 t.val)
  have transcript_added := transcript_chain_read_member70 s0.publicInput game t
  have replay_added : e ∈ replayLogX s0.publicInput pub s0.variant
      (H s0.publicInput.pubBytes) (u (.inr (k,.nonce))) reader reader := by
    change e ∈ transcriptReads10 s0.publicInput game ++ _ ++ _ ++ _
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ transcript_added))
  have replay_s : e ∈ replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes)
      (s.data k.val).coins.1 reader reader := by
    simpa only [s,H,withCoins_coins50,coinsOf50,jointCoins62,
      (withCoins_public50 s0 (jointCoins62 u)).1,(withCoins_public50 s0 (jointCoins62 u)).2] using replay_added
  obtain ⟨faithful_added,member_added⟩ := native_replay63 s store H k.val pub published_added e replay_s
  obtain ⟨a,read_added,pair_added⟩ := List.mem_map.mp member_added
  change a ∈ nativeHistory68 s0 store x u at read_added
  obtain ⟨i,bound_added,index_added⟩ := List.getElem_of_mem read_added
  have cap_added : i < 28427056 := lt_of_lt_of_le bound_added (native_history_length69 s0 store x u)
  refine ⟨faithful_added,⟨?_,?_⟩⟩
  · refine ⟨⟨i,cap_added⟩,a,?_,congrArg Prod.fst pair_added,congrArg Prod.snd pair_added⟩
    exact (List.getElem?_eq_getElem bound_added).trans (congrArg some index_added)
  · exact published_replay_not_hidden70 s0 store publish0 x u k pub published_added e replay_added

#print axioms native_published_chain_read70
end PTOP.AspisPrivacyCertificate62
