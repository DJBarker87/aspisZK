import AspisPrivacyCertificate63_70go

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


/-- Both possible native consumers of a published start answer are
literal carried reads. Slot labels and original native rows, not equal
answers at arbitrary addresses, supply the join. No Good premise is needed. -/
theorem native_published_zero_consumers_public70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (a : (Occurrence33 × Bytes) × State) (read_added : a ∈ nativeHistory68 s0 store x u)
    (site_added : callSite36s a.1.1 = (k.val,Site33.semantic 0 0) ∨
      callSite36s a.1.1 = (k.val,Site33.opening 27 0)) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let tc := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
  obtain ⟨precheck,target,reached,⟨stage⟩⟩ := native_published_stage63 s store H k.val pub published_added
  have public_read (e : Bytes × State) (member : e ∈ transcriptReads10 s0.publicInput g) :
      ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1 := by
    apply published_replay_not_hidden70 s0 store publish0 x u k pub published_added e
    change e ∈ transcriptLogX s0.publicInput pub tc ++ _ ++ _ ++ _
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
  have same_slot (block : Block33) (block_ok : block = .prefixTranscript ∨ block = .arithmetic ∨ block = .opening)
      (n : Nat) (e : Bytes × State) (slot : (nativeAfterBlock36s H s k.val target block)[n]? = some e)
      (coordinate : a.1.1 = (k.val,block,n)) : a.1.2 = e.1 := by
    have original := native_slot63 H s store precheck k.val target reached block block_ok n e slot
    have same := label_eq_of_nodup62 (fun b => b.1.1) _
      (eval_roles_nodup33 _ _ (guarded_range33 s store).2) a (((k.val,block,n),e.1),e.2)
      read_added original coordinate
    exact congrArg (fun b => b.1.2) same
  rcases site_added with site_added | site_added
  · let addr := earlyAddrX H s k.val target stage.ready 0 (⟨0,by omega⟩ : Fin 3)
    let e : Bytes × State := (addr,H addr)
    have slot := prefix_early_slotX H s k.val target stage.ready stage.accepted (⟨0,by omega⟩ : Fin 2) (⟨0,by omega⟩ : Fin 3)
    have slot' : (nativeAfterBlock36s H s k.val target .prefixTranscript)[A40]? = some e := by
      change (sourceTranscript36s H s k.val target).1[A40]? = some e
      simpa only [e,addr,Fin.isValue,Nat.mul_zero,Nat.add_zero] using slot
    have coord : a.1.1 = (k.val,Block33.prefixTranscript,A40) := by
      have bc := semantic_zero_site_coordinate70 a.1.1.2.1 a.1.1.2.2 (congrArg Prod.snd site_added)
      have first := congrArg Prod.fst site_added
      have label : a.1.1 = (k.val,transcriptCoordinateX 1) := Prod.ext first bc
      simpa [transcriptCoordinateX,posPrefix40,A40] using label
    have value := native_slot_value63 H s store precheck k.val target reached .prefixTranscript (Or.inl rfl) A40 e slot'
    have answer : g.answer10 1 = H addr := by
      rw [transcript_answer_coordinate70 pub tc 1 (by omega)]
      simpa [transcriptCoordinateX,posPrefix40,A40,tc,e] using value
    have before := native_start_value63 H s store precheck k.val target reached pub stage
    change g.answer10 0 = H (startAddrX H s k.val target stage.ready) at before
    have address : addr = AspisRR.Repaired.frameAddress s0.publicInput (.semantic (g.answer10 0) 0 0 []) := by
      rw [before]
      rfl
    have inner : e ∈ (semanticRow10 g 0).reads s0.publicInput := by
      change (addr,H addr) ∈ _
      rw [← answer,address]
      exact List.mem_cons_self
    have member : e ∈ transcriptReads10 s0.publicInput g := by
      have rows : e ∈ (List.range 27).flatMap (fun r => (semanticRow10 g r).reads s0.publicInput) :=
        List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),inner⟩
      simp only [transcriptReads10,List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rows))))
    rw [same_slot .prefixTranscript (Or.inl rfl) A40 e slot' coord]
    exact public_read e member
  · obtain ⟨b0,b1,b2,start,first,facts⟩ := native_opening_first_answers63 H s store precheck k.val target reached pub stage
    let e : Bytes × State := ((OpeningFrame5.absorb b0.before b0.row b0.payload).address,b0.absorbed)
    have slot : (nativeAfterBlock36s H s k.val target .opening)[1]? = some e := by
      change (sourceOpening36s H s k.val target).1[1]? = some e
      rw [stage_opening_readsX H s k.val target pub stage]
      simp only [OpeningResult6.reads,start,first,List.flatMap_cons,List.flatMap_nil,List.cons_append,
        List.nil_append,List.getElem?_cons_succ,List.getElem?_cons_zero]
      rfl
    have coord : a.1.1 = (k.val,Block33.opening,1) := by
      have bc := opening_zero_site_coordinate70 a.1.1.2.1 a.1.1.2.2 (congrArg Prod.snd site_added)
      have first : a.1.1.1 = k.val := congrArg (fun st : Nat × Site33 => st.1) site_added
      have label : a.1.1 = (k.val,transcriptCoordinateX 83) := Prod.ext first bc
      simpa [transcriptCoordinateX] using label
    have f := facts (⟨0,by omega⟩ : Fin 3)
    change b0.row = 27 ∧ g.payload10 27 = b0.payload ∧ b0.before = g.answer10 82 ∧
      b0.absorbed = g.answer10 83 ∧ b0.squeezed = g.answer10 84 ∧ b0.advanced = g.answer10 85 at f
    have inner : e ∈ (openingRow10 g 27).reads := by
      change ((OpeningFrame5.absorb b0.before b0.row b0.payload).address,b0.absorbed) ∈ _
      rw [f.1,← f.2.1,f.2.2.1,f.2.2.2.1]
      exact List.mem_cons_self
    have member : e ∈ transcriptReads10 s0.publicInput g := by
      have rows : e ∈ (List.range' 27 4).flatMap (fun r => (openingRow10 g r).reads) :=
        List.mem_flatMap.mpr ⟨27,List.mem_range'_1.mpr ⟨le_rfl,by omega⟩,inner⟩
      simp only [transcriptReads10,List.mem_append]
      exact Or.inl (Or.inl (Or.inr rows))
    rw [same_slot .opening (Or.inr (Or.inr rfl)) 1 e slot coord]
    exact public_read e member

#print axioms native_published_zero_consumers_public70
end PTOP.AspisPrivacyCertificate62
