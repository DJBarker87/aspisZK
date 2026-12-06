import AspisPrivacyCertificate63_70gu

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 PVSim.Causal.c2Code3 PVSim.Semantic.c2Input





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP

open PTOP.ComposeReplayX PTOP.ComposeChallenge40P


/-- Every actual published prefix phase-zero consumer is the literal
carried input read. This uses the native slot, not just its answer value. -/
theorem native_published_prefix_consumer_public70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (a : (Occurrence33 × Bytes) × State) (read_added : a ∈ nativeHistory68 s0 store x u)
    (row : Nat) (bound_added : row < 15)
    (site_added : callSite36s a.1.1 = (k.val,Site33.semantic row 0)) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let tc := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
  obtain ⟨precheck,target,reached,⟨stage⟩⟩ := native_published_stage63 s store H k.val pub published_added
  have valid := native_ordinals68 s store (cut38 store) (fun j => u (.inl j))
    (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added a read_added
  have coordinate : a.1.1 = (k.val,transcriptCoordinateX (1+3*row)) :=
    Prod.ext (congrArg (fun st : Nat × Site33 => st.1) site_added)
      (semantic_absorb_site_coordinate70 a.1.1.2.1 a.1.1.2.2 row valid (by omega) (congrArg Prod.snd site_added))
  have coordinate' : a.1.1 = (k.val,Block33.prefixTranscript,posPrefix40 row 0) := by
    simpa only [transcriptCoordinateX,if_neg (by omega : 1+3*row ≠ 0),
      if_pos (by omega : 1+3*row ≤ 81),show (1+3*row-1)/3=row by omega,
      show (1+3*row-1)%3=0 by omega,if_pos bound_added] using coordinate
  let d := attemptData7 (backbone21 s).data k.val target
  let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) stage.ready stage.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady stage.ready))) 18)).2.1
  let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady stage.ready) stage.sem.helper)
  let root := startAddrX H s k.val target stage.ready
  let addr := semanticRowAddress36s H root messages row (⟨0,by omega⟩ : Fin 3)
  let e : Bytes × State := (addr,H addr)
  have slot : (nativeAfterBlock36s H s k.val target .prefixTranscript)[posPrefix40 row 0]? = some e := by
    change (sourceTranscript36s H s k.val target).1[posPrefix40 row 0]? = some e
    by_cases early : row < 2
    · let r : Fin 2 := ⟨row,early⟩
      have hit := prefix_early_slotX H s k.val target stage.ready stage.accepted r (⟨0,by omega⟩ : Fin 3)
      have ae_core (r0 : Fin 2) (ph : Fin 3) :
          earlyAddrX H s k.val target stage.ready r0.val ph = semanticRowAddress36s H root messages r0.val ph := by
        fin_cases r0 <;> fin_cases ph <;> rfl
      have ae : earlyAddrX H s k.val target stage.ready r.val (⟨0,by omega⟩ : Fin 3) = addr :=
        ae_core r (⟨0,by omega⟩ : Fin 3)
      simpa only [posPrefix40,if_pos early,Nat.add_zero,ae,e] using hit
    · have hit := semantic_later_slotsX H s k.val target pub stage (row-2) (by omega) (⟨0,by omega⟩ : Fin 3)
      have index : 2+(row-2)=row := by omega
      rw [index] at hit
      simpa only [posPrefix40,if_neg early,Nat.add_zero,e,addr] using hit
  have original := native_slot63 H s store precheck k.val target reached .prefixTranscript (Or.inl rfl)
    (posPrefix40 row 0) e slot
  have same := label_eq_of_nodup62 (fun b => b.1.1) _
    (eval_roles_nodup33 _ _ (guarded_range33 s store).2) a
    (((k.val,Block33.prefixTranscript,posPrefix40 row 0),e.1),e.2) read_added original coordinate'
  have readback := prefix_rail_readbackX s.publicInput H root messages g
    (native_start_value63 H s store precheck k.val target reached pub stage)
    (native_prefix_answers63 H s store precheck k.val target reached pub stage)
    (semantic_prefix_payloadsX H s k.val target pub stage (transcriptAnswersX tc)) row bound_added (⟨0,by omega⟩ : Fin 3)
  have inner : e ∈ (semanticRow10 g row).reads s0.publicInput := List.mem_of_getElem? readback
  have member : e ∈ transcriptReads10 s0.publicInput g := by
    have rows : e ∈ (List.range 27).flatMap (fun r => (semanticRow10 g r).reads s0.publicInput) :=
      List.mem_flatMap.mpr ⟨row,List.mem_range.mpr (by omega),inner⟩
    simp only [transcriptReads10,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rows))))
  rw [congrArg (fun b => b.1.2) same]
  apply published_replay_not_hidden70 s0 store publish0 x u k pub published_added e
  change e ∈ transcriptLogX s0.publicInput pub tc ++ _ ++ _ ++ _
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))

#print axioms native_published_prefix_consumer_public70
end PTOP.AspisPrivacyCertificate62
