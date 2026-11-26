import AspisPrivacyCertificate63_70ji

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Every actual original labelled chain read has its reconstructed literal
address, native answer and transcript membership. No existential index is
silently identified with the current physical index. No Good or construction
premise is needed, and all 115 positions use the same source-slot attachment. -/
theorem native_chain_current_attachment70 {C D : Type}
    (s0 : CallInputs21 C D) (store : Store) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (pub : Publication)
    (hp : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (t : Fin 115) (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ nativeHistory68 s0 store x u)
    (label_added : a.1.1 = (k.val,transcriptCoordinateX t.val)) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val)⟩
    a.1.2 = transcriptChainAddress70 s0.publicInput g t ∧ a.2 = g.answer10 t.val ∧
      (a.1.2,a.2) ∈ transcriptReads10 s0.publicInput g := by
  intro g
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck,target,reached,⟨q⟩⟩ := native_published_stage63 s store H k.val pub hp
  have slot := native_published_chain_slots70 H s store precheck k.val target reached pub q t
  have block : (transcriptCoordinateX t.val).1 = .prefixTranscript ∨
      (transcriptCoordinateX t.val).1 = .arithmetic ∨ (transcriptCoordinateX t.val).1 = .opening := by
    cases hb : (transcriptCoordinateX t.val).1 <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | simp only [hb,nativeAfterBlock36s,List.getElem?_nil,reduceCtorEq] at slot
  have member := native_slot63 H s store precheck k.val target reached
    (transcriptCoordinateX t.val).1 block (transcriptCoordinateX t.val).2 _ slot
  have same := native_occurrence_unique68 s store H a _ read_added member label_added
  have address := congrArg (fun e : (Occurrence33 × Bytes) × State => e.1.2) same
  have value := congrArg (fun e : (Occurrence33 × Bytes) × State => e.2) same
  refine ⟨address,value,?_⟩
  rw [address,value]
  exact transcript_chain_read_member70 s0.publicInput g t

#print axioms native_chain_current_attachment70
end PTOP.AspisPrivacyCertificate62
