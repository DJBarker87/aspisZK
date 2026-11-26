import AspisPrivacyCertificate63_70he

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Native part of the SINGLE step that is already supplied: earlier matched
indexed reads and the current payload determine equal current addresses, and
both addresses are carried native reads. The TWO existential indices are kept
separate. Their equality, current labels and nonselection are not concluded. -/
theorem native_transcript_chain_address_step70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (k : Fin 8) (pubU pubV : Publication)
    (hpU : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU)
    (hpV : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV)
    (t : Fin 115)
    (earlier_added : ∀ (r : Fin 115), transcriptChainOrder70 r t →
      ∃ (i : Fin 28427056) (a b : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x u)[i.val]? = some a ∧
        (nativeHistory68 s0 store x v)[i.val]? = some b ∧
        a.1.1 = (k.val,transcriptCoordinateX r.val) ∧
        b.1.1 = (k.val,transcriptCoordinateX r.val) ∧ a.2 = b.2)
    (payload_added :
      let gameU : GamePublication := ⟨pubU,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val)⟩
      let gameV : GamePublication := ⟨pubV,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x v) k.val)⟩
      if t.val = 0 then pubU.roots.1 = pubV.roots.1
      else if t.val ≤ 81 ∧ (t.val-1)%3 = 0 then
        semanticPayload10 gameU ((t.val-1)/3) = semanticPayload10 gameV ((t.val-1)/3)
      else if 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0 then
        gameU.payload10 ((t.val-83)/3+27) = gameV.payload10 ((t.val-83)/3+27)
      else if t.val = 95 then gameU.payload10 31 = gameV.payload10 31 else True) :
    ∃ (iu iv : Fin 28427056) (a b : (Occurrence33 × Bytes) × State),
      (nativeHistory68 s0 store x u)[iu.val]? = some a ∧
      (nativeHistory68 s0 store x v)[iv.val]? = some b ∧ a.1.2 = b.1.2 ∧
      ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a.1.2 ∧
      ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) v) b.1.2 := by
  let readerU := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let readerV := nativeReader62 (nativeHistory68 s0 store x v) k.val
  let gameU : GamePublication := ⟨pubU,transcriptAnswersX readerU⟩
  let gameV : GamePublication := ⟨pubV,transcriptAnswersX readerV⟩
  have earlier_answers : ∀ n, n < t.val → gameU.answer10 n = gameV.answer10 n := by
    intro n hn
    have nb : n < 115 := lt_trans hn t.isLt
    obtain ⟨i,a,b,ha,hb,ca,cb,value⟩ := earlier_added ⟨n,nb⟩ hn
    have va := nativeReader_index70 s0 store x u i.val a ha
    have vb := nativeReader_index70 s0 store x v i.val b hb
    rw [ca] at va
    rw [cb] at vb
    rw [transcript_answer_coordinateX pubU readerU n nb,transcript_answer_coordinateX pubV readerV n nb]
    exact va.trans (value.trans vb.symm)
  have address_equal := transcript_chain_address_step70 s0.publicInput gameU gameV t earlier_answers payload_added
  obtain ⟨faithfulU,⟨iu,a,ha,addrU,valueU⟩,publicU⟩ :=
    native_published_chain_read70 s0 store publish0 x u k pubU hpU t
  obtain ⟨faithfulV,⟨iv,b,hb,addrV,valueV⟩,publicV⟩ :=
    native_published_chain_read70 s0 store publish0 x v k pubV hpV t
  refine ⟨iu,iv,a,b,ha,hb,addrU.trans (address_equal.trans addrV.symm),?_,?_⟩
  · exact Eq.mpr (congrArg (fun address => ¬hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) address) addrU) publicU
  · exact Eq.mpr (congrArg (fun address => ¬hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v) address) addrV) publicV

#print axioms native_transcript_chain_address_step70
end PTOP.AspisPrivacyCertificate62
