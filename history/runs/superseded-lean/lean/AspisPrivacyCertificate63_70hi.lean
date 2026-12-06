import AspisPrivacyCertificate63_70hh

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open AspisRR.Fixed
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P PTOP.ComposeChallenge40P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Every step of the single chain has its EXACT original native label.
Three symbolic block endpoint bounds supply all 115 slots at once. No Good,
stability, output equality, index alignment or unselection premise is used. -/
theorem native_published_chain_coordinate70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub) :
    ∃ target : Store,
      Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target ∧
    ∀ t : Fin 115, ∃ (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State),
      (nativeHistory68 s0 store x u)[i.val]? = some a ∧
      a.1.1 = (k.val,transcriptCoordinateX t.val) ∧
      (nativeAfterBlock36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k.val target
        (transcriptCoordinateX t.val).1)[(transcriptCoordinateX t.val).2]? = some (a.1.2,a.2) ∧
      a.2 = (⟨pub,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val)⟩ : GamePublication).answer10 t.val := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck,target,reached,⟨stage⟩⟩ := native_published_stage63 s store H k.val pub published_added
  have variant : (attemptData7 (backbone21 s).data k.val target).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1
  have prefixEnd := semantic_later_slotsX H s k.val target pub stage 12 (by omega) (⟨2,by omega⟩ : Fin 3)
  have prefixBound : B40+43 < (nativeAfterBlock36s H s k.val target .prefixTranscript).length := by
    change B40+43 < (sourceTranscript36s H s k.val target).1.length
    have b := (List.getElem?_eq_some_iff.mp prefixEnd).1
    simpa only [Fin.isValue,show B40+5+3*12+2 = B40+43 by omega] using b
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k.val target)
    (attemptData7 (backbone21 s).data k.val target) stage.ready stage.sem stage.sc stage.circ
    stage.accepted stage.semantic stage.body_cut stage.sumcheck stage.circle
  have scLength : stage.sc.rows.length = 10 := by
    have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
    simpa only [cut,sumCount4] using count
  have circRows := congrArg CircleResult4.rows hcirc
  rw [circleCode_eval] at circRows
  have circLength : stage.circ.rows.length = 2 := by rw [circRows]; rfl
  have arithmeticLength : (nativeAfterBlock36s H s k.val target .arithmetic).length = 36 := by
    change (sourceArithmetic36s H s k.val target).1.length = 36
    rw [stage_arithmetic_rowsX H s k.val target pub stage,
      flatMap_const_lengthX _ _ 3 (fun _ => rfl),List.length_append,scLength,circLength]
  obtain ⟨b,qr,start,first,salts,tree,second,query,before,pairs,qlen,payload,accepted⟩ :=
    opening_query_receiptX H s k.val target pub stage variant
  obtain ⟨rho,rhoSeen,_,_,_⟩ := native_stage_rho63 H s store precheck k.val target reached pub stage
  have rhoSlot := opening_rho_slotX H s k.val target pub stage b qr rho start first salts tree second query qlen rhoSeen
    (⟨2,by omega⟩ : Fin 3)
  have rhoRead : rho.reads[2]? = some (advanceInput rho.absorbed,rho.advanced) := rfl
  rw [rhoRead] at rhoSlot
  have openingBound : B40+31 < (nativeAfterBlock36s H s k.val target .opening).length := by
    change B40+31 < (sourceOpening36s H s k.val target).1.length
    have b := (List.getElem?_eq_some_iff.mp rhoSlot).1
    simpa only [Fin.isValue,show B40+29+2 = B40+31 by omega] using b
  refine ⟨target,reached,?_⟩
  intro t
  have bounds :
      ((transcriptCoordinateX t.val).1 = .prefixTranscript ∧ (transcriptCoordinateX t.val).2 ≤ B40+43) ∨
      ((transcriptCoordinateX t.val).1 = .arithmetic ∧ (transcriptCoordinateX t.val).2 < 36) ∨
      ((transcriptCoordinateX t.val).1 = .opening ∧ (transcriptCoordinateX t.val).2 ≤ B40+31) := by
    have tb := t.isLt
    have aa := A40_eq
    have bb := B40_eq
    by_cases zero : t.val = 0
    · simp only [transcriptCoordinateX,if_pos zero,Prod.fst,Prod.snd]
      exact Or.inl ⟨trivial,by omega⟩
    by_cases semantic : t.val ≤ 81
    · by_cases prefix_case : (t.val-1)/3 < 15
      · simp only [transcriptCoordinateX,if_neg zero,if_pos semantic,if_pos prefix_case,Prod.fst,Prod.snd]
        apply Or.inl
        constructor
        · trivial
        · unfold posPrefix40
          split_ifs <;> omega
      · simp only [transcriptCoordinateX,if_neg zero,if_pos semantic,if_neg prefix_case,Prod.fst,Prod.snd]
        exact Or.inr (Or.inl ⟨trivial,by omega⟩)
    by_cases start : t.val = 82
    · simp only [transcriptCoordinateX,if_neg zero,if_neg semantic,if_pos start,Prod.fst,Prod.snd]
      exact Or.inr (Or.inr ⟨trivial,by omega⟩)
    · apply Or.inr; apply Or.inr
      simp only [transcriptCoordinateX,if_neg zero,if_neg semantic,if_neg start]
      split_ifs <;> dsimp only <;> constructor <;> first | trivial | omega
  have block : (transcriptCoordinateX t.val).1 = .prefixTranscript ∨
      (transcriptCoordinateX t.val).1 = .arithmetic ∨ (transcriptCoordinateX t.val).1 = .opening := by
    rcases bounds with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have slotBound : (transcriptCoordinateX t.val).2 <
      (nativeAfterBlock36s H s k.val target (transcriptCoordinateX t.val).1).length := by
    rcases bounds with ⟨block,index⟩ | ⟨block,index⟩ | ⟨block,index⟩
    · rw [block]; exact lt_of_le_of_lt index prefixBound
    · rw [block,arithmeticLength]; exact index
    · rw [block]; exact lt_of_le_of_lt index openingBound
  let e := (nativeAfterBlock36s H s k.val target (transcriptCoordinateX t.val).1)[(transcriptCoordinateX t.val).2]'slotBound
  have slot : (nativeAfterBlock36s H s k.val target (transcriptCoordinateX t.val).1)[(transcriptCoordinateX t.val).2]? = some e :=
    List.getElem?_eq_getElem slotBound
  obtain ⟨⟨i,hi⟩,value⟩ := native_after_slot70 s0 store x u k.val target precheck reached
    (transcriptCoordinateX t.val).1 block (transcriptCoordinateX t.val).2 e slot
  refine ⟨i,_,hi,rfl,slot,?_⟩
  exact value.symm.trans (transcript_answer_coordinateX pub _ t.val t.isLt).symm

#print axioms native_published_chain_coordinate70
end PTOP.AspisPrivacyCertificate62
