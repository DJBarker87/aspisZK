import AspisPrivacyCertificate63_70gd
import AspisPrivacyCertificate63_70ga

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisRR.Fixed
open PTOP.ComposeCollision30P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33




/-- The final rho advance at transcriptCoordinateX 114 is unselected at
EVERY physical native occurrence of the published attempt. The original
whole-domain point and all reverse-use exclusions are supplied internally. -/
theorem native_published_rho_end_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k.val,transcriptCoordinateX 114)) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let tc := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
  have replay_native (e : Bytes × State) (member_added : e ∈ transcriptReads10 s0.publicInput g) :
      H e.1 = e.2 ∧ ∃ b ∈ nativeHistory68 s0 store x u, unlabelRead36s b = e := by
    have replay_added : e ∈ replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes)
        (s.data k.val).coins.1 tc tc := by
      change e ∈ transcriptLogX s0.publicInput pub tc ++ _ ++ _ ++ _
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member_added))
    obtain ⟨faithful_added,original_added⟩ := native_replay63 s store H k.val pub published_added e replay_added
    exact ⟨faithful_added,List.mem_map.mp original_added⟩
  have replay_domain (e : Bytes × State) (member_added : e ∈ transcriptReads10 s0.publicInput g)
      (kind : Kind35) (shape_added : Shape35 s0.publicInput.pubBytes.length kind e.1)
      (whole_added : wholeKind35 kind = some .transcriptState) :
      e.1 ∈ sourceWhole35 s store (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) := by
    obtain ⟨_,b,read_b,pair_b⟩ := replay_native e member_added
    have domain_b := native_classified_domain70 s0 store x u b read_b kind .transcriptState
      (by rw [show b.1.2 = e.1 from congrArg Prod.fst pair_b]; exact shape_added) whole_added
    rwa [show b.1.2 = e.1 from congrArg Prod.fst pair_b] at domain_b
  let absorb : Bytes := (OpeningFrame5.absorb (rhoRow10 g).before 32 []).address
  have absorb_member : (absorb,g.answer10 112) ∈ transcriptReads10 s0.publicInput g := by
    have inner : (absorb,g.answer10 112) ∈ (rhoRow10 g).reads := List.mem_cons_self
    simp only [transcriptReads10,List.mem_append]
    tauto
  have advance_member := (rho_phases_replay70 s0.publicInput g).2
  have absorb_value := (replay_native _ absorb_member).1
  have advance_value := (replay_native _ advance_member).1
  let p : RhoEndPoint70 H s store (sourceWhole35 s store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))) :=
    ⟨absorb,source_opening_shape35 _ _ 32 [] (by omega) (by omega) rfl,
      replay_domain _ absorb_member .open32 (source_opening_shape35 _ _ 32 [] (by omega) (by omega) rfl) rfl,
      by rw [absorb_value]
         exact replay_domain _ advance_member .advance (advance_shape35 _ _) rfl⟩
  have end_value : H (rhoEndAddress70 p) = g.answer10 114 := by
    change H (advanceInput (H absorb)) = g.answer10 114
    rw [absorb_value]
    exact advance_value
  have reader_added := nativeReader_index70 s0 store x u i.val a read_added
  rw [coordinate_added] at reader_added
  have answer_added : a.2 = g.answer10 114 := reader_added.symm.trans
    (transcript_answer_coordinate70 pub tc 114 (by omega)).symm
  intro selected_added
  exact native_rho_end_value_unselected70 s0 store publish0 x u guard_added c2width_added good_added i p
    (end_value.trans (answer_added.symm.trans (native_selected_value70 s0 store publish0 x u i a read_added selected_added)))
    selected_added

#print axioms native_published_rho_end_unselected70
end PTOP.AspisPrivacyCertificate62
