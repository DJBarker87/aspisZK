import AspisPrivacyCertificate63_68ce
import AspisPrivacyCertificate63_68cc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] sourceHash35 guarded33 sim62

/-- On Good/distinct endpoints, matching chronological labels suffices for
cache-pattern equality. Literal address equality is never required. The
ADDED labels fact remains a local run-comparison obligation. -/
theorem native_label_cache68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_left_added : Good65 s0 store publish0 Dc67 x u)
    (good_right_added : Good65 s0 store publish0 Dc67 x v)
    (labels_added : (nativeHistory68 s0 store x u).map (fun e => e.1.1) =
      (nativeHistory68 s0 store x v).map (fun e => e.1.1)) :
    logConsumed66 (fun a => a = s0.publicInput.pubBytes) (fun _ => none)
        (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 =
      logConsumed66 (fun a => a = s0.publicInput.pubBytes) (fun _ => none)
        (sim62 s0 store publish0 (sharedHash62 s0 store x) v).1 := by
  obtain ⟨alias_added,shared_added⟩ := native_label_relation68 s0 store publish0 x u v
    guard_added precheck_added c2width_added good_left_added good_right_added
  rw [sim_native_history68,sim_native_history68]
  exact cache_pattern_empty68 _ _ _ alias_added shared_added _ _
    (labelAddress_pair68 _ _ labels_added)

/-- Matching native labels and tape coordinates also determine all answers,
including cached rereads through their producers. Equal outputs are not an
ADDED premise. This lemma does not itself prove the label comparison. -/
theorem native_label_answers68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_left_added : Good65 s0 store publish0 Dc67 x u)
    (good_right_added : Good65 s0 store publish0 Dc67 x v)
    (labels_added : (nativeHistory68 s0 store x u).map (fun e => e.1.1) =
      (nativeHistory68 s0 store x v).map (fun e => e.1.1))
    (tape_added : ∀ i : Fin 28423216, u (.inl i) = v (.inl i)) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1.map Prod.snd =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).1.map Prod.snd := by
  obtain ⟨alias_added,shared_added⟩ := native_label_relation68 s0 store publish0 x u v
    guard_added precheck_added c2width_added good_left_added good_right_added
  have tape_equal_added : tapeOf58 u = tapeOf58 v := by
    funext i
    unfold tapeOf58
    split
    · exact tape_added _
    · rfl
  have left_fits_added := sim_log_fits68 s0 store publish0 (sharedHash62 s0 store x) u
  have right_fits_added := sim_log_fits68 s0 store publish0 (sharedHash62 s0 store x) v
  rw [← tape_equal_added] at right_fits_added
  simp only [sim_native_history68] at left_fits_added right_fits_added ⊢
  exact fitting_answers_rel68 _ _ _ _ _ _ alias_added shared_added
    (by
      intro a b related_added shared_left_added
      have shared_right_added := (shared_added a b related_added).mp shared_left_added
      rw [shared_left_added,shared_right_added])
    _ _ (labelAddress_pair68 _ _ labels_added) (fun _ => none) (fun _ => none) 0
    (by intro a b related_added; rfl) left_fits_added right_fits_added

#print axioms native_label_cache68
#print axioms native_label_answers68
end PTOP.AspisPrivacyCertificate62
