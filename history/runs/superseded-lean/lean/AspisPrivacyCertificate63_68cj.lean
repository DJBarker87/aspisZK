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

/-- Fitting is inherited by a chronological prefix. -/
theorem memoFits_prefix68 (S : Bytes → Prop) (H : Hash) (U : Nat → State)
    (left right : List (Bytes × State)) : ∀ own i,
    memoFits64 S H U own i (left ++ right) → memoFits64 S H U own i left := by
  induction left with
  | nil => intro own i fits_added; trivial
  | cons a rest ih =>
    intro own i fits_added
    exact ⟨fits_added.1,ih _ _ fits_added.2⟩

/-- Relations on two labelled prefixes remain valid in their full histories. -/
theorem labelAddress_mono68 {L B V : Type} (left right whole_left whole_right : List ((L × B) × V))
    (left_subset_added : ∀ e ∈ left, e ∈ whole_left)
    (right_subset_added : ∀ e ∈ right, e ∈ whole_right) (a b : B)
    (related_added : labelAddressRel68 left right a b) : labelAddressRel68 whole_left whole_right a b := by
  obtain ⟨e,he,f,hf,labels_added,rfl,rfl⟩ := related_added
  exact ⟨e,left_subset_added e he,f,right_subset_added f hf,labels_added,rfl,rfl⟩

/-- Prefix form of producer-aware native comparison. The sole run-comparison
ADDED facts are literal prefix attachment, label equality and tape agreement;
no answer, cache-pattern or output equality is retained as a premise. -/
theorem native_prefix_pair68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_left_added : Good65 s0 store publish0 Dc67 x u)
    (good_right_added : Good65 s0 store publish0 Dc67 x v)
    (left right : List ((Occurrence33 × Bytes) × State))
    (prefix_left_added : ∃ tail, nativeHistory68 s0 store x u = left ++ tail)
    (prefix_right_added : ∃ tail, nativeHistory68 s0 store x v = right ++ tail)
    (labels_added : left.map (fun e => e.1.1) = right.map (fun e => e.1.1))
    (tape_added : ∀ i : Fin 28427056, u (.inl i) = v (.inl i)) :
    logConsumed66 (fun a => a = s0.publicInput.pubBytes) (fun _ => none) (left.map unlabelRead36s) =
        logConsumed66 (fun a => a = s0.publicInput.pubBytes) (fun _ => none) (right.map unlabelRead36s) ∧
      (left.map unlabelRead36s).map Prod.snd = (right.map unlabelRead36s).map Prod.snd := by
  obtain ⟨tail_left,left_split_added⟩ := prefix_left_added
  obtain ⟨tail_right,right_split_added⟩ := prefix_right_added
  have subset_left_added (e) (member_added : e ∈ left) : e ∈ nativeHistory68 s0 store x u := by
    rw [left_split_added]; exact List.mem_append_left _ member_added
  have subset_right_added (e) (member_added : e ∈ right) : e ∈ nativeHistory68 s0 store x v := by
    rw [right_split_added]; exact List.mem_append_left _ member_added
  have lift_added := labelAddress_mono68 left right _ _ subset_left_added subset_right_added
  obtain ⟨alias_whole_added,shared_whole_added⟩ := native_label_relation68 s0 store publish0 x u v
    guard_added precheck_added c2width_added good_left_added good_right_added
  have alias_added : ∀ a a' b b', labelAddressRel68 left right a a' →
      labelAddressRel68 left right b b' → (a = b ↔ a' = b') := by
    intro a a' b b' ha hb
    exact alias_whole_added _ _ _ _ (lift_added _ _ ha) (lift_added _ _ hb)
  have shared_added : ∀ a a', labelAddressRel68 left right a a' →
      (a = s0.publicInput.pubBytes ↔ a' = s0.publicInput.pubBytes) := by
    intro a b h; exact shared_whole_added _ _ (lift_added _ _ h)
  have paired_added := labelAddress_pair68 left right labels_added
  have tape_equal_added : tapeOf58 u = tapeOf58 v := by
    funext i; unfold tapeOf58; split
    · exact tape_added _
    · rfl
  have left_fits_added := sim_log_fits68 s0 store publish0 (sharedHash62 s0 store x) u
  have right_fits_added := sim_log_fits68 s0 store publish0 (sharedHash62 s0 store x) v
  rw [← tape_equal_added] at right_fits_added
  simp only [sim_native_history68,left_split_added,right_split_added,List.map_append] at left_fits_added right_fits_added
  have prefix_left_fits_added := memoFits_prefix68 _ _ _ _ _ _ _ left_fits_added
  have prefix_right_fits_added := memoFits_prefix68 _ _ _ _ _ _ _ right_fits_added
  refine ⟨cache_pattern_empty68 _ _ _ alias_added shared_added _ _ paired_added,?_⟩
  exact fitting_answers_rel68 _ _ _ _ _ _ alias_added shared_added
    (by
      intro a b related_added shared_left_added
      have shared_right_added := (shared_added a b related_added).mp shared_left_added
      rw [shared_left_added,shared_right_added])
    _ _ paired_added (fun _ => none) (fun _ => none) 0 (by intros; rfl)
    prefix_left_fits_added prefix_right_fits_added

#print axioms memoFits_prefix68
#print axioms labelAddress_mono68
#print axioms native_prefix_pair68
end PTOP.AspisPrivacyCertificate62
