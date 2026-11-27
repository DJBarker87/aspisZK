import AspisPrivacyCertificate63_69ey
import AspisPrivacyCertificate63_69ew
import AspisPrivacyCertificate63_69dk
import AspisPrivacyCertificate63_69dl
import AspisPrivacyCertificate63_69dd
import AspisPrivacyCertificate63_69dm
import AspisPrivacyCertificate63_69du
import AspisPrivacyCertificate63_69dx
import AspisPrivacyCertificate63_69ea
import AspisPrivacyCertificate63_69eb

import AspisPrivacyCertificate63_69em
import AspisPrivacyCertificate63_69en
import AspisPrivacyCertificate63_69eo
import AspisPrivacyCertificate63_69ef

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35 attempt33

/-- Whole native control from ONLY the displayed local suffix-label
comparison. Attempt attachment and equal starting offsets are supplied by
retry-prefix induction, not retained as whole-call premises. This is a
conditional control helper; ADDED suffix_added is still OPEN. -/
theorem native_history_labels_of_after69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (suffix_added : ∀ (k : Nat) (st st' : Store)
      (before after before' after' : List ((Occurrence33 × Bytes) × State)),
      Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k st →
      Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 8 0 store k st' →
      nativeHistory68 s0 store x u = before ++
        (eval (nativeLabelHash36s (nativeHash68 s0 store x u)) (attempt33 (withCoins50 s0 (jointCoins62 u)) k st)).1 ++ after →
      nativeHistory68 s0 store x v = before' ++
        (eval (nativeLabelHash36s (nativeHash68 s0 store x v)) (attempt33 (withCoins50 s0 (jointCoins62 v)) k st')).1 ++ after' →
      before.length = before'.length →
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (labelledAfter36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k st)).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
        (labelledAfter36s (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) k st')).1.map (fun e => e.1.1)) :
    (nativeHistory68 s0 store x u).map (fun e => e.1.1) =
      (nativeHistory68 s0 store x v).map (fun e => e.1.1) := by
  let H := nativeHash68 s0 store x u
  let H' := nativeHash68 s0 store x v
  let s := withCoins50 s0 (jointCoins62 u)
  let s' := withCoins50 s0 (jointCoins62 v)
  let P := fun n k st st' => n+k=8 ∧ (n=0 ∨
    Reached35 H s 8 0 store k st ∧ Reached35 H' s' 8 0 store k st')
  have left_whole_added : nativeHistory68 s0 store x u =
      (eval (nativeLabelHash36s H) (call33 s 8 0 store)).1 := by
    change (eval (nativeLabelHash36s H) (guarded33 s store)).1 = _
    rw [guarded33,if_pos (show publicPrecheck21 s = true from precheck_added)]
  have right_whole_added : nativeHistory68 s0 store x v =
      (eval (nativeLabelHash36s H') (call33 s' 8 0 store)).1 := by
    change (eval (nativeLabelHash36s H') (guarded33 s' store)).1 = _
    rw [guarded33,if_pos (show publicPrecheck21 s' = true from precheck_added)]
  rw [left_whole_added,right_whole_added]
  apply call_labels_from_local69 H H' s s' (nativeHistory68 s0 store x u) (nativeHistory68 s0 store x v) P
      ?_ ?_ ?_ 8 0 store store [] [] ?_ ?_ ?_ rfl
  · intro n k st st' paired_added
    obtain ⟨left_reached_added,right_reached_added⟩ := paired_added.2.resolve_left (by omega)
    exact native_reached_tags_pair69 s0 store x u v k st st' precheck_added class_added
      left_reached_added right_reached_added
  · intro n k st st' why paired_added positive_added left_refused_added right_refused_added
    obtain ⟨left_reached_added,right_reached_added⟩ := paired_added.2.resolve_left (by omega)
    refine ⟨by omega,Or.inr ⟨?_,?_⟩⟩
    · exact reached_next69 H s 8 0 store k st why left_reached_added left_refused_added (by omega)
    · exact reached_next69 H' s' 8 0 store k st' why right_reached_added right_refused_added (by omega)
  · intro n k st st' before before' paired_added left_added right_added offset_added
    obtain ⟨left_reached_added,right_reached_added⟩ := paired_added.2.resolve_left (by omega)
    obtain ⟨after,left_head_added⟩ := call_head_segment69 H s n k st
    obtain ⟨after',right_head_added⟩ := call_head_segment69 H' s' n k st'
    have left_segment_added : nativeHistory68 s0 store x u = before ++
        (eval (nativeLabelHash36s H) (attempt33 s k st)).1 ++ after := by
      rw [left_added,left_head_added,List.append_assoc]
    have right_segment_added : nativeHistory68 s0 store x v = before' ++
        (eval (nativeLabelHash36s H') (attempt33 s' k st')).1 ++ after' := by
      rw [right_added,right_head_added,List.append_assoc]
    apply attempt_labels_from_parts69 H H' s s' k st st'
    · exact native_reached_prelude_labels69 s0 store publish0 x u v guard_added precheck_added c2width_added
        left_good_added right_good_added k st st' left_reached_added right_reached_added
        before after before' after' left_segment_added right_segment_added offset_added class_added overlap_added
    · exact suffix_added k st st' before after before' after' left_reached_added right_reached_added
        left_segment_added right_segment_added offset_added
  · exact ⟨rfl,Or.inr ⟨.here 7 0 store,.here 7 0 store⟩⟩
  · exact left_whole_added
  · exact right_whole_added

#print axioms native_history_labels_of_after69
end PTOP.AspisPrivacyCertificate62
