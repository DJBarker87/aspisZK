import AspisPrivacyCertificate63_68bz

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Fitting paired logs with the same tape have equal answers when their
within-run equality patterns and shared answers match. Cached occurrences
are compared via the relation on their producer cache. No cross-run answer
agreement is an ADDED premise. -/
theorem fitting_answers_rel68 (S T : Bytes → Prop) (H H' : Hash) (U : Nat → State)
    (R : Bytes → Bytes → Prop)
    (alias_added : ∀ a a' b b', R a a' → R b b' → (a = b ↔ a' = b'))
    (shared_added : ∀ a a', R a a' → (S a ↔ T a'))
    (shared_value_added : ∀ a a', R a a' → S a → H a = H' a')
    (left right : List (Bytes × State))
    (paired_added : List.Forall₂ (fun a b => R a.1 b.1) left right) :
    ∀ (own own' : Table Bytes State) (i : Nat),
      (∀ a a', R a a' → own a = own' a') →
      memoFits64 S H U own i left → memoFits64 T H' U own' i right →
      left.map Prod.snd = right.map Prod.snd := by
  induction paired_added with
  | nil => intro own own' i cache_added fits_left_added fits_right_added; rfl
  | @cons a b left right related_added paired_added ih =>
    intro own own' i cache_added fits_left_added fits_right_added
    have fallback_added : (if S a.1 then H a.1 else U i) =
        (if T b.1 then H' b.1 else U i) := by
      by_cases shared_left_added : S a.1
      · rw [if_pos shared_left_added,if_pos ((shared_added _ _ related_added).mp shared_left_added)]
        exact shared_value_added _ _ related_added shared_left_added
      · rw [if_neg shared_left_added,if_neg (fun h => shared_left_added ((shared_added _ _ related_added).mpr h))]
    have answer_added : a.2 = b.2 := by
      have left_added := fits_left_added.1
      have right_added := fits_right_added.1
      rw [cache_added _ _ related_added,fallback_added] at left_added
      exact left_added.symm.trans right_added
    simp only [List.map_cons]
    rw [answer_added]
    congr 1
    apply ih (put own a.1 a.2) (put own' b.1 b.2) (i+1) _ fits_left_added.2 fits_right_added.2
    intro c d related_tail_added
    have equality_added := alias_added c d a.1 b.1 related_tail_added related_added
    by_cases same_added : c = a.1
    · have same_right_added := equality_added.mp same_added
      simp only [put,same_added,same_right_added,ite_true,answer_added]
    · have different_right_added : d ≠ b.1 := fun h => same_added (equality_added.mpr h)
      simpa only [put,if_neg same_added,if_neg different_right_added] using
        cache_added c d related_tail_added

#print axioms fitting_answers_rel68
end PTOP.AspisPrivacyCertificate62
