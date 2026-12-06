import AspisPrivacyCertificate63_68cc
import AspisPrivacyCertificate63_69cu

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Only draws at controlled addresses are compared. Cached occurrences
carry no new tape constraint. This is a local relational predicate, not a row. -/
def controlledDraws69 (P : Bytes → Prop) (S : Bytes → Prop) (U V : Nat → State) :
    Table Bytes State → Nat → List (Bytes × State) → Prop
  | _, _, [] => True
  | own, i, a :: rest =>
    (P a.1 → own a.1 = none → ¬S a.1 → U i = V i) ∧
      controlledDraws69 P S U V (put own a.1 a.2) (i+1) rest

/-- Producer-aware comparison of ONLY controlled answers. ADDED facts are
within-run alias/shared relations, shared values, paired logs, initial
controlled caches, fits and controlled fresh draws. Selected answers and
unrelated physical cached-slot draws need not agree. -/
theorem fitting_answers_controlled69 (S T : Bytes → Prop) (H H' : Hash) (U V : Nat → State)
    (P : Bytes → Prop) (R : Bytes → Bytes → Prop)
    (alias_added : ∀ a a' b b', R a a' → R b b' → (a = b ↔ a' = b'))
    (shared_added : ∀ a a', R a a' → (S a ↔ T a'))
    (shared_value_added : ∀ a a', R a a' → P a → S a → H a = H' a')
    (left right : List (Bytes × State))
    (paired_added : List.Forall₂ (fun a b => R a.1 b.1) left right) :
    ∀ (own own' : Table Bytes State) (i : Nat),
      (∀ a a', R a a' → P a → own a = own' a') →
      memoFits64 S H U own i left → memoFits64 T H' V own' i right →
      controlledDraws69 P S U V own i left →
      List.Forall₂ (fun a b => P a.1 → a.2 = b.2) left right := by
  induction paired_added with
  | nil => intro own own' i cache_added fits_left_added fits_right_added draws_added; exact .nil
  | @cons a b left right related_added paired_added ih =>
    intro own own' i cache_added fits_left_added fits_right_added draws_added
    have answer_added (control_added : P a.1) : a.2 = b.2 := by
      have caches_added := cache_added _ _ related_added control_added
      have left_added := fits_left_added.1
      have right_added := fits_right_added.1
      cases cache_value_added : own a.1 with
      | some value =>
        have right_cache_added : own' b.1 = some value := caches_added.symm.trans cache_value_added
        exact getD_some_pair69 _ _ value _ _ _ _ cache_value_added right_cache_added left_added right_added
      | none =>
        have right_cache_added : own' b.1 = none := caches_added.symm.trans cache_value_added
        have fallback_added : (if S a.1 then H a.1 else U i) = (if T b.1 then H' b.1 else V i) := by
          by_cases shared_left_added : S a.1
          · rw [if_pos shared_left_added,if_pos ((shared_added _ _ related_added).mp shared_left_added)]
            exact shared_value_added _ _ related_added control_added shared_left_added
          · rw [if_neg shared_left_added,if_neg (fun h => shared_left_added ((shared_added _ _ related_added).mpr h))]
            exact draws_added.1 control_added cache_value_added shared_left_added
        rw [cache_value_added,Option.getD_none] at left_added
        rw [right_cache_added,Option.getD_none] at right_added
        exact left_added.symm.trans (fallback_added.trans right_added)
    refine .cons answer_added (ih (put own a.1 a.2) (put own' b.1 b.2) (i+1) ?_
      fits_left_added.2 fits_right_added.2 draws_added.2)
    intro c d related_tail_added control_added
    have equality_added := alias_added c d a.1 b.1 related_tail_added related_added
    by_cases same_added : c = a.1
    · have same_right_added := equality_added.mp same_added
      have head_control_added : P a.1 := same_added ▸ control_added
      simp only [put,same_added,same_right_added,ite_true,answer_added head_control_added]
    · have different_right_added : d ≠ b.1 := fun h => same_added (equality_added.mpr h)
      simpa only [put,if_neg same_added,if_neg different_right_added] using
        cache_added c d related_tail_added control_added

#print axioms fitting_answers_controlled69
end PTOP.AspisPrivacyCertificate62
