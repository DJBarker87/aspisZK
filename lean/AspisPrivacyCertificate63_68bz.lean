import AspisPrivacyCertificate63_68by

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Cache consumption depends only on within-run address equality and the
shared-address predicate. Values may differ, and paired addresses need not
be equal. All ADDED antecedents concern the explicit paired log relation. -/
theorem cache_pattern_rel68 (S T : Bytes → Prop) (R : Bytes → Bytes → Prop)
    (alias_added : ∀ a a' b b', R a a' → R b b' → (a = b ↔ a' = b'))
    (shared_added : ∀ a a', R a a' → (S a ↔ T a'))
    (left right : List (Bytes × State))
    (paired_added : List.Forall₂ (fun a b => R a.1 b.1) left right) :
    ∀ (own own' : Table Bytes State),
      (∀ a a', R a a' → (own a = none ↔ own' a' = none)) →
      logConsumed66 S own left = logConsumed66 T own' right := by
  induction paired_added with
  | nil => intro own own' cache_added; rfl
  | @cons a b left right related_added paired_added ih =>
    intro own own' cache_added
    change decide (own a.1 = none ∧ ¬ S a.1) :: _ =
      decide (own' b.1 = none ∧ ¬ T b.1) :: _
    have head_added : decide (own a.1 = none ∧ ¬ S a.1) =
        decide (own' b.1 = none ∧ ¬ T b.1) := by
      congr 1
      exact propext (and_congr (cache_added _ _ related_added)
        (not_congr (shared_added _ _ related_added)))
    rw [head_added]
    congr 1
    apply ih
    intro c d related_tail_added
    have equality_added := alias_added c d a.1 b.1 related_tail_added related_added
    by_cases same_added : c = a.1
    · have same_right_added := equality_added.mp same_added
      simp only [put,same_added,same_right_added,ite_true,Option.some_ne_none,iff_self]
    · have different_right_added : d ≠ b.1 := fun h => same_added (equality_added.mpr h)
      simpa only [put,if_neg same_added,if_neg different_right_added] using
        cache_added c d related_tail_added

theorem cache_pattern_empty68 (S T : Bytes → Prop) (R : Bytes → Bytes → Prop)
    (alias_added : ∀ a a' b b', R a a' → R b b' → (a = b ↔ a' = b'))
    (shared_added : ∀ a a', R a a' → (S a ↔ T a'))
    (left right : List (Bytes × State))
    (paired_added : List.Forall₂ (fun a b => R a.1 b.1) left right) :
    logConsumed66 S (fun _ => none) left = logConsumed66 T (fun _ => none) right :=
  cache_pattern_rel68 S T R alias_added shared_added left right paired_added
    (fun _ => none) (fun _ => none) (fun _ _ _ => Iff.rfl)

#print axioms cache_pattern_rel68
#print axioms cache_pattern_empty68
end PTOP.AspisPrivacyCertificate62
