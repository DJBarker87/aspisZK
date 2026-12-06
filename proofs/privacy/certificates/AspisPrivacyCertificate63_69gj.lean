import AspisPrivacyCertificate62ac
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
/-- A symbolic labelled reader compares only answers of its requested
label. ADDED labels_added and answers_added are explicit local relations;
no label-uniqueness or equality of other answers is required. -/
theorem readLabel_indexed_pair69 {E F L B : Type} (default : B) (key : L)
    (label : E → L) (label' : F → L) (value : E → B) (value' : F → B)
    (left : List E) (right : List F)
    (labels_added : left.map label = right.map label')
    (answers_added : ∀ (i : Nat) (a : E) (b : F), left[i]? = some a →
      right[i]? = some b → label a = key → value a = value' b) :
    readLabel62 default label value left key = readLabel62 default label' value' right key := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons b bs => simp at labels_added
  | cons a rest ih =>
    cases right with
    | nil => simp at labels_added
    | cons b bs =>
      have head_tail_added := List.cons.inj labels_added
      by_cases hit_added : label a = key
      · have right_hit_added : label' b = key := head_tail_added.1.symm.trans hit_added
        have answer_added := answers_added 0 a b rfl rfl hit_added
        simp only [readLabel62,List.find?_cons,hit_added,right_hit_added,decide_true,if_true,
          Option.map_some,Option.getD_some,answer_added]
      · have right_miss_added : label' b ≠ key := fun h => hit_added (head_tail_added.1.trans h)
        have tails_added := ih bs head_tail_added.2 (by
          intro i c d left_added right_added label_added
          exact answers_added (i+1) c d left_added right_added label_added)
        simpa [readLabel62,hit_added,right_miss_added] using tails_added
#print axioms readLabel_indexed_pair69
end PTOP.AspisPrivacyCertificate62
