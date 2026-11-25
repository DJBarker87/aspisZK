import Mathlib.Data.List.Find

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Pure core of the native block/ordinal reader. -/
def readLabel62 {E L B : Type} (default : B) (label : E → L) (value : E → B)
    (es : List E) (l : L) : B :=
  ((es.find? (fun e => decide (label e = l))).map value).getD default

/-- A logged value is recovered when values agree at equal labels.
ADDED `consistent_added` is explicit; membership alone does not imply this. -/
theorem readLabel_mem62 {E L B : Type} (default : B) (label : E → L) (value : E → B)
    (es : List E)
    (consistent_added : ∀ a ∈ es, ∀ b ∈ es, label a = label b → value a = value b)
    (e : E) (member_added : e ∈ es) :
    readLabel62 default label value es (label e) = value e := by
  have found : ∃ a, es.find? (fun a => decide (label a = label e)) = some a := by
    cases h : es.find? (fun a => decide (label a = label e)) with
    | none => exact False.elim ((List.find?_eq_none.mp h) e member_added (by simp))
    | some a => exact ⟨a,rfl⟩
  obtain ⟨a,ha⟩ := found
  have amem := List.mem_of_find?_eq_some ha
  have alab := List.find?_some ha
  have same : label a = label e := by simpa only [decide_eq_true_eq] using alab
  unfold readLabel62
  rw [ha]
  exact consistent_added a amem e member_added same

/-- Pure injectivity of labels within a list. ADDED `labels_added`. -/
theorem label_eq_of_nodup62 {E L : Type} (label : E → L) (es : List E)
    (labels_added : (es.map label).Nodup) (a b : E) (ha : a ∈ es) (hb : b ∈ es)
    (same_added : label a = label b) : a = b := by
  induction es with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at labels_added
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact False.elim (labels_added.1 (List.mem_map.mpr ⟨b,hb,same_added.symm⟩))
    · exact False.elim (labels_added.1 (List.mem_map.mpr ⟨a,ha,same_added⟩))
    · exact ih labels_added.2 ha hb

/-- Label uniqueness supplies consistency. ADDED `labels_added` names the
remaining trace invariant, without a collision-freedom hypothesis. -/
theorem readLabel_nodup62 {E L B : Type} (default : B) (label : E → L) (value : E → B)
    (es : List E) (labels_added : (es.map label).Nodup) (e : E) (member_added : e ∈ es) :
    readLabel62 default label value es (label e) = value e := by
  apply readLabel_mem62 default label value es _ e member_added
  intro a ha b hb same
  exact congrArg value (label_eq_of_nodup62 label es labels_added a b ha hb same)

#print axioms label_eq_of_nodup62
#print axioms readLabel_mem62
#print axioms readLabel_nodup62
end PTOP.AspisPrivacyCertificate62
