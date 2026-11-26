import AspisPrivacyCertificate63_68cb

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Matching label lists pair every original member, without assuming
anything about its address or answer. -/
theorem map_pair_members68 {A B K : Type} (f : A → K) (g : B → K)
    (left : List A) (right : List B) (labels_added : left.map f = right.map g) :
    List.Forall₂ (fun a b => a ∈ left ∧ b ∈ right ∧ f a = g b) left right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact .nil
    | cons b bs => simp at labels_added
  | cons a tail ih =>
    cases right with
    | nil => simp at labels_added
    | cons b bs =>
      have head_tail_added := List.cons.inj labels_added
      exact .cons ⟨by simp,by simp,head_tail_added.1⟩
        ((ih bs head_tail_added.2).imp (by
          intro c d related_added
          exact ⟨List.mem_cons_of_mem _ related_added.1,
            List.mem_cons_of_mem _ related_added.2.1,related_added.2.2⟩))

/-- Map a paired relation using a pointwise implication. -/
theorem pair_map68 {A B C D : Type} (R : A → B → Prop) (S : C → D → Prop)
    (f : A → C) (g : B → D) (mapped_added : ∀ a b, R a b → S (f a) (g b))
    {left : List A} {right : List B} (paired_added : List.Forall₂ R left right) :
    List.Forall₂ S (left.map f) (right.map g) := by
  induction paired_added with
  | nil => exact .nil
  | cons related_added paired_added ih => exact .cons (mapped_added _ _ related_added) ih

/-- A relation between addresses induced by paired labelled entries.
Membership is retained so native census lemmas apply to either endpoint. -/
def labelAddressRel68 {L B V : Type} (left right : List ((L × B) × V)) (a b : B) : Prop :=
  ∃ e ∈ left, ∃ f ∈ right, e.1.1 = f.1.1 ∧ e.1.2 = a ∧ f.1.2 = b

theorem labelAddress_pair68 {L B V : Type} (left right : List ((L × B) × V))
    (labels_added : left.map (fun e => e.1.1) = right.map (fun e => e.1.1)) :
    List.Forall₂ (fun a b => labelAddressRel68 left right a.1 b.1)
      (left.map (fun e => (e.1.2,e.2))) (right.map (fun e => (e.1.2,e.2))) := by
  have paired_added := map_pair_members68 (fun e : (L × B) × V => e.1.1)
    (fun e : (L × B) × V => e.1.1) left right labels_added
  exact pair_map68 _ _ _ _ (by
    intro a b related_added
    exact ⟨a,related_added.1,b,related_added.2.1,related_added.2.2,rfl,rfl⟩) paired_added

#print axioms map_pair_members68
#print axioms pair_map68
#print axioms labelAddress_pair68
end PTOP.AspisPrivacyCertificate62
