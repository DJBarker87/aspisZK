import AspisPrivacyCertificate63_70hf

namespace PTOP.AspisPrivacyCertificate62
set_option autoImplicit false

/-- Pure physical-index core: unique labels determine a read's position.
This applies to the whole labelled history, independently of transcript family. -/
theorem chain_label_index_unique70 {A L : Type} (label : A → L)
    (history : List A) (unique_added : (history.map label).Nodup)
    (i j : Nat) (a b : A) (left_added : history[i]? = some a)
    (right_added : history[j]? = some b) (label_added : label a = label b) : i = j := by
  induction history generalizing i j with
  | nil => simp at left_added
  | cons h tail ih =>
    have unique_tail := (List.nodup_cons.mp unique_added).2
    have absent := (List.nodup_cons.mp unique_added).1
    cases i with
    | zero =>
      have ha : h = a := by simpa only [List.getElem?_cons_zero,Option.some.injEq] using left_added
      subst a
      cases j with
      | zero => rfl
      | succ j =>
        have hb : tail[j]? = some b := by simpa only [List.getElem?_cons_succ] using right_added
        apply False.elim
        apply absent
        rw [label_added]
        exact List.mem_map.mpr ⟨b,List.mem_of_getElem? hb,rfl⟩
    | succ i =>
      have ha : tail[i]? = some a := by simpa only [List.getElem?_cons_succ] using left_added
      cases j with
      | zero =>
        have hb : h = b := by simpa only [List.getElem?_cons_zero,Option.some.injEq] using right_added
        subst b
        apply False.elim
        apply absent
        rw [← label_added]
        exact List.mem_map.mpr ⟨a,List.mem_of_getElem? ha,rfl⟩
      | succ j =>
        have hb : tail[j]? = some b := by simpa only [List.getElem?_cons_succ] using right_added
        exact congrArg Nat.succ (ih unique_tail i j ha hb)

#print axioms chain_label_index_unique70
end PTOP.AspisPrivacyCertificate62
