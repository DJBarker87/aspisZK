import Mathlib.Tactic

/-! Fixed-width pair cancellation, independent of every protocol trailer. -/
namespace PTOP.ContextPrefixS5

theorem pair_of_frame_eq {A : Type} (leading trailer a b c d : List A)
    (width : a.length = c.length)
    (h : leading ++ (a ++ b) ++ trailer = leading ++ (c ++ d) ++ trailer) :
    a = c ∧ b = d := by
  have tail : a ++ b = c ++ d :=
    List.append_cancel_left (List.append_cancel_right h)
  have ht := congrArg (List.take a.length) tail
  have hd := congrArg (List.drop a.length) tail
  have tk : c.take a.length = c := by rw [width,List.take_length]
  have dr : c.drop a.length = [] := by rw [width,List.drop_length]
  simp only [List.take_append,List.take_length,Nat.sub_self,List.take_zero,
    List.append_nil,tk,show a.length-c.length = 0 by omega] at ht
  simp only [List.drop_append,List.drop_length,Nat.sub_self,List.drop_zero,
    List.nil_append,show a.length-c.length = 0 by omega,dr] at hd
  exact ⟨ht,hd⟩

#check pair_of_frame_eq
#print axioms pair_of_frame_eq
end PTOP.ContextPrefixS5
