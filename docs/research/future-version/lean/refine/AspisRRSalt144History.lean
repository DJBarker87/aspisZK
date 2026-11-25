import AspisRRSalt144Family

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt144
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- Exact finite prefix transport, without reducing the finite enumeration. -/
theorem derivation_prefix_map {N : Nat} (derive : Fin N → Bytes)
    (distinct : Function.Injective derive) (salts : Fin N → State)
    (selected : Fin N) (replacement : State) (rename : Bytes → Bytes)
    (fixed : ∀ i, rename (derive i) = derive i) :
    (List.ofFn (fun i => (derive i, salts i))).map
      (fun av => if av.1 = derive selected then (av.1,replacement)
        else (rename av.1,av.2)) =
      List.ofFn (fun i => (derive i, Function.update salts selected replacement i)) := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  by_cases hi : i = selected
  · subst i
    simp only [ite_true, Function.update_self]
  · have hd : derive i ≠ derive selected := fun eq => hi (distinct eq)
    simp only [ite_eq_right hd, fixed, Function.update_of_ne hi]

/-- Histories are joined at the view interface, without inspecting a tree. -/
theorem history_join (old fresh tree tree' : View Bytes State State)
    (beforeOld beforeNew : List (Bytes × State))
    (change rename : Bytes × State → Bytes × State)
    (ho : old = (beforeOld ++ tree.1, tree.2))
    (hn : fresh = (beforeNew ++ tree'.1, tree'.2))
    (ht : tree' = (tree.1.map rename, tree.2))
    (hp : beforeOld.map change = beforeNew) (hm : tree.1.map change = tree.1.map rename) :
    fresh = (old.1.map change, old.2) := by
  rw [ho, hn, ht]
  simp only [List.map_append, hp, hm]

#print axioms derivation_prefix_map
#print axioms history_join
end AspisRR.RoundSalt144
end
