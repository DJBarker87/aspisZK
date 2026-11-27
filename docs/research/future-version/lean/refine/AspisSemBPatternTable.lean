import AspisSemBGroupTable
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- A generic two-dimensional native sparse scatter, keeping all other cells
symbolic. -/
theorem semB_nested_scatter {α : Type} {n m : Usize} (a : Array (Array α m) n)
    (g : Fin n.val) (l : Fin m.val) (v : α) :
    let gi := Usize.ofNatCore g.val (Nat.lt_trans g.isLt n.hBounds)
    let li := Usize.ofNatCore l.val (Nat.lt_trans l.isLt m.hBounds)
    ∃ out, (do let (row,back) ← Array.index_mut_usize a gi
               let row1 ← Array.update row li v
               .ok (back row1))=.ok out ∧
      ∀ g' l', arrayAt (arrayAt out g') l'=
        if (g',l')=(g,l) then v else arrayAt (arrayAt a g') l' := by
  dsimp only
  let gi := Usize.ofNatCore g.val (Nat.lt_trans g.isLt n.hBounds)
  let li := Usize.ofNatCore l.val (Nat.lt_trans l.isLt m.hBounds)
  have egi : gi.val=g.val := by scalar_tac
  have eli : li.val=l.val := by scalar_tac
  obtain ⟨row1,hr,er⟩ := state_array_update (arrayAt a g) li v (by have := l.isLt; have := m.hBounds; scalar_tac)
  let out := Aeneas.Std.Array.set a gi row1
  refine ⟨out,?_,?_⟩
  · have read : Array.index_usize a gi=.ok (arrayAt a g) := by
      convert array_index_at a gi (by rw [egi]; exact g.isLt) using 1
      congr 2
    dsimp only [gi] at read
    dsimp only [li] at hr
    simp only [Array.index_mut_usize,read,bind_tc_eq,bind_ok,hr]
    rfl
  · intro g' l'
    dsimp only [out]
    rw [semB_array_set]
    by_cases hg : g'=g
    · subst g'
      simp only [egi,ite_true]
      rw [er]
      simp only [eli,Prod.mk.injEq,true_and,Fin.ext_iff]
    · have hv : g'.val≠g.val := fun h => hg (Fin.ext h)
      simp only [egi,if_neg hv,Prod.mk.injEq,hg,false_and,ite_false]

#check semB_nested_scatter
#print axioms semB_nested_scatter
end AspisRefine.Semantic
