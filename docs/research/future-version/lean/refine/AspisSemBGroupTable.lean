import AspisSemBCopyKeyPrefix
import AspisSemBOffsets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal

abbrev SemBGroupTable := Array (Array U8 16#usize) 4#usize

def semBGroupCell (a : SemBGroupTable) (g : Fin 4) (l : Fin 16) : U8 :=
  arrayAt (arrayAt a g) l

/-- The nested native setter is a single sparse coordinate update. -/
theorem semB_group_scatter (a : SemBGroupTable) (g : Fin 4) (l : Fin 16) (v : U8) :
    let gi := Usize.ofNat g.val (by have := g.isLt; scalar_tac)
    let li := Usize.ofNat l.val (by have := l.isLt; scalar_tac)
    ∃ out, (do let (row,back) ← Array.index_mut_usize a gi
               let row1 ← Array.update row li v
               .ok (back row1))=.ok out ∧
      ∀ g' l', semBGroupCell out g' l'=if (g',l')=(g,l) then v else semBGroupCell a g' l' := by
  dsimp only
  let gi := Usize.ofNat g.val (by have := g.isLt; scalar_tac)
  let li := Usize.ofNat l.val (by have := l.isLt; scalar_tac)
  have egi : gi.val=g.val := by scalar_tac
  have eli : li.val=l.val := by scalar_tac
  obtain ⟨row1,hr,er⟩ := state_array_update (arrayAt a g) li v (by have := l.isLt; scalar_tac)
  let out := Aeneas.Std.Array.set a gi row1
  refine ⟨out,?_,?_⟩
  · have read : Array.index_usize a gi=.ok (arrayAt a g) := by
      convert array_index_at a gi (by rw [egi]; have := g.isLt; scalar_tac) using 1
      congr 2
    dsimp only [gi] at read
    dsimp only [li] at hr
    simp only [Array.index_mut_usize,read,bind_tc_eq,bind_ok,hr]
    rfl
  · intro g' l'
    dsimp only [semBGroupCell,out]
    rw [semB_array_set]
    by_cases hg : g'=g
    · subst g'
      simp only [egi,ite_true]
      rw [er]
      simp only [eli,Prod.mk.injEq,true_and,Fin.ext_iff]

    · have hv : g'.val≠g.val := fun h => hg (Fin.ext h)
      simp only [egi,if_neg hv]
      simp only [Prod.mk.injEq,hg,false_and,ite_false]

/-- Pure sparse invariant for the group table builder. -/
def SemBGroupPrefix (a : SemBGroupTable) (processed : Nat) : Prop :=
  ∀ g l, semBGroupCell a g l=semBKeyPrefix semBGroupKey processed (g,l)

#check semB_group_scatter
#print axioms semB_group_scatter
end AspisRefine.Semantic
