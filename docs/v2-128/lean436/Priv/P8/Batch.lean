import Priv.P8.Offset

noncomputable section
namespace V2.ZK.Concrete
open Sound LinearMap Module
open scoped Classical V2.Sound.Concrete
variable (p : Points)

theorem activeOnly (j : Fin 207) :
    inactive (column (fun k => !inactive k) j) = false := by
  let u := (List.range 1024).filter (fun k => !inactive k)
  have lt : j.val < u.length := j.isLt.trans_eq activeSize.symm
  have e : column (fun k => !inactive k) j = u[j.val] := by
    unfold column
    rw [List.getElem?_eq_getElem lt]; rfl
  rw [e]
  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp (List.getElem_mem lt : u[j.val] ∈ u)).2

attribute [local irreducible] column
theorem activeBalanced (a : V F 414) : balance ((blocks p).active a) = 0 := by
  suffices h : range (restrictCols p activeCol).mulVecLin ≤ ker balance from
    h (mem_range_self _ a)
  rw [Matrix.range_mulVecLin,Submodule.span_le]
  rintro _ ⟨k,rfl⟩
  change balance ((jointMatrix p).col (activeCol k)) = 0
  funext i
  change jointMatrix p ⟨92*i.val,by omega⟩ (activeCol k) = 0
  let j : Fin 207 := ⟨k.val%207,by omega⟩
  have b := (column_spec (fun t => !inactive t) j).1
  have r : (activeCol k).val%1024 = column (fun t => !inactive t) j := by
    simp only [activeCol, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt b
  simp only [jointMatrix,if_pos (show 92*i.val < 276 by omega),r,
    show 92*i.val%92 = 0 by omega,W,if_true,activeOnly,Bool.false_eq_true,if_false,ite_self]

def displacement (q : V G 1024) (a : V F 414) :=
  baseDelta p q + (blocks p).active a

theorem offsetLaw (onto : Function.Surjective (basisPair p)) (q : V G 1024) (a : V F 414) :
    displacement p q a ∈ range (blocks p).whole ∧ balance (displacement p q a) = 0 := by
  obtain ⟨x,hx,eq⟩ := liftFull p onto (residual p q)
  have ident : x = baseDelta p q := faithful p onto (eq.trans (deltaValue p q).symm)
  rw [ident] at hx
  constructor
  · apply Submodule.add_mem _ hx
    rw [Blocks.whole,range_coprod]
    exact Submodule.mem_sup_right (mem_range_self _ a)
  · rw [displacement,map_add,activeBalanced,add_zero]
    funext i
    change baseDelta p q ⟨92*i.val,by omega⟩ = 0
    exact dif_pos (by simp only; omega)

#print axioms activeBalanced
#print axioms offsetLaw
end V2.ZK.Concrete
