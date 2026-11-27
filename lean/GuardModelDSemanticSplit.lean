import GuardModelDefs
import GuardBridgeEarlyFlatten3

/-! G2 D semantic sparsity: split the 56 authored slots into two blocks.
Indices stay symbolic; no source cube or rank is evaluated. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardBridgeEarlyFlatten3
open scoped BigOperators

 theorem semantic_d_split {Ch : Type} (c : Public Ch) (row : Nat) (coord : Fin 271) :
    semantics c 28 row coord =
      ∑ j : Fin 28,
        ((if tau j.val=row then
          if coord.val=0 then (if j.val=0 then (1024 : QM31) else 512)
          else if 0<j.val ∧ coord.val=1+27*8+j.val-1 then 2 else 0 else 0)+
        (if tau (28+j.val)=row then
          if coord.val=0 then (if j.val=0 then (1024 : QM31) else 512)
          else if 0<j.val ∧ coord.val=1+27*9+j.val-1 then 1 else 0 else 0)) := by
  simp only [semantics,ite_true]
  rw [Fin.sum_univ_add (a:=28) (b:=28),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hd : j.val/28=0 := Nat.div_eq_of_lt j.isLt
  have hm : j.val%28=j.val := Nat.mod_eq_of_lt j.isLt
  have hdb : (28+j.val)/28=1 := by omega
  have hmb : (28+j.val)%28=j.val := by omega
  dsimp only [Fin.castAdd,Fin.natAdd]
  simp [hd,hm,hdb,hmb]

 theorem semantic_d_initial_split {Ch : Type} (c : Public Ch) (row : Nat) :
    semantics c 28 row 0 = ∑ j : Fin 28,
      ((if tau j.val=row then (1 : QM31) else 0)+(if tau (28+j.val)=row then 1 else 0))*
        (if j.val=0 then 1024 else 512) := by
  rw [semantic_d_split]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Fin.val_zero,ite_true,add_mul,ite_mul,one_mul,zero_mul]

 theorem d_block_round_sum {F : Type*} [Field F] (b : Fin 2) (i : Fin 10)
    (k : Fin 27) (f : Fin 28 → F) (scale : F) :
    (∑ j : Fin 28, if 0<j.val ∧ 1+27*i.val+k.val=1+27*(8+b.val)+j.val-1
      then f j*scale else 0) =
      if i.val=8+b.val then f ⟨k.val+1,by omega⟩*scale else 0 := by
  classical
  let jstar : Fin 28 := ⟨k.val+1,by omega⟩
  by_cases hi : i.val=8+b.val
  · rw [if_pos hi]
    rw [Finset.sum_eq_single jstar]
    · rw [if_pos (by dsimp [jstar]; omega)]
    · intro j hj hne
      have hn : ¬ (0<j.val ∧ 1+27*i.val+k.val=1+27*(8+b.val)+j.val-1) := by
        intro hc
        apply hne
        apply Fin.ext
        dsimp [jstar]
        omega
      simp only [if_neg hn]
    · simp
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    have hn : ¬ (0<j.val ∧ 1+27*i.val+k.val=1+27*(8+b.val)+j.val-1) := by omega
    simp only [if_neg hn]

#print axioms semantic_d_split
#print axioms semantic_d_initial_split
#print axioms d_block_round_sum
end PTOP.GuardModel
