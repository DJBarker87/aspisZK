import GuardModelDSemanticSplit

/-! G2 authored D vector has positive-degree entries only in rounds 8 and 9.
This derives its sparsity before any producer or concrete evaluation. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardBridgeEarlyFlatten3
open scoped BigOperators

 theorem semantic_d_round {Ch : Type} (c : Public Ch) (row : Nat)
    (i : Fin 10) (k : Fin 27) :
    semantics c 28 row (roundIndex i k) =
      (if i.val=8 then (if tau (k.val+1)=row then (1 : QM31) else 0)*2 else 0)+
      (if i.val=9 then (if tau (28+(k.val+1))=row then 1 else 0) else 0) := by
  have h0 : (roundIndex i k).val≠0 := by simp only [roundIndex]; omega
  rw [semantic_d_split]
  simp only [if_neg h0]
  change (∑ j : Fin 28,
    ((if tau j.val=row then
      if 0<j.val ∧ 1+27*i.val+k.val=1+27*8+j.val-1 then 2 else 0 else 0)+
    (if tau (28+j.val)=row then
      if 0<j.val ∧ 1+27*i.val+k.val=1+27*9+j.val-1 then 1 else 0 else 0))) = _
  calc
    _ = (∑ j : Fin 28,
      if 0<j.val ∧ 1+27*i.val+k.val=1+27*8+j.val-1
        then (if tau j.val=row then (1 : QM31) else 0)*2 else 0)+
      (∑ j : Fin 28,
      if 0<j.val ∧ 1+27*i.val+k.val=1+27*9+j.val-1
        then (if tau (28+j.val)=row then (1 : QM31) else 0)*1 else 0) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> simp_all
    _ = _ := by
      have ha := d_block_round_sum (0 : Fin 2) i k
        (fun j => if tau j.val=row then (1 : QM31) else 0) 2
      have hb := d_block_round_sum (1 : Fin 2) i k
        (fun j => if tau (28+j.val)=row then (1 : QM31) else 0) 1
      simpa only [Fin.val_zero,Fin.val_one,Nat.add_zero,Nat.reduceAdd,mul_one] using
        congrArg₂ (fun a b : QM31 => a+b) ha hb

#print axioms semantic_d_round
end PTOP.GuardModel
