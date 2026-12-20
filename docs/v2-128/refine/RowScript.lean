import RowChain
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

variable {H : Bytes → Block} {x : Bytes} {i n : ℕ} {st last : Block} {ks : List Bytes}

theorem TaggedChain.size (chain : TaggedChain H x i n st last ks) :
    ks.length = 3*n := by
  induction chain with
  | empty => rfl
  | more _ _ _ _ _ ih => simp [rowLog,ih]; omega

theorem TaggedChain.steps (chain : TaggedChain H x i n st last ks)
    (claims : Bytes) (stops : Stops) (all pre post : List Bytes)
    (order : all = pre ++ ks ++ post) (script : Script all.reverse.length)
    (pos : ∀ r, i ≤ r → r < 27 →
      (script (stageOf r).1 (stageOf r).2).pos.val = pre.length + 3*(r-i)) :
    (List.range' i n).foldlM (step (history H all) script x claims stops) (value st) =
      some (value last) := by
  induction chain generalizing pre with
  | empty => rfl
  | @more row n start last rest lt good can tail ih =>
    let here := rowLog H start x row
    have split : all.reverse = (rest ++ post).reverse ++ here.reverse ++ pre.reverse := by
      simp [order,here,List.reverse_append,List.append_assoc]
    have one := step_tagged H x claims stops start row lt good can all.reverse pre.reverse
      (rest ++ post).reverse split script (by simpa using pos row.val le_rfl lt)
    have remaining := ih (pre ++ here) (by simp [order,here]) (by
      intro r lo hi
      rw [pos r (by omega) hi,List.length_append,show here.length = 3 by rfl]
      omega)
    rw [List.range'_succ,List.foldlM_cons]
    unfold history at *
    rw [one]
    exact remaining

#print axioms TaggedChain.size
#print axioms TaggedChain.steps
end
end V2.Refine
