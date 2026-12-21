import extract5.Blocks

noncomputable section
namespace V2Model.B3Replay.Check
open V2.Sound V2.ZK.P15
open scoped V2.Sound.Concrete

/-- The trace writer absorbs the left child into ten zero lanes. In the
spend relation both children are already present before the first round. -/
theorem checkedNode {s : StateM} {x y z : List ℕ}
    (init : ∀ i : Fin 24, s i.val =
      (if i.val < 14 then ((x.getD i.val 0 + y.getD i.val 0 : ℕ) : M)
        else (x.getD i.val 0 : M)))
    (eq : poseidonBlockNat x y = z) :
    StateMatches (blockState s (fun _ => 0) 11) z := by
  let merged := List.ofFn fun i : Fin 24 =>
    if i.val < 14 then x.getD i.val 0 + y.getD i.val 0 else x.getD i.val 0
  have get (i : Fin 24) : merged.getD i.val 0 =
      if i.val < 14 then x.getD i.val 0 + y.getD i.val 0 else x.getD i.val 0 := by
    unfold merged
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
    rfl
  have same : poseidonBlockNat merged [] = poseidonBlockNat x y := by
    have merge : (List.ofFn fun i : Fin 24 =>
        if i.val < 14 then (merged.getD i.val 0 + ([] : List ℕ).getD i.val 0) % pNat
        else merged.getD i.val 0 % pNat) =
        List.ofFn fun i : Fin 24 =>
          if i.val < 14 then (x.getD i.val 0 + y.getD i.val 0) % pNat
          else x.getD i.val 0 % pNat := by
      apply congrArg List.ofFn
      funext i
      rw [get]; split <;> simp_all only [List.getD_nil, Nat.add_zero]
    unfold poseidonBlockNat
    rw [merge]
  refine checked ?_ (by decide) (same.trans eq)
  intro i
  rw [get, init]
  split <;> rfl

#print axioms checkedNode
end V2Model.B3Replay.Check
