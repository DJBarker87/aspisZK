import GuardBridgeEarlySuffix2

/-! Exact prefix/suffix factorization of the MLE basis and the scalar linear
form, before specialization to the ten-variable source weight table. -/
noncomputable section
namespace PTOP.GuardBridgeEarlySplit
open PTOP.EarlyRows PTOP.GuardBridgeEarlyDelta2 PTOP.GuardBridgeEarlySuffix2
open scoped BigOperators
variable {F : Type*} [Field F]

def linearForm {n : Nat} (w : Fin n → F) (x : List F) : F :=
  ∑ i : Fin n, w i*x.getD i.val 0

theorem rowWeight_append {p q : Nat} (left : Fin p → Bool) (right : Fin q → Bool)
    (x y : List F) (AddedPrefixLength : x.length=p) :
    rowWeight (Fin.append left right) (x++y) = rowWeight left x*rowWeight right y := by
  unfold rowWeight
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [List.getD,List.getElem?_append,AddedPrefixLength,i.isLt]
  · apply Finset.prod_congr rfl
    intro i _
    have h : ¬ p+i.val<p := by omega
    simp [List.getD,List.getElem?_append,AddedPrefixLength,h]

theorem linearForm_cons {n : Nat} (w : Fin (n+1) → F) (z : F) (s : List F) :
    linearForm w (z::s) = w 0*z+linearForm (fun i => w i.succ) s := by
  simp [linearForm,Fin.sum_univ_succ,List.getD]

theorem linearForm_append {p q : Nat} (left : Fin p → F) (right : Fin q → F)
    (x y : List F) (AddedPrefixLength : x.length=p) :
    linearForm (Fin.append left right) (x++y) = linearForm left x+linearForm right y := by
  unfold linearForm
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [List.getD,List.getElem?_append,AddedPrefixLength,i.isLt]
  · apply Finset.sum_congr rfl
    intro i _
    have h : ¬ p+i.val<p := by omega
    simp [List.getD,List.getElem?_append,AddedPrefixLength,h]

/-- The Boolean suffix sum in an arbitrary weighted delta round contracts
to its one physical suffix. The named added input is only the prefix length. -/
theorem cube_round_delta {p q : Nat} (left : Fin p → Bool) (bit : Bool)
    (right : Fin q → Bool) (x : List F) (X : F) (g : List F → F)
    (AddedPrefixLength : x.length=p) :
    cube q (fun s => rowWeight (Fin.append left (Fin.cons bit right)) (x++X::s)*
      g (x++X::s)) =
      rowWeight left x*(if bit then X else 1-X)*g (x++X::booleanPoint right) := by
  have h : (fun s => rowWeight (Fin.append left (Fin.cons bit right)) (x++X::s)*
      g (x++X::s)) = fun s => (rowWeight left x*(if bit then X else 1-X))*
      (rowWeight right s*g (x++X::s)) := by
    funext s
    rw [rowWeight_append left (Fin.cons bit right) x (X::s) AddedPrefixLength,
      rowWeight_cons]
    simp only [Fin.cons_zero,Fin.cons_succ]
    ring
  rw [h,cube_mul,cube_weighted]

#print axioms rowWeight_append
#print axioms linearForm_cons
#print axioms linearForm_append
#print axioms cube_round_delta
end PTOP.GuardBridgeEarlySplit
