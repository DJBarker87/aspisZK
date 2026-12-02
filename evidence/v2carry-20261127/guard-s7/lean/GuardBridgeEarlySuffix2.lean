import GuardBridgeEarlyDelta2

/-! Boolean suffix contraction for the specification's exact cube and MLE
definitions. This removes the exponential suffix sum of a delta source. -/
noncomputable section
namespace PTOP.GuardBridgeEarlySuffix2
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.GuardBridgeEarlyDelta2
open scoped BigOperators
variable {F : Type*} [Field F]

def booleanPoint {n : Nat} (row : Fin n → Bool) : List F :=
  List.ofFn (fun i => if row i then 1 else 0)

theorem rowWeight_cons {n : Nat} (row : Fin (n+1) → Bool) (z : F) (s : List F) :
    rowWeight row (z::s) =
      (if row 0 then z else 1-z)*rowWeight (fun i => row i.succ) s := by
  simp [rowWeight,Fin.prod_univ_succ,List.getD]

theorem cube_zero (n : Nat) : cube n (fun _ : List F => (0 : F))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube,ih]

theorem cube_weighted (n : Nat) (row : Fin n → Bool) (g : List F → F) :
    cube n (fun s => rowWeight row s*g s) = g (booleanPoint row) := by
  induction n generalizing g with
  | zero => simp [cube,rowWeight,booleanPoint]
  | succ n ih =>
    rw [cube]
    cases h : row 0 <;>
      simp [rowWeight_cons,h,cube_zero,ih,booleanPoint,List.ofFn_succ]

/-- The source's initial mask sum on one cell is its weight at that physical
Boolean row, times the cell value. There is no polynomial premise. -/
theorem cube_mask_single {n : Nat} (w : Fin 29 → List F → F)
    (lane : Fin 29) (row : Fin n → Bool) (v : F) :
    cube n (mask w (Pi.single lane (Pi.single row v))) =
      w lane (booleanPoint row)*v := by
  have h : mask w (Pi.single lane (Pi.single row v)) =
      fun x => v*(rowWeight row x*w lane x) := by
    funext x
    rw [mask_single]
    ring
  rw [h,cube_mul,cube_weighted]
  ring

theorem cube_mask_balanced_single {n : Nat} (w : Fin 29 → List F → F)
    (lane : Fin 29) (pivot row : Fin n → Bool) (I : Finset (Fin n → Bool))
    (AddedDirectionNonpivot : row ≠ pivot) (v : F) :
    cube n (mask w (balanceColumnsAt pivot I (Pi.single lane (Pi.single row v)))) =
      (w lane (booleanPoint row) - if row ∈ I then w lane (booleanPoint pivot) else 0)*v := by
  classical
  rw [balance_single_lane,balanced_single pivot row I AddedDirectionNonpivot]
  by_cases h : row ∈ I
  · simp only [if_pos h]
    have he : mask w (Pi.single lane (Pi.single row v-Pi.single pivot v)) =
        fun x => mask w (Pi.single lane (Pi.single row v)) x +
          (-1)*mask w (Pi.single lane (Pi.single pivot v)) x := by
      funext x
      rw [mask_single_lane,mask_single_lane,mask_single_lane]
      change w lane x*(mleL x (_-_)) = _
      rw [map_sub]
      change w lane x*(mle _ x-mle _ x) = _
      ring
    rw [he,cube_add,cube_mul,cube_mask_single,cube_mask_single]
    ring
  · simp only [if_neg h,sub_zero]
    exact cube_mask_single w lane row v

#print axioms rowWeight_cons
#print axioms cube_zero
#print axioms cube_weighted
#print axioms cube_mask_single
#print axioms cube_mask_balanced_single
end PTOP.GuardBridgeEarlySuffix2
