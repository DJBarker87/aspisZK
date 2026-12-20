import P6.Layout
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace V2.ZK.Concrete
open V2.Sound
open scoped Classical V2.Sound.Concrete

theorem diagonal {K : Type} [Field K] {m n r : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n)
    (nz : ∀ i, A (rows i) (cols i) ≠ 0)
    (off : ∀ i j, i ≠ j → A (rows i) (cols j) = 0) : r ≤ A.rank := by
  have e : A.submatrix rows cols = Matrix.diagonal (fun i => A (rows i) (cols i)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h,off i j h]
  apply le_trans _ (A.rank_submatrix_le rows cols)
  rw [e,Matrix.rank_diagonal]
  simp [nz]

def offset (i : Fin 64) :=
  match i.val with
  | 2 | 45 | 49 | 50 => 7
  | 44 | 48 => 8
  | 46 => 6
  | _ => 0

theorem block : ∀ i : Fin 64, offset i < 16 ∧ inactive (16*i.val + offset i) := by
  decide

attribute [local irreducible] column

variable (p : Points)

theorem fold_entry (j : ℕ) (i : Fin 64) :
    L p i j = if j / 16 = i.val then p.alpha^(j%4) * p.beta^(j/4%4) else 0 := by
  simp only [L,if_pos i.isLt]

theorem helper_minor (a : p.alpha ≠ 0) (b : p.beta ≠ 0) :
    64 ≤ (helperMatrix p).rank := by
  let row := fun i : Fin 64 => (⟨92 + i.val,by omega⟩ : Fin 254)
  have entry (i : Fin 64) (k : Fin 817) :
      helperMatrix p (row i) k = L p i (column inactive k) := by
    simp only [helperMatrix,row,if_neg (show ¬92+i.val < 92 by omega),Nat.add_sub_cancel_left]
  choose c hc using fun i : Fin 64 => member inactiveSize
    (show 16*i.val + offset i < 1024 by have := (block i).1; omega) (block i).2
  have eq (j : Fin 64) : column inactive (c j) / 16 = j.val := by
    rw [hc]; have := (block j).1; omega
  refine diagonal _ row c ?_ ?_
  · intro i
    rw [entry,fold_entry,eq,if_pos rfl]
    exact mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ b)
  · intro i j ne
    rw [entry,fold_entry,eq,if_neg (fun h => ne (Fin.ext h.symm))]

theorem trace_minor (nz : line (p.node 0) 240 8 ≠ 0) : 3 ≤ (traceMatrix p).rank := by
  let row := fun i : Fin 3 => (⟨35+i.val,by omega⟩ : Fin 119)
  have free : ∀ i : Fin 3, common (960+i.val) := by decide
  choose c hc using fun i : Fin 3 => member commonSize
    (show 960+i.val < 1024 by omega) (free i)
  have entry (i j : Fin 3) : traceMatrix p (row i) (c j) =
      if j.val = i.val then line (p.node 0) 240 8 else 0 := by
    have low : i.val%4 = i.val := Nat.mod_eq_of_lt (by omega)
    have node : (⟨i.val/4%21,by omega⟩ : Fin 21) = 0 := Fin.ext (by simp; omega)
    simp only [traceMatrix,row,baseEntry,hc,if_neg (show ¬35+i.val < 35 by omega),
      Nat.add_sub_cancel_left,leaf,low,node,show (960+j.val)%4 = j.val by omega,
      show (960+j.val)/4 = 240 by omega,if_neg (show 1023%4 ≠ i.val by omega),ite_self,sub_zero]
  refine diagonal _ row c ?_ ?_
  · intro i; rw [entry,if_pos rfl]; exact nz
  · intro i j ne; rw [entry,if_neg (fun h => ne (Fin.ext h.symm))]

#print axioms diagonal
#print axioms block
#print axioms fold_entry
#print axioms helper_minor
#print axioms trace_minor
end V2.ZK.Concrete
