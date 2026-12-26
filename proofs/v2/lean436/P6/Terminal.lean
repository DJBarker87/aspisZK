import P5.Matrices
import P5.Directions

noncomputable section
namespace V2.ZK.Concrete
open V2.Sound LinearMap Module
open scoped Classical V2.Sound.Concrete

theorem column_spec (keep : ℕ → Bool) (i : ℕ) :
    column keep i < 1024 ∧ (column keep i = 0 ∨ keep (column keep i)) := by
  unfold column
  cases h : ((List.range 1024).filter keep)[i]? with
  | none => exact ⟨by decide,.inl rfl⟩
  | some j =>
    obtain ⟨lt,ok⟩ := List.mem_filter.mp (List.mem_of_getElem? h)
    exact ⟨List.mem_range.mp lt,.inr ok⟩

attribute [local irreducible] column

theorem position (i : Fin 10) (j : Fin 28) :
    selected (maskIndex i j) ∧ maskIndex i j < 1024 := by
  have hi := i.isLt
  have hj := j.isLt
  refine ⟨?_, by unfold maskIndex; split_ifs <;> omega⟩
  unfold selected maskIndex
  exact decide_eq_true (by split_ifs <;> omega)

theorem unique (i k : Fin 10) (j l : Fin 28)
    (h : maskIndex i j = maskIndex k l) : i = k ∧ j = l := by
  unfold maskIndex at h
  split_ifs at h <;> constructor <;> apply Fin.ext <;> omega

def spareIndex (k : Fin 744) : Fin 1024 :=
  ⟨_,(column_spec (fun t => !selected t) k).1⟩

theorem unselected (k : Fin 744) : selected (spareIndex k) = false := by
  rcases (column_spec (fun t => !selected t) k).2 with h|h
  · simp only [spareIndex,h]; decide
  · simpa only [spareIndex,Bool.not_eq_true'] using h

variable (p : Points)

theorem zeroWeight (k : Fin 744) : W p 4 (spareIndex k) = 0 := by
  have ne (i : Fin 10) (j : Fin 28) : (spareIndex k).val ≠ maskIndex i j := by
    intro e
    have h := unselected k
    rw [e,(position i j).1] at h
    contradiction
  simp only [W,weights,show (4:ℕ) ≠ 0 by decide,show (4:ℕ) < 8 by decide,
    if_false,if_true,show 4-1 = 3 by decide,lt_self_iff_false,ne,Finset.sum_const_zero]

theorem onMask (i : Fin 10) (j : Fin 28) :
    W p 4 (maskIndex i j) = p.x i ^ j.val := by
  simp only [W,weights,show (4:ℕ) ≠ 0 by decide,show (4:ℕ) < 8 by decide,
    if_false,if_true,show 4-1 = 3 by decide,lt_self_iff_false]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · exact fun l _ h => if_neg fun eq => h (unique i i j l eq).2.symm
    · simp
  · intro k _ ne
    exact Finset.sum_eq_zero fun l _ => if_neg fun eq => ne (unique i k j l eq).1.symm
  · simp

def allMask : Matrix (Fin 416) (Fin 1024) F :=
  fun i j => if i.val < 92 then W p i.val j
    else coord field_tower.1.ne_zero (L p ((i.val-92)/2) j) (i.val%2)

def T : V F 416 →ₗ[F] F := LinearMap.proj 4

theorem mask_sub : range (maskMatrix p).mulVecLin ≤ range (allMask p).mulVecLin := by
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨k,rfl⟩
  refine ⟨spareIndex k,?_⟩; funext i; rfl

theorem mask_zero : range (maskMatrix p).mulVecLin ≤ ker T := by
  rw [Matrix.range_mulVecLin,Submodule.span_le]
  rintro _ ⟨k,rfl⟩
  exact zeroWeight p k

theorem mask_unit : ∃ y ∈ range (allMask p).mulVecLin, T y ≠ 0 := by
  refine ⟨_,⟨Pi.single (64 : Fin 1024) 1,rfl⟩,?_⟩
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  change W p 4 (maskIndex 0 0) ≠ 0
  simpa only [Fin.val_zero,pow_zero] using (onMask p 0 0).trans_ne
    (by simp : p.x 0 ^ (0 : Fin 28).val ≠ 0)

theorem mask_strict : finrank F (range (maskMatrix p).mulVecLin) <
    finrank F (range (allMask p).mulVecLin) := by
  obtain ⟨y,mem,ne⟩ := mask_unit p
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (mask_sub p) fun h => ne (mask_zero p (h mem)))

#print axioms column_spec
#print axioms position
#print axioms unique
#print axioms unselected
#print axioms zeroWeight
#print axioms onMask
#print axioms mask_sub
#print axioms mask_zero
#print axioms mask_unit
#print axioms mask_strict
end V2.ZK.Concrete
