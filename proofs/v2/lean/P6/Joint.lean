import P6.Terminal

noncomputable section
namespace V2.ZK.Concrete
open V2.Sound LinearMap Module Honest
open scoped Classical V2.Sound.Concrete

attribute [local irreducible] column

def spareCol (k : Fin 2378) : Fin 3072 :=
  if h : k.val < 1634 then
    let j := column inactive (k.val % 817)
    ⟨1024 * (k.val / 817) + j, by have := (column_spec inactive (k.val % 817)).1; omega⟩
  else ⟨2048 + (spareIndex ⟨k.val-1634,by omega⟩).val,by omega⟩

def activeCol (k : Fin 414) : Fin 3072 :=
  ⟨1024 * (k.val / 207) + column (fun j => !inactive j) (k.val % 207),
    by have := (column_spec (fun j => !inactive j) (k.val % 207)).1; omega⟩

def maskCol (k : Fin 280) : Fin 3072 :=
  let i : Fin 10 := ⟨if k.val < 270 then k.val / 27 else k.val - 270,by split <;> omega⟩
  let j : Fin 28 := ⟨if k.val < 270 then k.val % 27 + 1 else 0,by split <;> omega⟩
  ⟨2048 + maskIndex i j,by have := (position i j).2; omega⟩

variable (p : Points)

def restrictCols {n : ℕ} (index : Fin n → Fin 3072) : Matrix (Fin 600) (Fin n) F :=
  fun i j => jointMatrix p i (index j)

def blocks : Blocks F where
  spare := (restrictCols p spareCol).mulVecLin
  selected := (restrictCols p maskCol).mulVecLin
  active := (restrictCols p activeCol).mulVecLin

def terminal : V F 600 →ₗ[F] F := LinearMap.proj 188

theorem terminal_entry (k : Fin 3072) :
    terminal ((jointMatrix p).col k) =
      if 2048 ≤ k.val then W p 4 (k.val%1024) else 0 := by
  change (if 2 = k.val/1024 then W p 4 (k.val%1024) else 0) = _
  simp only [show 2 = k.val / 1024 ↔ 2048 ≤ k.val by omega]

theorem helper_zero (k : Fin 3072) (h : k.val < 2048) :
    terminal ((jointMatrix p).col k) = 0 := by
  rw [terminal_entry,if_neg (not_le.mpr h)]

theorem spare_zero : range (blocks p).spare ≤ ker terminal := by
  unfold blocks
  dsimp only
  rw [Matrix.range_mulVecLin,Submodule.span_le]
  rintro _ ⟨k,rfl⟩
  change terminal ((jointMatrix p).col (spareCol k)) = 0
  unfold spareCol
  split
  · apply helper_zero
    dsimp only
    have := (column_spec inactive (k.val % 817)).1
    omega
  · rename_i h
    let i : Fin 744 := ⟨k.val - 1634,by omega⟩
    rw [terminal_entry]
    change (if 2048 ≤ 2048 + (spareIndex i).val then
      W p 4 ((2048 + (spareIndex i).val)%1024) else 0) = 0
    rw [if_pos (by omega),show (2048 + (spareIndex i).val)%1024 = (spareIndex i).val
      by omega,zeroWeight]

theorem active_zero : range (blocks p).active ≤ ker terminal := by
  unfold blocks
  dsimp only
  rw [Matrix.range_mulVecLin,Submodule.span_le]
  rintro _ ⟨k,rfl⟩
  apply helper_zero p (activeCol k)
  simp only [activeCol]
  have := (column_spec (fun j => !inactive j) (k.val % 207)).1
  omega

theorem constant_unit : ∃ z, positive z = 0 ∧ terminal ((blocks p).selected z) = 1 := by
  refine ⟨Pi.single (270 : Fin 280) 1,?_,?_⟩
  · funext j
    have h : (⟨j.val,by omega⟩ : Fin 280) ≠ 270 := by
      intro he
      have e : j.val = 270 := congrArg Fin.val he
      omega
    simp only [positive,pi_apply,LinearMap.smul_apply,proj_apply,Pi.single_eq_of_ne h,
      smul_zero,Pi.zero_apply]
  · change terminal ((restrictCols p maskCol).mulVecLin _) = 1
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    change terminal ((jointMatrix p).col (maskCol 270)) = 1
    rw [terminal_entry]
    change W p 4 (maskIndex 0 0) = 1
    exact (onMask p 0 0).trans (pow_zero _)

theorem joint_strict :
    finrank F (range (blocks p).spare) < finrank F (range (blocks p).random) := by
  obtain ⟨z,_,h⟩ := constant_unit p
  apply Submodule.finrank_lt_finrank_of_lt
  rw [Blocks.random,range_coprod]
  exact lt_of_le_not_ge le_sup_left fun le => one_ne_zero
    (h.symm.trans (spare_zero p (le (Submodule.mem_sup_right (mem_range_self _ z)))))

theorem whole_sub : range (blocks p).whole ≤ range (jointMatrix p).mulVecLin := by
  have sub {n : ℕ} (f : Fin n → Fin 3072) :
      range (restrictCols p f).mulVecLin ≤ range (jointMatrix p).mulVecLin := by
    rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨f k,rfl⟩
  rw [Blocks.whole,Blocks.random,range_coprod,range_coprod]
  exact sup_le (sup_le (sub spareCol) (sub maskCol)) (sub activeCol)

theorem joint_pass (lo : 509 ≤ finrank F (range (blocks p).spare))
    (hi : finrank F (range (jointMatrix p).mulVecLin) ≤ 510) :
    (blocks p).Pass := by
  have rise := joint_strict p
  have sub := Submodule.finrank_mono (show range (blocks p).random ≤ range (blocks p).whole by
    rw [Blocks.whole,range_coprod]; exact le_sup_left)
  have cap := (Submodule.finrank_mono (whole_sub p)).trans hi
  exact (blocks p).pass_of_ranks (by omega) (by omega) (by omega)

#print axioms terminal_entry
#print axioms helper_zero
#print axioms spare_zero
#print axioms active_zero
#print axioms constant_unit
#print axioms joint_strict
#print axioms whole_sub
#print axioms joint_pass
end V2.ZK.Concrete
