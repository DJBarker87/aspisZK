import P6.Free

noncomputable section
namespace V2.ZK.Concrete
open Sound Sound.IOP Payment LinearMap
open scoped Classical V2.Sound.Concrete

theorem freeCommon (c : Fin 27) (k : Fin 221) :
    ∃ x : Free, col x = c ∧ (coeff x).val = column common k := by
  have lt := k.isLt.trans_eq commonSize.symm
  have h := List.getElem_mem (l := (List.range 1024).filter common) lt
  rw [List.mem_filter,List.mem_range] at h
  let j : Fin 1024 := ⟨_,h.1⟩
  let r : Fin 64 × Fin 16 := finProdFinEquiv.symm (swapDigits j)
  have a : width r.1 r.2 = 27 := includes j h.2
  refine ⟨⟨r,⟨c.val,c.isLt.trans_eq a.symm⟩⟩,?_,?_⟩
  · apply Fin.ext
    change 27 - width r.1 r.2 + c.val = c.val
    rw [a]
    omega
  · simp only [coeff,r,Equiv.apply_symm_apply,involution j,column,
      List.getElem?_eq_getElem lt,Option.getD_some,j]

def unit (c : Fin 27) (j : Fin 1024) : Witness M :=
  Pi.single c (Pi.single (number.symm j) 1)

def dir (x : Free) : Witness M := unit (col x) (coeff x) -
  if inactive (coeff x) then unit (col x) 1023 else 0

def freeMap : V M 8250 →ₗ[M] Witness M :=
  ∑ x : Free, (LinearMap.proj (source x) : V M 8250 →ₗ[M] M).smulRight (dir x)

set_option maxRecDepth 2048 in
theorem basisFree (x : Free) :
    freeMap (Pi.single (source x) 1) = dir x := by
  rw [freeMap,LinearMap.sum_apply,Finset.sum_eq_single x]
  · simp
  · intro y _ ne
    simp [Pi.single_eq_of_ne (source.injective.ne ne)]
  · simp

def observe (f : Fin 1024 → M) : Witness M →ₗ[M] (Fin 27 → M) :=
  LinearMap.pi fun c => ∑ j : Fin 1024, (f j) •
    ((LinearMap.proj (number.symm j) : (IOP.Row → M) →ₗ[M] M).comp (LinearMap.proj c))

theorem observed (f : Fin 1024 → M) (c d : Fin 27) (j : Fin 1024) :
    observe f (unit c j) d = if d = c then f j else 0 := by
  simp only [observe,pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,comp_apply,proj_apply,unit]
  by_cases h : d = c
  · subst d
    simp [Pi.single_apply]
  · simp [h]

set_option maxRecDepth 2048 in
theorem balanced (x : V M 8250) :
    observe (fun j => if inactive j then 1 else 0) (freeMap x) = 0 := by
  rw [freeMap,LinearMap.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [smulRight_apply,map_smul,dir,map_sub]
  have z : inactive 1023 := by decide
  split
  · rename_i h
    apply smul_eq_zero_of_right
    apply sub_eq_zero.mpr
    funext d
    rw [observed,observed,if_pos h]
    simp [z]
  · rename_i h
    rw [map_zero,sub_zero]
    apply smul_eq_zero_of_right
    funext d
    simp [observed,h]

#print axioms freeCommon
#print axioms basisFree
#print axioms observed
#print axioms balanced
end V2.ZK.Concrete
