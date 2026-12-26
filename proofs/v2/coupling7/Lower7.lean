import Witness7
noncomputable section
namespace V2.Coupling.R3.Lower7
open ZK3.Campaign.Seeded.Online.Wire Sound Sound.IOP Payment ZK3 ZK3.Concrete ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
attribute [local irreducible] baseEntry freeMap

abbrev Obs := Fin 119 → M
variable (p : Points)

def raw (j : ℕ) : Obs := fun i => baseEntry p i.val j
def adjust (j : ℕ) : Obs := raw p j - if inactive j then raw p 1023 else 0
def span := Submodule.span M {x : Obs | ∃ r < 1023, x = adjust p (Concrete.row r)}
def allowed (c : Fin 27) := Submodule.span M {x : Obs | ∃ r < 1023,
  27 - width (r / 16) (r % 16) ≤ c.val ∧ x = adjust p (Concrete.row r)}

theorem every (j : Fin 1024) : adjust p j ∈ span p := by
  by_cases last : j = Fin.last 1023
  · rw [last,adjust,Fin.val_last,ite_eq_left (show inactive 1023 = true from rfl),sub_self]
    exact Submodule.zero_mem _
  have ne : swapDigits j ≠ Fin.last 1023 := fun eq =>
    last (involution.injective (eq.trans (show Fin.last 1023 = swapDigits (Fin.last 1023) from rfl)))
  have h : (swapDigits j).val < 1023 := by
    have := (mt Fin.ext ne)
    simp only [Fin.val_last] at this
    omega
  exact Submodule.subset_span ⟨_,h,congrArg (adjust p) (congrArg Fin.val (involution j)).symm⟩

theorem balancedImage (a : IOP.Witness M) (ha : normal a) (c : Fin 27) :
    Concrete.full p a c ∈ span p := by
  let s (j : Fin 1024) := a c (number.symm j)
  have h : (∑ j : Fin 1024, if inactive j then s j else 0) = 0 := by
    have z := congrFun ha c
    simpa only [s,Concrete.observe,LinearMap.pi_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul,
      Pi.zero_apply,ite_mul,one_mul,zero_mul] using z
  have eq : Concrete.full p a c = ∑ j : Fin 1024, s j • adjust p j := by
    have adj (j : Fin 1024) : s j • adjust p j =
        s j • raw p j - (if inactive j then s j else 0) • raw p 1023 := by
      simp only [adjust,smul_sub,smul_ite,smul_zero,ite_smul,zero_smul]
    simp only [adj,Finset.sum_sub_distrib,← Finset.sum_smul,h,zero_smul,sub_zero]
    funext i
    simp only [Concrete.full,Concrete.observe,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.proj_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,raw,s,mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (every p j)

theorem freeCell (c : Fin 27) (r : ℕ) (hr : r < 1023)
    (h : 27 - width (r / 16) (r % 16) ≤ c.val) :
    ∃ x : Free, col x = c ∧ (coeff x).val = Concrete.row r := by
  let b : Fin 64 := ⟨r / 16,by omega⟩
  let i : Fin 16 := ⟨r % 16,by omega⟩
  have lt : c.val - (27 - width b i) < width b i := by
    have := widthCap b i
    change 27 - width b i ≤ c.val at h
    omega
  refine ⟨⟨(b,i),⟨_,lt⟩⟩,Fin.ext ?_,?_⟩
  · exact Nat.add_sub_of_le h
  · have eq : finProdFinEquiv (b,i) = (⟨r,by omega⟩ : Fin 1024) := by
      apply Fin.ext
      change r%16+16*(r/16) = r
      omega
    rw [coeff,eq]; rfl

def observations := LinearMap.range ((Concrete.full p).comp freeMap)

theorem generator (c : Fin 27) (r : ℕ) (hr : r < 1023)
    (h : 27 - width (r / 16) (r % 16) ≤ c.val) :
    Pi.single c (adjust p (Concrete.row r)) ∈ observations p := by
  obtain ⟨x,hc,hk⟩ := freeCell c r hr h
  refine ⟨Pi.single (source x) 1,?_⟩
  rw [LinearMap.comp_apply,basisFree,dir,hc]
  funext d i
  simp only [Concrete.full,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sub,Concrete.observed,hk]
  by_cases he : d = c
  · subst d
    rw [Pi.single_eq_same,ite_eq_left rfl]
    unfold adjust
    split <;> simp [Concrete.observed,raw]
  · rw [Pi.single_eq_of_ne he,ite_eq_right he]
    split <;> simp [Concrete.observed,he]

-- The column condition is the balanced test at every rank.
def passes := ∀ c, Module.finrank M (allowed p c) = Module.finrank M (span p)

theorem membership (ok : passes p) (a : IOP.Witness M) (ha : normal a) :
    Concrete.full p a ∈ observations p := by
  have each (c : Fin 27) : Pi.single c (Concrete.full p a c) ∈ observations p := by
    have le : allowed p c ≤ span p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,h,_,rfl⟩
      exact Submodule.subset_span ⟨_,h,rfl⟩
    have eq := Submodule.eq_of_le_of_finrank_eq le (ok c)
    have inc : allowed p c ≤ (observations p).comap (LinearMap.single M _ c) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,h,hr,rfl⟩
      exact generator p c r h hr
    rw [eq] at inc
    exact inc (balancedImage p a ha c)
  have total := (observations p).sum_mem (t := Finset.univ) fun c _ => each c
  simpa only [Finset.univ_sum_single] using total

theorem cleaned (ok : passes p) (a : R3.Witness.Rows) :
    ∃ x, Concrete.full p (freeMap x + Attempted.coeffWitness (R3.Witness.logical (R3.Witness.clean a))) = 0 := by
  obtain ⟨x,h⟩ := membership p ok _ (R3.Witness.normalised a)
  rw [LinearMap.comp_apply] at h
  exact ⟨-x,by rw [map_add,map_neg,map_neg,h,neg_add_cancel]⟩

#print axioms balancedImage
#print axioms generator
#print axioms membership
#print axioms cleaned
end V2.Coupling.R3.Lower7
