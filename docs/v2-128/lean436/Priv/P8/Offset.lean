import Priv.P8.Upper

noncomputable section
namespace V2.ZK.Concrete
open Sound LinearMap Module
open scoped Classical V2.Sound.Concrete
variable (p : Points)
attribute [local irreducible] column L W

def both := (collapse p).prod third

theorem wholeCol (j : Fin 1024) (b : Fin 3) (h : b.val < 2) :
    (p.g b • (unrestricted p).col j,(0 : V F 92)) ∈
      (range (blocks p).whole).map (both p) := by
  let k : Fin 3072 := ⟨1024*b.val+j.val,by omega⟩
  refine ⟨(jointMatrix p).col k,?_,?_⟩
  · rw [Blocks.whole,Blocks.random,range_coprod,range_coprod]
    by_cases ok : inactive j
    · obtain ⟨i,eq⟩ := member inactiveSize j.isLt ok
      let q : Fin 2378 := ⟨817*b.val+i.val,by omega⟩
      have e : spareCol q = k := by
        apply Fin.ext
        simp only [k,q,spareCol,dif_pos (show 817*b.val+i.val < 1634 by omega),
          show (817*b.val+i.val)%817 = i.val by omega,
          show (817*b.val+i.val)/817 = b.val by omega,eq]
      rw [← e]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (spareEntry p q))
    obtain ⟨i,eq⟩ := member activeSize j.isLt (by simp [ok])
    let q : Fin 414 := ⟨207*b.val+i.val,by omega⟩
    have e : activeCol q = k := by
      apply Fin.ext
      simp only [k,q,activeCol,show (207*b.val+i.val)%207 = i.val by omega,
        show (207*b.val+i.val)/207 = b.val by omega,eq]
    apply Submodule.mem_sup_right
    refine ⟨Pi.single q 1,?_⟩
    change (restrictCols p activeCol).mulVecLin _ = _
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,← e]
    rfl
  · apply Prod.ext
    · change collapse p ((jointMatrix p).col k) = _
      rw [collapsed,show groupOf k = b from Fin.ext (by simp only [groupOf,k]; omega),
        show withinCol k = j from Fin.ext (by simp only [withinCol,k]; omega)]
    · funext i
      change third ((jointMatrix p).col k) i = 0
      rw [thirdCol,if_neg (by unfold k; simp only; omega)]

theorem liftFull (onto : Function.Surjective (basisPair p)) (q : V G 1024) :
    ((unrestricted p).mulVecLin q,(0 : V F 92)) ∈ (range (blocks p).whole).map (both p) := by
  let R := (range (blocks p).whole).map (both p)
  have mem (j : Fin 1024) : (q j • (unrestricted p).col j,(0 : V F 92)) ∈ R := by
    obtain ⟨⟨a,b⟩,e⟩ := onto (q j)
    have m := R.add_mem (R.smul_mem a (wholeCol p j 0 (by decide)))
      (R.smul_mem b (wholeCol p j 1 (by decide)))
    rw [← e]
    change ((a • p.g 0 + b • p.g 1) • _,_) ∈ R
    rw [add_smul,smul_assoc,smul_assoc]
    simpa only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero] using m
  have h := R.sum_mem (t := Finset.univ) (fun i _ => mem i)
  convert h using 1
  apply Prod.ext
  · funext i
    simp only [Prod.fst_sum,Finset.sum_apply,Matrix.mulVecLin_apply,Matrix.mulVec,
      dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,mul_comm]
  · simp [Prod.snd_sum]

def outputW (q : V G 1024) : V G 92 :=
  fun i => (unrestricted p).mulVecLin q ⟨i.val,by omega⟩

def sectionW (w : V G 92) := Function.invFun (outputW p) w

def residual (q : V G 1024) := q - sectionW p (outputW p q)

theorem residualZero (q : V G 1024) (i : Fin 92) : outputW p (residual p q) i = 0 := by
  have e : outputW p (sectionW p (outputW p q)) = outputW p q :=
    Function.invFun_eq ⟨q,rfl⟩
  have d := congrFun e i
  simp only [outputW,residual,map_sub,Pi.sub_apply] at d ⊢
  rw [d,sub_self]

def baseDelta (q : V G 1024) : JointSpace := fun i =>
  if h : i.val < 276 then 0 else
    coord field_tower.1.ne_zero ((unrestricted p).mulVecLin (residual p q)
      ⟨92+(i.val-276)/2,by omega⟩) (i.val%2)

theorem deltaValue (q : V G 1024) : both p (baseDelta p q) =
    ((unrestricted p).mulVecLin (residual p q),0) := by
  apply Prod.ext
  · funext i
    change collapse p (baseDelta p q) i = _
    by_cases h : i.val < 92
    · have z := residualZero p q ⟨i.val,h⟩
      change (unrestricted p).mulVecLin (residual p q) i = 0 at z
      simp only [collapse,pi_apply,dif_pos h,LinearMap.add_apply,smulRight_apply,entry,
        proj_apply,baseDelta,dif_pos (show i.val < 276 by omega),
        dif_pos (show 92+i.val < 276 by omega),dif_pos (show 184+i.val < 276 by omega),
        zero_smul,add_zero,z]
    · let n := i.val - 92
      have same : (⟨92+n,by omega⟩ : Fin 254) = i := Fin.ext (by simp only; omega)
      simp only [collapse,pi_apply,dif_neg h,comp_apply,LinearMap.prod_apply,Function.prod,
        entry,proj_apply,baseDelta,← show n = i.val-92 from rfl,
        dif_neg (show ¬276+2*n < 276 by omega),dif_neg (show ¬277+2*n < 276 by omega),
        show (276+2*n-276)/2 = n by omega,show (277+2*n-276)/2 = n by omega,
        show (276+2*n)%2 = 0 by omega,show (277+2*n)%2 = 1 by omega,same,recover]
  · funext i
    change baseDelta p q ⟨184+i.val,by omega⟩ = 0
    exact dif_pos (by simp only; omega)

#print axioms liftFull
#print axioms residualZero
#print axioms deltaValue
end V2.ZK.Concrete
