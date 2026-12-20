import Priv.P11.Imaginary

noncomputable section
namespace V2.ZK.Concrete.DOnly
open Sound LinearMap Module Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
local notation "ι" => algebraMap F G

def assemble : V F 416 →ₗ[F] Y :=
  LinearMap.pi fun i : Fin 254 =>
    if h : i.val < 92 then (proj (⟨i.val,by omega⟩ : Fin 416)).smulRight (1:G)
    else unpack.comp ((proj (⟨92+2*(i.val-92),by omega⟩ : Fin 416)).prod
      (proj (⟨93+2*(i.val-92),by omega⟩ : Fin 416)))

theorem inject : Function.Injective assemble := by
  intro x y eq
  funext k
  by_cases a : k.val < 92
  · have f := congrFun eq ⟨k.val,by omega⟩
    simp only [assemble,pi_apply,dif_pos a,smulRight_apply,proj_apply,
      Algebra.smul_def,mul_one] at f
    exact (algebraMap F G).injective f
  let d := (k.val-92)/2
  have f := congrFun eq ⟨92+d,by unfold d; omega⟩
  simp only [assemble,pi_apply,dif_neg (show ¬92+d < 92 by omega),comp_apply,
    LinearMap.prod_apply,Function.prod,proj_apply,Nat.add_sub_cancel_left] at f
  have h := unpackInj f
  rcases (show k.val = 92+2*d ∨ k.val = 93+2*d by unfold d; omega) with e|e
  · have t : k = ⟨92+2*d,by omega⟩ := Fin.ext e
    rw [t]; exact congrArg Prod.fst h
  · have t : k = ⟨93+2*d,by omega⟩ := Fin.ext e
    rw [t]; exact congrArg Prod.snd h

variable (p : Points)
attribute [local irreducible] W L
theorem assembled (j : Fin 1024) :
    assemble ((allMask p).col j) = (unrestricted p).col j := by
  funext i
  by_cases h : i.val < 92
  · simp only [assemble,pi_apply,dif_pos h,smulRight_apply,proj_apply,Matrix.col_apply,
      allMask,unrestricted,if_pos h,Algebra.smul_def,mul_one]
  · simp only [assemble,pi_apply,dif_neg h,comp_apply,LinearMap.prod_apply,Function.prod,
      proj_apply,Matrix.col_apply,allMask,unrestricted,if_neg h,
      if_neg (show ¬92+2*(i.val-92) < 92 by omega),if_neg (show ¬93+2*(i.val-92) < 92 by omega),
      show (92+2*(i.val-92)-92)/2 = (i.val-92) by omega,show (93+2*(i.val-92)-92)/2 = (i.val-92) by omega,
      show (92+2*(i.val-92))%2 = 0 by omega,show (93+2*(i.val-92))%2 = 1 by omega]
    exact recover _

def space := range (allMask p).mulVecLin

theorem inside : (space p).map assemble ≤ ambient p := by
  rw [space,Matrix.range_mulVecLin,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  rw [assembled]
  change _ ∈ U p
  rw [U,Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨j,rfl⟩

theorem coeff (j : Fin 1024) (i : Fin 6) :
    im (read (keep p (ix i).val) ((unrestricted p).col j)) = 0 := by
  let k := (ix i).val
  have rng : 198 ≤ k ∧ k < 204 := by simp only [k,ix]; omega
  let d := if k < 202 then k-198 else k-197
  have eq : keep p k = C d := by
    unfold keep
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rng.2]
  rw [eq,cEntry _ _ _ (by unfold d; split <;> omega)]
  unfold tap
  split
  · unfold w₀ dualWeight
    rw [← map_ofNat (ι) 4,← map_div₀,imZero]
  · exact map_zero _

theorem real : (space p).map assemble ≤ ker (front.prod (tail p)) := by
  rw [space,Matrix.range_mulVecLin,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  rw [assembled]
  apply mem_ker.mpr
  refine Prod.ext (funext fun i => ?_) (funext (coeff p j))
  change im (read i.val ((unrestricted p).col j)) = 0
  rw [low _ _ _ i.isLt,imZero]

theorem upper (h : 209 ≤ (helperMatrix p).rank) (d : 91 ≤ (maskW p).rank) :
    (allMask p).rank ≤ 320 := by
  let f : space p →ₗ[F] ambient p :=
    (assemble.domRestrict (space p)).codRestrict _ fun x => inside p ⟨_,x.property,rfl⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (inject (congrArg Subtype.val eq))
  have sub : range f ≤ ker (observe p) := by
    rintro _ ⟨x,rfl⟩
    exact real p ⟨_,x.property,rfl⟩
  have a := Submodule.finrank_mono sub
  rw [finrank_range_of_inj inj] at a
  have size := finrank_range_add_finrank_ker (observe p)
  rw [range_eq_top.mpr (surj p h d),finrank_top,Module.finrank_prod] at size
  have dim : finrank F (ambient p) ≤ 418 := by
    change finrank F (U p) ≤ _
    rw [← finrank_mul_finrank F G,extension]
    exact Nat.mul_le_mul_left 2 (unrestrictedUpper p)
  simp only [V,finrank_pi,Fintype.card_fin] at size
  change finrank F (space p) ≤ _
  have bound : 92 + 6 + finrank F (space p) ≤ 418 :=
    (Nat.add_le_add_left a _).trans (size.le.trans dim)
  omega

#print axioms inject
#print axioms assembled
#print axioms inside
#print axioms real
#print axioms upper
end V2.ZK.Concrete.DOnly
