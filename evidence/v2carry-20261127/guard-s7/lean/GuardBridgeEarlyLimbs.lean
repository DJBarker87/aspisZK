import GuardBridgeEarlyFlatten3
import GuardBridgeEarlyChart2

/-! Four-limb flattening and the complete model search chart. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyLimbs
open PTOP.EarlyRows PTOP.GuardBridgeEarlyChart2
variable {f K : Type*} [Field f] [Field K] [Algebra f K]

def limbIndex (j : Fin 271) (h : Fin 4) : Fin 1084 := ⟨4*j.val+h.val,by omega⟩

def toLimbs (k : K ≃ₗ[f] (Fin 4 → f)) (x : Fin 271 → K) (j : Fin 1084) : f :=
  k (x ⟨j.val/4,by omega⟩) ⟨j.val%4,Nat.mod_lt _ (by omega)⟩

def fromLimbs (k : K ≃ₗ[f] (Fin 4 → f)) (y : Fin 1084 → f) (j : Fin 271) : K :=
  k.symm (fun h => y (limbIndex j h))

theorem limb_round (k : K ≃ₗ[f] (Fin 4 → f)) (x : Fin 271 → K)
    (j : Fin 271) (h : Fin 4) : toLimbs k x (limbIndex j h)=k (x j) h := by
  have hd : (⟨(limbIndex j h).val/4,by omega⟩ : Fin 271)=j := by
    apply Fin.ext; simp only [limbIndex]; omega
  have hm : (⟨(limbIndex j h).val%4,Nat.mod_lt _ (by omega)⟩ : Fin 4)=h := by
    apply Fin.ext; simp only [limbIndex]; omega
  simp only [toLimbs,hd,hm]

def limbs (k : K ≃ₗ[f] (Fin 4 → f)) : (Fin 271 → K) ≃ₗ[f] (Fin 1084 → f) where
  toFun := toLimbs k
  invFun := fromLimbs k
  left_inv x := by
    funext j
    change k.symm (fun h => toLimbs k x (limbIndex j h))=x j
    simp_rw [limb_round]
    exact k.symm_apply_apply (x j)
  right_inv y := by
    funext j
    change k (k.symm (fun h => y (limbIndex ⟨j.val/4,by omega⟩ h)))
      ⟨j.val%4,Nat.mod_lt _ (by omega)⟩=y j
    rw [k.apply_symm_apply]
    congr 1
    apply Fin.ext
    simp only [limbIndex]
    omega
  map_add' x y := by
    funext j
    simp only [toLimbs,Pi.add_apply,map_add]
  map_smul' a x := by
    funext j
    change toLimbs k (a • x) j=a • toLimbs k x j
    simp [toLimbs]


/-- Exact datum type consumed by guards_imply_specPassT_literal. The ADDED
field equation and the retained field basis are named explicitly. -/
def earlySearchCoordinates (AddedTwoNonzero : (2 : K) ≠ 0)
    (alpha : Fin 10 → K) (k : K ≃ₗ[f] (Fin 4 → f)) :
    Chart K 10 ≃+ (Fin 1084 → f) :=
  ((tailChartEquiv AddedTwoNonzero 10 alpha).toAddEquiv.trans
    PTOP.GuardBridgeEarlyFlatten3.chart.toAddEquiv).trans (limbs k).toAddEquiv

/-- A semantic coordinate is a native-order limb of the coefficient-one chart. -/
theorem early_coordinate (AddedTwoNonzero : (2 : K) ≠ 0)
    (alpha : Fin 10 → K) (k : K ≃ₗ[f] (Fin 4 → f))
    (x : Chart K 10) (j : Fin 271) (h : Fin 4) :
    earlySearchCoordinates AddedTwoNonzero alpha k x (limbIndex j h) =
      k (PTOP.GuardBridgeEarlyFlatten3.pack (tailChart 10 alpha x) j) h := by
  exact limb_round k _ j h

#print axioms limb_round
#print axioms limbs
#print axioms earlySearchCoordinates
#print axioms early_coordinate
end PTOP.GuardBridgeEarlyLimbs
