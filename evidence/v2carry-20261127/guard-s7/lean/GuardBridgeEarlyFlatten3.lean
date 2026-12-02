import GuardBridgeEarlyChartCore2

/-! Canonical lane-relative flattening, in the actual search order: initial,
then ten blocks of 27 coefficients, then four base limbs per coefficient.
No field degree is inferred: the quartic basis k is retained explicitly. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyFlatten3
open PTOP.EarlyRows
variable {f K : Type*} [Field f] [Field K] [Algebra f K]

def roundIndex (r : Fin 10) (c : Fin 27) : Fin 271 :=
  ⟨1+27*r.val+c.val,by omega⟩

def roundOf (j : Fin 271) (h : j.val ≠ 0) : Fin 10 :=
  ⟨(j.val-1)/27,by omega⟩

def coeffOf (j : Fin 271) : Fin 27 := ⟨(j.val-1)%27,Nat.mod_lt _ (by omega)⟩

def pack (x : Chart K 10) (j : Fin 271) : K :=
  if h : j.val=0 then x.1 else
    let r := roundOf j h
    let c := coeffOf j
    if hc : c.val=0 then (x.2 r).1 else (x.2 r).2 ⟨c.val-1,by omega⟩

def unpack (y : Fin 271 → K) : Chart K 10 :=
  (y 0,fun r => (y (roundIndex r 0),fun c => y (roundIndex r ⟨c.val+1,by omega⟩)))

theorem pack_round (x : Chart K 10) (r : Fin 10) (c : Fin 27) :
    pack x (roundIndex r c) =
      if hc : c.val=0 then (x.2 r).1 else (x.2 r).2 ⟨c.val-1,by omega⟩ := by
  have h : (roundIndex r c).val ≠ 0 := by simp only [roundIndex]; omega
  have hr : roundOf (roundIndex r c) h=r := by
    apply Fin.ext
    simp only [roundOf,roundIndex]
    omega
  have hc : coeffOf (roundIndex r c)=c := by
    apply Fin.ext
    simp only [coeffOf,roundIndex]
    omega
  simp only [pack,dif_neg h,hr,hc]

theorem unpack_pack (x : Chart K 10) : unpack (pack x)=x := by
  apply Prod.ext
  · simp [unpack,pack]
  · funext r
    apply Prod.ext
    · simp [unpack,pack_round]
    · funext c
      simp only [unpack,pack_round]
      rw [dif_neg (by omega)]
      congr 1

theorem slot_decompose (j : Fin 271) (h : j.val ≠ 0) :
    1+27*((j.val-1)/27)+(j.val-1)%27=j.val := by omega

theorem pack_unpack (y : Fin 271 → K) : pack (unpack y)=y := by
  funext j
  by_cases h : j.val=0
  · have hj : j=0 := Fin.ext h
    subst j
    simp [pack,unpack]
  · simp only [pack,dif_neg h]
    split_ifs with hc
    · change y (roundIndex (roundOf j h) 0)=y j
      congr 1
      apply Fin.ext
      simp only [roundIndex,roundOf,coeffOf] at hc ⊢
      omega
    · change y (roundIndex (roundOf j h) ⟨(coeffOf j).val-1+1,by omega⟩)=y j
      congr 1
      apply Fin.ext
      simp only [roundIndex,roundOf,coeffOf] at hc ⊢
      omega

def chart : Chart K 10 ≃ₗ[K] (Fin 271 → K) where
  toFun := pack
  invFun := unpack
  left_inv := unpack_pack
  right_inv := pack_unpack
  map_add' x y := by
    funext j
    change pack (x+y) j=pack x j+pack y j
    by_cases h : j.val=0
    · simp [pack,h]
    · by_cases hc : (coeffOf j).val=0 <;> simp [pack,h,hc]
  map_smul' a x := by
    funext j
    change pack (a • x) j=a • pack x j
    by_cases h : j.val=0
    · simp [pack,h]
    · by_cases hc : (coeffOf j).val=0 <;> simp [pack,h,hc]

#print axioms pack_round
#print axioms unpack_pack
#print axioms pack_unpack
#print axioms chart
end PTOP.GuardBridgeEarlyFlatten3
