import P6.Guard
import Priv.P6.Attempts

noncomputable section
namespace V2.ZK.Concrete
open Sound LinearMap PMF Hybrid.Lazy.PrivateDraws
open scoped Classical V2.Sound.Concrete

attribute [local irreducible] column

theorem lastInactive : inactive 1023 := by decide

theorem available (i : Fin 3) :
    ∃ j : Fin 2378, (spareCol j).val = 1024*i.val + 1023 := by
  by_cases h : i.val < 2
  · obtain ⟨k,eq⟩ := member inactiveSize (by decide : 1023 < 1024) lastInactive
    refine ⟨⟨817*i.val+k.val,by omega⟩,?_⟩
    simp only [spareCol,dif_pos (show 817*i.val+k.val < 1634 by omega),
      show (817*i.val+k.val)%817 = k.val by omega,
      show (817*i.val+k.val)/817 = i.val by omega,eq]
  · obtain ⟨k,eq⟩ := member spareSize (by decide : 1023 < 1024) (by decide)
    refine ⟨⟨1634+k.val,by omega⟩,?_⟩
    simp only [spareCol,dif_neg (show ¬1634+k.val < 1634 by omega),spareIndex,
      Nat.add_sub_cancel_left,eq]
    omega

variable (p : Points)

def correctionRow (i : Fin 3) := if i.val < 2 then 1023 else 0

theorem correctionSite (i : Fin 3) :
    ∃ j : Fin 2378, (spareCol j).val = 1024*i.val + correctionRow i := by
  by_cases h : i.val < 2
  · rw [correctionRow,if_pos h]
    exact available i
  obtain ⟨k,eq⟩ := member spareSize (by decide : 0 < 1024) (by decide)
  refine ⟨⟨1634+k.val,by omega⟩,?_⟩
  simp only [spareCol,dif_neg (show ¬1634+k.val < 1634 by omega),spareIndex,
    Nat.add_sub_cancel_left,eq,correctionRow,if_neg h]
  omega

def lastSlot (i : Fin 3) := (correctionSite i).choose

theorem unitColumn (i : Fin 3) :
    balance ((blocks p).spare (Pi.single (lastSlot i) 1)) = Pi.single i 1 := by
  change balance ((restrictCols p spareCol).mulVecLin _) = _
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  have eq : (spareCol (lastSlot i)).val = 1024*i.val+correctionRow i := (correctionSite i).choose_spec
  have bound : correctionRow i < 1024 := by unfold correctionRow; split <;> decide
  have ok : inactive (correctionRow i) := by unfold correctionRow; split <;> decide
  funext j
  change jointMatrix p ⟨92*j.val,by omega⟩ (spareCol (lastSlot i)) = _
  simp only [jointMatrix,if_pos (show 92*j.val < 276 by omega),eq,
    show (1024*i.val+correctionRow i)%1024 = correctionRow i by omega,
    show (1024*i.val+correctionRow i)/1024 = i.val by omega,
    show 92*j.val/92 = j.val by omega,show 92*j.val%92 = 0 by omega,
    W,ok,if_true,Pi.single_apply,Fin.val_inj]

def adjust : V F 3 →ₗ[F] V F 2378 × V F 280 :=
  ∑ i : Fin 3, (LinearMap.proj i : V F 3 →ₗ[F] F).smulRight
    (Pi.single (lastSlot i) 1,0)

theorem adjusted (y : V F 3) :
    balance ((blocks p).random (adjust y)) = y := by
  simp only [adjust,LinearMap.sum_apply,smulRight_apply,proj_apply,map_sum,map_smul]
  have col (i : Fin 3) :
      balance ((blocks p).random (Pi.single (lastSlot i) 1,0)) = Pi.single i 1 := by
    rw [Blocks.random,coprod_apply,map_zero,add_zero,unitColumn]
  funext j
  simp [col,Finset.sum_apply,Pi.single_apply]

def corrected : (V F 2378 × V F 280) →ₗ[F] (blocks p).balanced balance :=
  let B := balance.comp (blocks p).random
  (LinearMap.id - adjust.comp B).codRestrict _ (by
    intro u
    change B (u - adjust (B u)) = 0
    rw [map_sub,show B (adjust (B u)) = B u from adjusted _ _,sub_self])

theorem selectedUnchanged (x : V F 2378 × V F 280) :
    (corrected p x).val.2 = x.2 := by
  have h (y : V F 3) : (adjust y).2 = 0 := by
    simp [adjust,LinearMap.sum_apply,Prod.snd_sum]
  change (x - adjust (balance ((blocks p).random x))).2 = x.2
  rw [Prod.snd_sub,h,sub_zero]

theorem balancedLaw :
    (uniformOfFintype (V F 3072)).map ((corrected p).comp take) =
      uniformOfFintype ((blocks p).balanced balance) := by
  apply linear_uniform
  intro y
  let x : V F 3072 := fun i => if h : i.val < 2378 then y.val.1 ⟨_,h⟩ else
    if h' : i.val - 2378 < 280 then y.val.2 ⟨_,h'⟩ else 0
  have eq : take x = y.val := by
    apply Prod.ext <;> funext i <;> simp [take,x,i.isLt]
  refine ⟨x,Subtype.ext ?_⟩
  rw [comp_apply,eq]
  change y.val - adjust (balance ((blocks p).random y.val)) = y.val
  rw [show balance ((blocks p).random y.val) = 0 from y.property,map_zero,sub_zero]

#print axioms lastInactive
#print axioms available
#print axioms unitColumn
#print axioms adjusted
#print axioms selectedUnchanged
#print axioms balancedLaw
end V2.ZK.Concrete
