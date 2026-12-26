import Priv.P11.Dimension
import Priv.P11.Guard

noncomputable section
namespace V2.ZK.Concrete.DOnly
open Sound LinearMap Module Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (p : Points)
def record := ((collapse p).prod third).prod terminal
def convertMask : V F 416 →ₗ[F] (Y × V F 92) × F :=
  ((((LinearMap.lsmul G Y (p.g 2)).restrictScalars F).comp assemble).prod
    (LinearMap.pi fun i : Fin 92 => proj (⟨i.val,by omega⟩ : Fin 416))).prod T

attribute [local irreducible] W L column

theorem agree (k : Fin 3072) (hk : 2048 ≤ k.val) :
    record p ((jointMatrix p).col k) = convertMask p ((allMask p).col (withinCol k)) := by
  have group : groupOf k = 2 := Fin.ext (show k.val/1024 = 2 by omega)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change collapse p _ = p.g 2 • assemble _
    rw [collapsed,group,assembled]
  · funext i
    change third ((jointMatrix p).col k) i = allMask p ⟨i.val,by omega⟩ (withinCol k)
    rw [thirdCol,if_pos hk,allMask,if_pos i.isLt]
    rfl
  · change terminal ((jointMatrix p).col k) = allMask p 4 (withinCol k)
    rw [terminal_entry,if_pos hk]
    rfl

local notation "O" => blocks p
local notation "S₀" => StrictRank.spareD O
local notation "R₀" => StrictRank.allD O

theorem selectImage : (range (O).selected).map (record p) ≤ (space p).map (convertMask p) := by
  change (range (restrictCols p maskCol).mulVecLin).map _ ≤ _
  rw [Matrix.range_mulVecLin,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  refine ⟨_,?_,(agree p (maskCol j) (by simp [maskCol])).symm⟩
  rw [space,Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨_,rfl⟩

theorem spareImage :
    (range (maskMatrix p).mulVecLin).map (convertMask p) ≤ (S₀).map (record p) := by
  rw [Matrix.range_mulVecLin,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  let k : Fin 2378 := ⟨1634+j.val,by omega⟩
  have ek : (spareCol k).val = 2048 + (spareIndex j).val := by
    simp only [k,spareCol,dif_neg (show ¬1634+j.val < 1634 by omega),Nat.add_sub_cancel_left]
  have z : Pi.single k (1:F) ∈ ker StrictRank.helpers := by
    funext i
    change (Pi.single k (1:F) : V F 2378) ⟨i.val,by omega⟩ = 0
    apply Pi.single_eq_of_ne
    intro e
    have t : i.val = 1634+j.val := congrArg Fin.val e
    omega
  refine ⟨(jointMatrix p).col (spareCol k),⟨⟨_,z⟩,?_⟩,?_⟩
  · simp only [domRestrict_apply,blocks,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    rfl
  · rw [agree _ _ (by omega),show withinCol (spareCol k) = spareIndex j by
      apply Fin.ext; simp only [withinCol,ek]; omega]
    rfl

#print axioms agree
#print axioms selectImage
#print axioms spareImage
end V2.ZK.Concrete.DOnly
