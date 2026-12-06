import GuardSufficiencyCoefficientSource
import GuardModelInterpolationCore

/-! Explicit free-channel directions in the two-fold source. These identities
are purely algebraic and hold at subfield and zero challenges too. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyS2 PTOP.GuardSufficiencyCoefficientSource
variable {E : Type*} [Field E]

def familyDirection0 (a0 a1 : E) (ch : Fin 3) (v : Four (B E)) : Source E :=
  (foldCoordinates (fun i => a0^(i.val+1)) (fun i => a1^(i.val+1))).symm
    ((0,0),Pi.single ch v)

def familyDirection1 (a0 a1 : E) (ch : Fin 3) (v : B E) : Source E :=
  (foldCoordinates (fun i => a0^(i.val+1)) (fun i => a1^(i.val+1))).symm
    ((0,Pi.single ch v),0)

theorem family0_prefix (a0 a1 : E)
    (ev0 : Four (B E) →ₗ[E] (Fin 22 → E)) (ev1 : B E →ₗ[E] (Fin 22 → E))
    (ch : Fin 3) (v : Four (B E)) :
    sourcePrefix a0 a1 ev0 ev1 (familyDirection0 a0 a1 ch v) =
      (0,(Pi.single ch (ev0 v),0)) := by
  classical
  simp only [sourcePrefix,prefixMap,LinearMap.coe_mk,AddHom.coe_mk,
    familyDirection0,familyDirection1,LinearEquiv.apply_symm_apply]
  refine Prod.ext rfl ?_
  apply Prod.ext
  · funext i
    by_cases h : i=ch
    · subst i; simp
    · simp [Pi.single_apply,h,Ne.symm h]
  · funext i; exact map_zero ev1

theorem family1_prefix (a0 a1 : E)
    (ev0 : Four (B E) →ₗ[E] (Fin 22 → E)) (ev1 : B E →ₗ[E] (Fin 22 → E))
    (ch : Fin 3) (v : B E) :
    sourcePrefix a0 a1 ev0 ev1 (familyDirection1 a0 a1 ch v) =
      (0,(0,Pi.single ch (ev1 v))) := by
  classical
  simp only [sourcePrefix,prefixMap,LinearMap.coe_mk,AddHom.coe_mk,
    familyDirection0,familyDirection1,LinearEquiv.apply_symm_apply]
  refine Prod.ext rfl ?_
  apply Prod.ext
  · funext i; exact map_zero ev0
  · funext i
    by_cases h : i=ch
    · subst i; simp
    · simp [Pi.single_apply,h,Ne.symm h]

theorem smallest_family0_prefix (a0 a1 : ZMod 3) (ch : Fin 3)
    (v : Four (B (ZMod 3)))
    (ev0 : Four (B (ZMod 3)) →ₗ[ZMod 3] (Fin 22 → ZMod 3))
    (ev1 : B (ZMod 3) →ₗ[ZMod 3] (Fin 22 → ZMod 3)) :
    sourcePrefix a0 a1 ev0 ev1 (familyDirection0 a0 a1 ch v) =
      (0,(Pi.single ch (ev0 v),0)) := family0_prefix a0 a1 ev0 ev1 ch v

#print axioms family0_prefix
#print axioms family1_prefix
#print axioms smallest_family0_prefix
end PTOP.GuardModel
