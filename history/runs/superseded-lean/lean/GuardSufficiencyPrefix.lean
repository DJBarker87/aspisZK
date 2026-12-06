import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! Two coefficient-one folds and their independent query prefix.
The source split is a=0 versus a=1,2,3, then b=0 versus b=1,2,3
in j=16*d+4*b+a. Native coefficient permutation, basis and evaluation
identifications are not asserted here. -/
noncomputable section
namespace PTOP.GuardSufficiencyPrefix
open Module
open scoped BigOperators
variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

abbrev Four (V : Type*) := V × (Fin 3 → V)

def weighted (a : Fin 3 → E) : (Fin 3 → V) →ₗ[E] V :=
  ∑ i : Fin 3, a i • LinearMap.proj i

/-- The constant channel has coefficient one; no nonzero challenge is needed. -/
def foldShear (a : Fin 3 → E) : Four V ≃ₗ[E] Four V where
  toFun x := (x.1 + weighted a x.2, x.2)
  invFun x := (x.1 - weighted a x.2, x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    apply Prod.ext
    · exact add_add_add_comm _ _ _ _
    · rfl
  map_smul' a x := by
    change (a • x.1 + weighted _ (a • x.2), a • x.2) =
      (a • (x.1 + weighted _ x.2), a • x.2)
    rw [map_smul, smul_add]

abbrev B (E : Type*) := Fin 64 → E
abbrev Source (E : Type*) := Four (Four (B E))
abbrev Output (E : Type*) := B E × ((Fin 3 → Fin 22 → E) × (Fin 3 → Fin 22 → E))

/-- First fold all four b channels in a, then fold the resulting b channels.
Coordinates are ((final64,three folded64),three original256). -/
def foldCoordinates (a0 a1 : Fin 3 → E) : Source E ≃ₗ[E] Source E :=
  (foldShear (V:=Four (B E)) a0).trans
    ((foldShear (V:=B E) a1).prodCongr (LinearEquiv.refl E (Fin 3 → Four (B E))))

/-- Keep final coefficients and the three free query channels of each fold. -/
def prefixMap (a0 a1 : Fin 3 → E)
    (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E)) : Source E →ₗ[E] Output E where
  toFun x := ((foldCoordinates a0 a1 x).1.1,
    ((fun ch => eval0 ((foldCoordinates a0 a1 x).2 ch)),
     (fun ch => eval1 ((foldCoordinates a0 a1 x).1.2 ch))))
  map_add' x y := by ext <;> simp [map_add]
  map_smul' a x := by ext <;> simp [map_smul]

/-- Once the two evaluation maps are onto, every prefix coordinate is free.
The evaluation surjectivity premises are ADDED algebraic obligations until
attached to the two scheduled interpolation charts; no rank196 is assumed. -/
theorem prefix_surjective (a0 a1 : Fin 3 → E)
    (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E))
    (AddedEval0Onto : Function.Surjective eval0)
    (AddedEval1Onto : Function.Surjective eval1) :
    Function.Surjective (prefixMap a0 a1 eval0 eval1) := by
  classical
  choose r0 h0 using AddedEval0Onto
  choose r1 h1 using AddedEval1Onto
  rintro ⟨q,orig,folded⟩
  refine ⟨(foldCoordinates a0 a1).symm
    ((q,fun ch => r1 (folded ch)),fun ch => r0 (orig ch)), ?_⟩
  change ((foldCoordinates a0 a1 ((foldCoordinates a0 a1).symm _)).1.1,_) = _
  simp only [LinearEquiv.apply_symm_apply]
  change (q, (fun ch => eval0 (r0 (orig ch))), (fun ch => eval1 (r1 (folded ch)))) = _
  simp only [h0,h1]

/-- The source-associated final/query prefix has exactly196 output dimensions. -/
theorem prefix_rank196 (a0 a1 : Fin 3 → E)
    (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E))
    (AddedEval0Onto : Function.Surjective eval0)
    (AddedEval1Onto : Function.Surjective eval1) :
    finrank E (prefixMap a0 a1 eval0 eval1).range = 196 := by
  rw [LinearMap.range_eq_top.mpr (prefix_surjective a0 a1 eval0 eval1
    AddedEval0Onto AddedEval1Onto), finrank_top]
  simp [Output,B,finrank_pi_fintype]

#print axioms prefix_surjective
#print axioms prefix_rank196
end PTOP.GuardSufficiencyPrefix
