import OrderedReader

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
local notation "m" => Record.excluded

theorem decicDegree : (quadratic F).natDegree = 2 := by
  rw [quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]

/-- Coordinate equivalence between pairs of quintic elements and decic elements. -/
def decicPair : (Fin 2 → F) ≃ G :=
  (Payload.basis field_tower.1.ne_zero decicDegree).symm

theorem decicPair_apply (f : Fin 2 → F) :
    decicPair f = algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) := by
  unfold decicPair
  rw [basis_value, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one, mul_comm (algebraMap F G (f 1))]

theorem decicPair_absG (x : Decic) :
    decicPair (fun j : Fin 2 => if j.val = 0 then absF x.lo else absF x.hi) = absG x := by
  rw [decicPair_apply, absG]
  simp

def fin1Equiv (α : Type) : (Fin 1 → α) ≃ α :=
  { toFun := fun f => f 0
    invFun := fun a _ => a
    left_inv := fun f => by funext i; fin_cases i; rfl
    right_inv := fun _ => rfl }

def copyEquiv : (Fin 4 → F) ≃ ((F × F) × (F × F)) :=
  { toFun := fun f => ((f 0, f 1), (f 2, f 3))
    invFun := fun p i => match i.val with
      | 0 => p.1.1
      | 1 => p.1.2
      | 2 => p.2.1
      | _ => p.2.2
    left_inv := fun f => by funext i; fin_cases i <;> rfl
    right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }

def oodEquiv : (Fin 3 → Outside m) ≃ Triple (Outside m) :=
  { toFun := fun f => (f 0, f 1, f 2)
    invFun := fun p i => match i.val with
      | 0 => p.1
      | 1 => p.2.1
      | _ => p.2.2
    left_inv := fun f => by funext i; fin_cases i <;> rfl
    right_inv := fun ⟨_, _, _⟩ => rfl }

def affineIdx : Fin 58 ≃ Fin 29 × Fin 2 :=
  { toFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
    invFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
    left_inv := fun k => Fin.ext (by dsimp only; omega)
    right_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }

def affineEquiv : (Fin 58 → F) ≃ Coeff G :=
  (Equiv.arrowCongr affineIdx (Equiv.refl F)).trans <|
    (Equiv.curry (Fin 29) (Fin 2) F).trans <|
      Equiv.piCongrRight fun _ => decicPair

theorem affineEquiv_apply (f : Fin 58 → F) (j : Fin 29) :
    affineEquiv f j =
      algebraMap F G (f ⟨2 * j.val, by omega⟩) +
      AdjoinRoot.root (quadratic F) * algebraMap F G (f ⟨2 * j.val + 1, by omega⟩) := by
  change decicPair (fun k : Fin 2 => f (affineIdx.symm (j, k))) = _
  rw [decicPair_apply]
  rfl

/-- Concrete V2 coin packing matching the emitted verifier's reduction order. -/
def v2Packing (D : Geometry M F G) : Packing (v2 basisF) (Game D m)
  | .copy => copyEquiv
  | .theta => fin1Equiv F
  | .equality => Equiv.refl (Fin 10 → F)
  | .mu => fin1Equiv F
  | .eta => fin1Equiv F
  | .masked => Equiv.refl (Fin 10 → F)
  | .ood => oodEquiv
  | .affineBatch => affineEquiv
  | .kappa => fin1Equiv F
  | .fold₀ => decicPair
  | .fold₁ => decicPair
  | .queries => fin1Equiv Sample
  | .residual => fin1Equiv F
  | .finalBatch => fin1Equiv F
  | .finalRounds => Equiv.refl (Fin 6 → F)

theorem v2Packing_query (D : Geometry M F G) : QueryPacking D (v2Packing D) := by
  intro w
  rfl

theorem v2Packing_ood (D : Geometry M F G) (f : Fin 3 → Outside m) :
    v2Packing D .ood f = (f 0, f 1, f 2) := rfl

theorem v2Packing_affine (D : Geometry M F G) (f : Fin 58 → F) (j : Fin 29) :
    v2Packing D .affineBatch f j =
      algebraMap F G (f ⟨2 * j.val, by omega⟩) +
      AdjoinRoot.root (quadratic F) * algebraMap F G (f ⟨2 * j.val + 1, by omega⟩) :=
  affineEquiv_apply f j

theorem v2Packing_kappa (D : Geometry M F G) (f : Fin 1 → F) :
    v2Packing D .kappa f = f 0 := rfl

theorem v2Packing_fold₀ (D : Geometry M F G) (f : Fin 2 → F) :
    v2Packing D .fold₀ f =
      algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
  decicPair_apply f

theorem v2Packing_fold₁ (D : Geometry M F G) (f : Fin 2 → F) :
    v2Packing D .fold₁ f =
      algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
  decicPair_apply f

theorem v2Packing_residual (D : Geometry M F G) (f : Fin 1 → F) :
    v2Packing D .residual f = f 0 := rfl

theorem v2Packing_finalBatch (D : Geometry M F G) (f : Fin 1 → F) :
    v2Packing D .finalBatch f = f 0 := rfl

#print axioms decicPair_apply
#print axioms decicPair_absG
#print axioms affineEquiv_apply
#print axioms v2Packing_query
#print axioms v2Packing_ood
#print axioms v2Packing_affine
#print axioms v2Packing_kappa
#print axioms v2Packing_fold₀
#print axioms v2Packing_fold₁
#print axioms v2Packing_residual
#print axioms v2Packing_finalBatch
end
end V2.Refine.OnlineProof
