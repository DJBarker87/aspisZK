import GuardSufficiencyNativePQSource

/-! Linear native coefficient-column map. All sums remain symbolic; the1024
source image is assembled from the previously tested one-scalar equations. -/
noncomputable section
namespace PTOP.GuardSufficiencyPQCoefficientMap
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord
open PTOP.GuardSufficiencyPQBlock PTOP.GuardSufficiencyColumnSparse
open PTOP.GuardSufficiencyNativePQColumn PTOP.GuardSufficiencyNativePQSource
open scoped BigOperators
variable {E : Type*} [Field E]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Pure producer-additivity core, isolated before assembling the product. -/
theorem fold_addition {n : ℕ} (a : E) (u v : Vec E (4*n)) :
    fold a (u+v)=fold a u+fold a v := map_add (foldMap a) u v

theorem round_addition {n : ℕ} (w u v : Vec E (4*n)) :
    ProtocolRecords.round w (u+v)=ProtocolRecords.round w u+ProtocolRecords.round w v :=
  map_add (roundMap w) u v

theorem fold_scaling {n : ℕ} (a z : E) (u : Vec E (4*n)) :
    fold a (z • u)=z • fold a u := by
  funext d
  simp [fold,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]

theorem round_scaling {n : ℕ} (w u : Vec E (4*n)) (z : E) :
    ProtocolRecords.round w (z • u)=z • ProtocolRecords.round w u := by
  funext k
  simp [ProtocolRecords.round,smul_eq_mul,Finset.mul_sum,mul_ite,ite_mul,mul_left_comm,mul_assoc]

def coefficientMap {n nq : ℕ} (a0 a1 : E) (w : Vec E (4*(4*n)))
    (raw : Fin 7 → Vec E (4*(4*n))) (cx lx : Fin nq → E) :
    Vec E (4*(4*n)) →ₗ[E] (Prefix E n nq × (Fin 21 → E)) where
  toFun q := coefficientPQ a0 a1 q w (fun i => ∑ j, q j*raw i j) cx lx
  map_add' u v := by
    apply Prod.ext
    · apply Prod.ext
      · funext d
        simp [coefficientPQ,fold,mul_add,Finset.sum_add_distrib]
      · apply Prod.ext
        · funext ch i
          simp [coefficientPQ,lineEval,add_mul,Finset.sum_add_distrib]
        · funext ch i
          simp [coefficientPQ,lineEval,fold,mul_add,add_mul,Finset.sum_add_distrib]
    · funext k
      simp only [Prod.snd_add,Pi.add_apply]
      dsimp only [coefficientPQ]
      split_ifs <;>
        simp_all [round_addition,fold_addition,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' a u := by
    apply Prod.ext
    · apply Prod.ext
      · funext d
        simp [coefficientPQ,fold,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]
      · apply Prod.ext
        · funext ch i
          simp [coefficientPQ,lineEval,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]
        · funext ch i
          simp [coefficientPQ,lineEval,fold_scaling,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]
    · funext k
      simp only [Prod.smul_snd,Pi.smul_apply,RingHom.id_apply]
      dsimp only [coefficientPQ]
      split_ifs <;>
        simp_all [round_scaling,fold_scaling,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]

/-- Same native column formula at a flat coefficient index. -/
def flatColumn {n nq : ℕ} (a0 a1 : E) (w : Vec E (4*(4*n)))
    (raw : Fin 7 → Vec E (4*(4*n))) (cx lx : Fin nq → E)
    (j : Fin (4*(4*n))) : Prefix E n nq × (Fin 21 → E) :=
  nativeColumn a0 a1 w raw cx lx ⟨j.val/16,by omega⟩
    ⟨(j.val/4)%4,by omega⟩ ⟨j.val%4,by omega⟩

theorem coefficientMap_single {n nq : ℕ} (a0 a1 : E) (w : Vec E (4*(4*n)))
    (raw : Fin 7 → Vec E (4*(4*n))) (cx lx : Fin nq → E)
    (j : Fin (4*(4*n))) (z : E) :
    coefficientMap a0 a1 w raw cx lx (Pi.single j z) =
      z • flatColumn a0 a1 w raw cx lx j := by
  have hj : wire (wire (⟨j.val/16,by omega⟩ : Fin n) ⟨(j.val/4)%4,by omega⟩)
      ⟨j.val%4,by omega⟩=j := by apply Fin.ext; dsimp [wire]; omega
  have h := native_PQ_column a0 a1 w raw cx lx (⟨j.val/16,by omega⟩ : Fin n)
    ⟨(j.val/4)%4,by omega⟩ ⟨j.val%4,by omega⟩ z
  rw [hj] at h
  exact h

/-- Assemble by linearity, with no enumeration or1024-cell normalization. -/
theorem coefficientMap_sum {n nq : ℕ} (a0 a1 : E) (w : Vec E (4*(4*n)))
    (raw : Fin 7 → Vec E (4*(4*n))) (cx lx : Fin nq → E) (q : Vec E (4*(4*n))) :
    coefficientMap a0 a1 w raw cx lx q =
      ∑ j, q j • flatColumn a0 a1 w raw cx lx j := by
  have hq : q=∑ j, (Pi.single j (q j) : Vec E (4*(4*n))) := by
    funext i; simp [Pi.single_apply]
  conv_lhs => rw [hq]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact coefficientMap_single a0 a1 w raw cx lx j (q j)

#print axioms fold_scaling
#print axioms round_scaling
#print axioms coefficientMap
#print axioms coefficientMap_single
#print axioms coefficientMap_sum
end PTOP.GuardSufficiencyPQCoefficientMap
