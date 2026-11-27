import GuardSufficiencyPQCoefficientMap
import GuardSufficiencySelectedAggregate
import GuardSufficiencySourceNativePQ

/-! Concrete coefficient packing, prefix evaluations and tail map for the
source-shaped aggregate. No native interpolation or field representation is
identified merely by constructing these linear maps. -/
noncomputable section
set_option maxRecDepth 2048
namespace PTOP.GuardSufficiencyCoefficientSource
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyFoldSource PTOP.GuardSufficiencyPQSource
open PTOP.GuardSufficiencyPQCoefficientMap PTOP.GuardSufficiencyPQBlock
variable {E : Type*} [Field E]
open scoped BigOperators

def innerCoefficients {n : ℕ} (x : Four (Fin n → E)) : Vec E (4*n) :=
  fun j => channel x ⟨j.val%4,by omega⟩ ⟨j.val/4,by omega⟩

theorem inner_add {n : ℕ} (x y : Four (Fin n → E)) :
    innerCoefficients (x+y)=innerCoefficients x+innerCoefficients y := by
  funext j
  dsimp [innerCoefficients,channel]
  split_ifs <;> rfl

theorem inner_smul {n : ℕ} (a : E) (x : Four (Fin n → E)) :
    innerCoefficients (a • x)=a • innerCoefficients x := by
  funext j
  dsimp [innerCoefficients,channel]
  split_ifs <;> rfl

def packing : Source E →ₗ[E] Vec E 1024 where
  toFun := GuardSufficiencyFoldSource.coefficients
  map_add' x y := by funext j; dsimp [GuardSufficiencyFoldSource.coefficients,channel]; split_ifs <;> rfl
  map_smul' a x := by funext j; dsimp [GuardSufficiencyFoldSource.coefficients,channel]; split_ifs <;> rfl

def evaluation0 (cx : Fin 22 → E) : Four (B E) →ₗ[E] (Fin 22 → E) where
  toFun x i := lineEval (innerCoefficients x) (PTOP.FoldCoset.cheb (cx i))
  map_add' x y := by
    funext i
    simp only [inner_add,lineEval,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [inner_smul,lineEval,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,RingHom.id_apply]

def evaluation1 (lx : Fin 22 → E) : B E →ₗ[E] (Fin 22 → E) where
  toFun x i := lineEval x (PTOP.FoldCoset.cheb (PTOP.FoldCoset.cheb (lx i)))
  map_add' x y := by funext i; simp [lineEval,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by funext i; simp [lineEval,smul_eq_mul,Finset.mul_sum,mul_assoc,RingHom.id_apply]

/-- First fold, before the second fold. The equation is symbolic in n. -/
theorem first_fold {n : ℕ} (a0 : E) (x : Four (Four (Fin n → E)))
    (d : Fin n) (b : Fin 4) :
    fold a0 (GuardSufficiencyFoldSource.coefficients x) (wire d b) =
      channel ((foldShear (fun ch : Fin 3 => a0^(ch.val+1)) x).1) b d := by
  fin_cases b <;> simp [fold,GuardSufficiencyFoldSource.coefficients_wire,foldShear,weighted,channel,Fin.sum_univ_succ,smul_eq_mul]
  <;> ring

theorem original_channel {n : ℕ} (x : Four (Four (Fin n → E)))
    (d : Fin (4*n)) (a : Fin 4) :
    GuardSufficiencyFoldSource.coefficients x (wire d a)=
      innerCoefficients (channel x a) d := by
  have ha : (⟨(wire d a).val%4,by omega⟩ : Fin 4)=a := by
    apply Fin.ext; dsimp [wire]; omega
  have hb : (⟨((wire d a).val/4)%4,by omega⟩ : Fin 4)=⟨d.val%4,by omega⟩ := by
    apply Fin.ext; dsimp [wire]; omega
  have hd : (⟨(wire d a).val/16,by omega⟩ : Fin n)=⟨d.val/4,by omega⟩ := by
    apply Fin.ext; dsimp [wire]; omega
  simp only [GuardSufficiencyFoldSource.coefficients,ha,hb,hd,innerCoefficients]

theorem prefix_equation (a0 a1 : E) (w : Vec E 1024)
    (raw : Fin 7 → Vec E 1024) (cx lx : Fin 22 → E) (x : Source E) :
    (coefficientMap (n:=64) a0 a1 w raw cx lx (packing x)).1 =
      PTOP.GuardSufficiencyS2.sourcePrefix a0 a1 (evaluation0 cx) (evaluation1 lx) x := by
  apply Prod.ext
  · exact two_fold_equation a0 a1 x
  · apply Prod.ext
    · funext ch i
      change lineEval (fun d : Fin 256 => GuardSufficiencyFoldSource.coefficients x (wire d ⟨ch.val+1,by omega⟩)) _ =
        lineEval (innerCoefficients (x.2 ch)) _
      congr 1
      funext d
      simpa [channel] using original_channel x d ⟨ch.val+1,by omega⟩
    · funext ch i
      change lineEval (fun d : Fin 64 => fold a0 (GuardSufficiencyFoldSource.coefficients x) (wire d ⟨ch.val+1,by omega⟩)) _ = _
      simp only [first_fold]
      rfl

def tail (a0 a1 : E) (w : Vec E 1024) (raw : Fin 7 → Vec E 1024)
    (cx lx : Fin 22 → E) : Source E →ₗ[E] (Fin 21 → E) :=
  (LinearMap.snd E _ _).comp ((coefficientMap (n:=64) a0 a1 w raw cx lx).comp packing)

/-- Exact attachment to the old sourcePrefix/T interface, with concrete maps. -/
theorem whole_equation (a0 a1 : E) (w : Vec E 1024)
    (raw : Fin 7 → Vec E 1024) (cx lx : Fin 22 → E) :
    (coefficientMap (n:=64) a0 a1 w raw cx lx).comp packing =
      PTOP.GuardSufficiencySelectedAggregate.whole a0 a1 (evaluation0 cx) (evaluation1 lx)
        (tail a0 a1 w raw cx lx) := by
  apply LinearMap.ext
  intro x
  exact Prod.ext (prefix_equation a0 a1 w raw cx lx x) rfl

#print axioms packing
#print axioms first_fold
#print axioms prefix_equation
#print axioms whole_equation
end PTOP.GuardSufficiencyCoefficientSource
