import GuardSufficiencyPrefix
import ProtocolRecords

/-! The smallest two-fold coefficient block has sixteen scalars: a and b
both have four channels. This is an attachment to the specified primal
fold, not a native field or Boolean-check refinement. -/
noncomputable section
namespace PTOP.GuardSufficiencyFoldSource
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open scoped BigOperators
variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

def channel (x : Four V) (a : Fin 4) : V :=
  if h : a.val=0 then x.1 else x.2 ⟨a.val-1,by omega⟩

def coefficients {n : ℕ} (x : Four (Four (Fin n → E))) : Vec E (4*(4*n)) :=
  fun j => channel (channel x ⟨j.val%4,by omega⟩)
    ⟨(j.val/4)%4,by omega⟩ ⟨j.val/16,by omega⟩

theorem coefficients_wire {n : ℕ} (x : Four (Four (Fin n → E)))
    (d : Fin n) (b a : Fin 4) :
    coefficients x (wire (wire d b) a)=channel (channel x a) b d := by
  unfold coefficients
  have ha : (⟨(wire (wire d b) a).val%4,by omega⟩ : Fin 4)=a := by
    apply Fin.ext; simp only [wire]; omega
  have hb : (⟨((wire (wire d b) a).val/4)%4,by omega⟩ : Fin 4)=b := by
    apply Fin.ext; simp only [wire]; omega
  have hd : (⟨(wire (wire d b) a).val/16,by omega⟩ : Fin n)=d := by
    apply Fin.ext; simp only [wire]; omega
  rw [ha,hb,hd]

/-- Exact coefficient-one shear on four scalar channels. -/
theorem shear_channel (alpha : E) (x : Four V) :
    (foldShear (fun ch : Fin 3 => alpha^(ch.val+1)) x).1 =
      ∑ a : Fin 4, alpha^a.val • channel x a := by
  simp [foldShear,weighted,channel,Fin.sum_univ_succ]

def foldCoordinatesN {n : ℕ} (a0 a1 : E) :
    Four (Four (Fin n → E)) ≃ₗ[E] Four (Four (Fin n → E)) :=
  (foldShear (V:=Four (Fin n → E)) (fun ch : Fin 3 => a0^(ch.val+1))).trans
    ((foldShear (V:=Fin n → E) (fun ch : Fin 3 => a1^(ch.val+1))).prodCongr
      (LinearEquiv.refl E (Fin 3 → Four (Fin n → E))))

/-- This is the one equation needed by the two-fold prefix identification.
One d-block is sixteen E scalars; no trace/own/certificate dimensions enter. -/
def TwoFoldEquation {n : ℕ} (a0 a1 : E)
    (x : Four (Four (Fin n → E))) : Prop :=
  fold a1 (fold a0 (coefficients x)) =
    (foldCoordinatesN a0 a1 x).1.1

/-- Symbolic test on precisely the sixteen-scalar carrier, before any large
source construction. It holds at every pair of challenges, including zero. -/
theorem two_fold_block_test (a0 a1 : E)
    (x : Four (Four (Fin 1 → E))) : TwoFoldEquation a0 a1 x := by
  unfold TwoFoldEquation foldCoordinatesN
  funext d
  fin_cases d
  simp [fold,coefficients_wire,foldShear,weighted,channel,
    Fin.sum_univ_succ,coefficients,wire,smul_eq_mul]
  <;> ring

#print axioms coefficients_wire
#print axioms shear_channel
#print axioms two_fold_block_test
end PTOP.GuardSufficiencyFoldSource
