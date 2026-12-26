import P8.RowIdentity
import P6.Terminal

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete
open V2.ZK.Concrete (maskIndex weights position)

theorem maskValue (t : Trace F) (x : Point) :
    openedAt t x 3 29 = ∑ i : Fin 10, ∑ j : Fin 28,
      t 29 (number.symm (wrap (maskIndex i j))) * x i ^ j.val := by
  simp only [openedAt,V2.ZK.Concrete.weights,show (3 : Fin 4).val = 3 from rfl,lt_irrefl,if_false,
    if_true,pts,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp number.symm]
  let k : Fin 1024 := ⟨_,(position i j).2⟩
  have e : wrap (maskIndex i j) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp only [Equiv.apply_symm_apply,show maskIndex i j = k.val from rfl,Fin.val_inj,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  rw [show wrap k.val = k from e]

theorem powers (i : Fin 10) (n : ℕ) :
    ∑ b, (bitPoint b i)^n = (512:F) * (if n = 0 then 2 else 1) := by
  apply mul_left_cancel₀ (show (2:F) ≠ 0 by simpa using characteristic 2 (by decide) (by decide))
  rw [← splitBit i (fun b => (bitPoint b i)^n)]
  by_cases hn : n = 0 <;>
    simp [bitPoint,hn,nsmul_eq_mul] <;> ring

theorem maskSum (t : Trace F) :
    ∑ b, openedAt t (bitPoint b) 3 29 = maskTotal t := by
  simp only [maskValue,maskTotal,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,powers]
  unfold wrap
  ring

#print axioms maskSum
end V2.Sound.IOP.Payment
