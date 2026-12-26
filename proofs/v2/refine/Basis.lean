import Word

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

theorem basis_value {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f)^i.val := by
  subst n
  let b := AdjoinRoot.powerBasis h
  have eq : b.dim = f.natDegree := AdjoinRoot.powerBasis_dim h
  let e := finCongr eq
  change b.basis.equivFun.symm (fun i => x (e i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]
  rfl

theorem basis5 (x : Fin 5 → M) :
    Payload.quinticBasis.symm x = eval5 (x 0) (x 1) (x 2) (x 3) (x 4) := by
  rw [Payload.quinticBasis,basis_value]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,Nat.reduceAdd,pow_one,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold eval5
  simp only [← add_assoc]
  rfl

theorem basis2 (x : Fin 2 → Fin 5 → M) :
    Payload.limbs.symm x = algebraMap F G (Payload.quinticBasis.symm (x 0)) +
      AdjoinRoot.root (quadratic F) * algebraMap F G (Payload.quinticBasis.symm (x 1)) := by
  unfold Payload.limbs
  rw [Equiv.symm_trans_apply,basis_value,Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one]
  rw [mul_comm]
  rfl

theorem read_five (x : Bytes) :
    readF x 0 = eval5 (Payload.word x 0) (Payload.word x 4) (Payload.word x 8)
      (Payload.word x 12) (Payload.word x 16) := by
  rw [readF,basis5]
  rfl

#print axioms basis_value
#print axioms basis5
#print axioms basis2
#print axioms read_five
end
end V2.Refine
