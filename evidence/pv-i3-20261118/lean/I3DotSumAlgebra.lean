import I3DotChunkModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open scoped BigOperators

theorem dotChunkSum_append (w : Slice aspis_core.field.QM31) (v : Slice U32)
    (start a b l : Nat) : dotChunkSum w v start (a+b) l=
      dotChunkSum w v start a l+dotChunkSum w v (start+a) b l := by
  simp only [dotChunkSum,Finset.sum_range_add,Nat.add_assoc]

def dotFieldSum (w : Slice aspis_core.field.QM31) (v : Slice U32) (n : Nat) : QM31Exact :=
  ∑ k ∈ Finset.range n, absQM31 w.val[k]!*baseToQ (absM31 v.val[k]!)

theorem limbProjection_add (l : Fin 4) (a b : QM31Exact) :
    limbProjection l (a+b)=limbProjection l a+limbProjection l b := by
  fin_cases l <;> rfl

theorem limbProjection_scalar (l : Fin 4) (q : aspis_core.field.QM31) (m : U32) :
    limbProjection l (absQM31 q*baseToQ (absM31 m))=
      ((limbWord q l.val).val : M31Exact)*(m.val : M31Exact) := by
  fin_cases l <;>
    simp [limbProjection,limbWord,absQM31,absCM31,absM31,baseToQ,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

theorem dotFieldSum_limb (w : Slice aspis_core.field.QM31) (v : Slice U32) (n : Nat) (l : Fin 4) :
    limbProjection l (dotFieldSum w v n)=(dotChunkSum w v 0 n l.val : M31Exact) := by
  induction n with
  | zero => fin_cases l <;> simp [dotFieldSum,dotChunkSum,limbProjection]
  | succ n ih =>
    rw [dotFieldSum,Finset.sum_range_succ,limbProjection_add]
    change limbProjection l (dotFieldSum w v n)+_=_
    rw [ih,limbProjection_scalar,dotChunkSum_succ,Nat.cast_add,Nat.cast_mul]
    simp

#print axioms dotChunkSum_append
#print axioms dotFieldSum_limb
end I3
