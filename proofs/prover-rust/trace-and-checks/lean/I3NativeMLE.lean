import I3AccumulateStep
import ClientLane1g
import SourceEvaluationDense
import SourceExtraHorner
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PVSim.SourceGuard
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem complement_decode (platform : I1.PlatformWord64)
    (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    absQM31 (nativeComplement x)=1-absQM31 x := by
  obtain ⟨hcomp,hcanon⟩ := native_complement_canonical platform x hx
  obtain ⟨z,hz,cz,ez⟩ := qm31_sub_refines _ x qm31_one_canon hx
  have he : z=nativeComplement x := Result.ok_injective (hz.symm.trans hcomp)
  subst z
  simpa only [absQM31_one] using ez

def tensorWeight (point : Array aspis_core.field.QM31 10#usize) (r : Nat) : QM31Exact :=
  ∏ i ∈ Finset.range 10,
    if r/2^(9-i)%2=0 then 1-absQM31 point.val[i]! else absQM31 point.val[i]!

theorem native_tensor (platform : I1.PlatformWord64)
    (point : Array aspis_core.field.QM31 10#usize)
    (hp : ∀ i, i<10 → CanonQM31 point.val[i]!) (r : Nat) :
    binaryEvaluationWeight 10 (nativeBinaryFactor absQM31 point) r=tensorWeight point r := by
  unfold binaryEvaluationWeight tensorWeight
  apply Finset.prod_congr rfl
  intro i hi
  have hib : i<10 := Finset.mem_range.mp hi
  unfold nativeBinaryFactor
  by_cases hz : r/2^(9-i)%2=0
  · simp only [hz,↓reduceIte]
    exact complement_decode platform _ (hp i hib)
  · simp only [hz,↓reduceIte]

theorem multilinear_dense (platform : I1.PlatformWord64)
    (column : Slice aspis_core.field.QM31) (point : Array aspis_core.field.QM31 10#usize)
    (hsize : Slice.len column=1024#usize)
    (hc : ∀ i, i<column.length → CanonQM31 column.val[i]!)
    (hp : ∀ i, i<10 → CanonQM31 point.val[i]!) :
    ∃ out, aspis_statement.constraints_v4.multilinear_evaluate_qm31 column point=ok (some out) ∧
      CanonQM31 out ∧ absQM31 out=∑ r ∈ Finset.range 1024, absQM31 column.val[r]! * tensorWeight point r := by
  obtain ⟨out,he,hcanon,hval⟩ := multilinear_evaluate_dense platform absQM31
    concrete_qm31_add concrete_qm31_mul column point hsize hc hp absQM31_zero absQM31_one
  refine ⟨out,he,hcanon,?_⟩
  simpa only [native_tensor platform point hp] using hval

#print axioms complement_decode
#print axioms native_tensor
#print axioms multilinear_dense
end I3
