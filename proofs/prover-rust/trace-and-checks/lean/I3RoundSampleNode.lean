import I3RootWrapper
import I3ArrayPolynomialUpdate
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem round_sample_node (sample : Usize) (hs : sample.val < 28)
    (c : aspis_core.field.CM31) (q : aspis_core.field.QM31)
    (hc : aspis_core.field.CM31.from_m31 (UScalar.cast .U32 sample)=ok c)
    (hq : aspis_core.field.QM31.from_cm31 c=ok q) :
    CanonQM31 q ∧ absQM31 q=(sample.val : QM31Exact) := by
  have er : c=⟨UScalar.cast .U32 sample,0#u32⟩ := by simpa only [aspis_core.field.M31.ZERO] using (Result.ok_injective hc).symm
  have eq : q=⟨c,⟨0#u32,0#u32⟩⟩ := by simpa only [aspis_core.field.CM31.ZERO] using (Result.ok_injective hq).symm
  obtain ⟨cm,em⟩ := small_root sample hs
  rw [eq,er]
  refine ⟨⟨⟨cm,by norm_num [CanonM31]⟩,by norm_num [CanonCM31,CanonM31]⟩,?_⟩
  simp only [absQM31,absCM31,em,absM31_zero]
  rfl

#print axioms round_sample_node
end I3
