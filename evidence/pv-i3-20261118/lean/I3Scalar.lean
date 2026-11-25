import I3RootWrapper
import ClientQM31MulRefine
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def baseToQ : M31Exact →+* QM31Exact :=
  (algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)

theorem cm31_scalar (x : aspis_core.field.CM31) (r : aspis_core.field.M31)
    (hx : CanonCM31 x) (hr : CanonM31 r) :
    ∃ z, aspis_core.field.CM31.mul_m31 x r=ok z ∧ CanonCM31 z ∧
      absCM31 z=absCM31 x * algebraMap M31Exact CM31Exact (absM31 r) := by
  obtain ⟨a,ha,ca,ea⟩ := m31_mul_refines x.a r hx.1 hr
  obtain ⟨b,hb,cb,eb⟩ := m31_mul_refines x.b r hx.2 hr
  refine ⟨⟨a,b⟩,?_,⟨ca,cb⟩,?_⟩
  · simp only [aspis_core.field.CM31.mul_m31,ha,hb,bind_ok]
  · ext <;> simp [absCM31,ea,eb]

theorem qm31_scalar (x : aspis_core.field.QM31) (r : aspis_core.field.M31)
    (hx : CanonQM31 x) (hr : CanonM31 r) :
    ∃ z, aspis_core.field.QM31.mul_m31 x r=ok z ∧ CanonQM31 z ∧
      absQM31 z=absQM31 x * baseToQ (absM31 r) := by
  obtain ⟨a,ha,ca,ea⟩ := cm31_scalar x.c0 r hx.1 hr
  obtain ⟨b,hb,cb,eb⟩ := cm31_scalar x.c1 r hx.2 hr
  refine ⟨⟨a,b⟩,?_,⟨ca,cb⟩,?_⟩
  · simp only [aspis_core.field.QM31.mul_m31,ha,hb,bind_ok]
  · ext <;> simp [absQM31,baseToQ,ea,eb]

#print axioms cm31_scalar
#print axioms qm31_scalar
end I3
