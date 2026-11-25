import ClientQM31MulRefine
namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase

theorem cm31_from_m31_raw (x : aspis_core.field.M31) :
    ∃ z, aspis_core.field.CM31.from_m31 x = Result.ok z ∧
      (CanonCM31 z ↔ CanonM31 x) ∧
      absCM31 z = algebraMap M31Exact CM31Exact (absM31 x) := by
  refine ⟨⟨x,aspis_core.field.M31.ZERO⟩, rfl, ?_, ?_⟩
  · exact ⟨fun h => h.1, fun h => ⟨h,m31_zero_canon⟩⟩
  · ext <;> simp [absCM31,absM31_zero]

theorem qm31_from_cm31_raw (x : aspis_core.field.CM31) :
    ∃ z, aspis_core.field.QM31.from_cm31 x = Result.ok z ∧
      (CanonQM31 z ↔ CanonCM31 x) ∧
      absQM31 z = algebraMap CM31Exact QM31Exact (absCM31 x) := by
  refine ⟨⟨x,aspis_core.field.CM31.ZERO⟩,rfl,?_,?_⟩
  · exact ⟨fun h => h.1,fun h => ⟨h,cm31_zero_canon⟩⟩
  · ext <;> simp [absQM31,absCM31_zero]

theorem qm31_neg_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, aspis_core.field.QM31.neg x = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = -absQM31 x := by
  obtain ⟨a,ha,ca,ea⟩ := cm31_neg_refines x.c0 hx.1
  obtain ⟨b,hb,cb,eb⟩ := cm31_neg_refines x.c1 hx.2
  refine ⟨⟨a,b⟩,?_,⟨ca,cb⟩,?_⟩
  · simp only [aspis_core.field.QM31.neg,ha,hb,bind_ok]
  · ext <;> simp [absQM31,ea,eb]

#print axioms cm31_from_m31_raw
#print axioms qm31_from_cm31_raw
#print axioms qm31_neg_refines
end PVQM31
