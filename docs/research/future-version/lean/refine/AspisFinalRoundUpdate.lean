import AspisWideArithmeticRefine
import AspisFinalRoundsAlgebra

set_option maxHeartbeats 600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisFuture.StageD

/-- Exact arithmetic suffix of final_rounds_loop.body, after parse/absorb. -/
def finalRoundUpdate (current c0 c2 : aspis_core.field.wide_exact.WideExact)
    (r : aspis_core.field.QM31) : Result aspis_core.field.wide_exact.WideExact := do
  let we ← aspis_core.field.wide_exact.WideExact.sub current c0
  let we1 ← aspis_core.field.wide_exact.WideExact.sub we c0
  let c1 ← aspis_core.field.wide_exact.WideExact.sub we1 c2
  let we2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 c2 r
  let we3 ← aspis_core.field.wide_exact.WideExact.add c1 we2
  let we4 ← aspis_core.field.wide_exact.WideExact.mul_qm31 we3 r
  aspis_core.field.wide_exact.WideExact.add c0 we4

/-- The actual arithmetic order implements the unchanged nextClaim. Scalar
canonicality is not needed: mul_qm31 canonicalizes its scalar operand. -/
theorem final_round_update_refines (current c0 c2 : aspis_core.field.wide_exact.WideExact)
    (r : aspis_core.field.QM31) (hc : CanonE current) (h0 : CanonE c0) (h2 : CanonE c2) :
    ∃ z, finalRoundUpdate current c0 c2 r = Result.ok z ∧ CanonE z ∧
      absE z = nextClaim (algebraMap QM31Exact AspisWideTower.WideExact)
        (absE current) (absQM31 r,absE c0,absE c2) := by
  obtain ⟨a,ha,ca,ea⟩ := wide_sub_refines current c0 hc h0
  obtain ⟨b,hb,cb,eb⟩ := wide_sub_refines a c0 ca h0
  obtain ⟨c,hc',cc,ec⟩ := wide_sub_refines b c2 cb h2
  obtain ⟨d,hd,cd,ed⟩ := wide_mul_qm31_refines c2 r h2
  obtain ⟨e,he,ce,ee⟩ := wide_add_refines c d cc cd
  obtain ⟨f,hf,cf,ef⟩ := wide_mul_qm31_refines e r ce
  obtain ⟨z,hz,cz,ez⟩ := wide_add_refines c0 f h0 cf
  refine ⟨z,?_,cz,?_⟩
  · simp only [finalRoundUpdate,ha,hb,hc',hd,he,hf,hz,bind_ok,bind_tc_ok]
  · have ev : absE z = absE c0 + ((absE current-absE c0-absE c0-absE c2) +
        absE c2 * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 r)) *
          algebraMap QM31Exact AspisWideTower.WideExact (absQM31 r) := by
      rw [ez,ef,ee,ec,eb,ea,ed]
    rw [nextClaim,proverPoly_eval]
    rw [ev]

#print axioms final_round_update_refines
end AspisRefine
