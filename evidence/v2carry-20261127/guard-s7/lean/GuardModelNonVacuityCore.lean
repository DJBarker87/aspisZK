import GuardModelInstance

/-! Small scalar preflight for a public-record witness. This is deliberately
separate from the large guard matrices; no rank evaluation is performed. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

def witnessX : M31 := 3 / 5
def witnessY : M31 := 4 / 5
def witnessLX : M31 := 2 * witnessX * witnessX - 1
def witnessLY : M31 := 2 * witnessX * witnessY

theorem witness_scalar_geometry :
    witnessLX * witnessLX + witnessLY * witnessLY = 1 ∧
    witnessX ≠ 0 ∧ witnessY ≠ 0 ∧ witnessLX ≠ 0 ∧ witnessLY ≠ 0 ∧
    (2 * witnessLX * witnessLX - 1) ≠ 0 ∧ (2 : M31) ≠ 0 ∧ (4 : M31) ≠ 0 := by
  have h5 : (5 : M31) ≠ 0 := by decide
  have h25 : (25 : M31) ≠ 0 := by decide
  have h625 : (625 : M31) ≠ 0 := by decide
  have hlx : witnessLX = -7 / 25 := by
    unfold witnessLX witnessX
    field_simp [h5,h25,h625]
    <;> ring
  have hly : witnessLY = 24 / 25 := by
    unfold witnessLY witnessX witnessY
    field_simp [h5,h25,h625]
    <;> ring
  have hc2 : 2 * witnessLX * witnessLX - 1 = -527 / 625 := by
    rw [hlx]
    field_simp [h5,h25,h625]
    <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlx,hly]
    field_simp [h5,h25,h625]
    <;> ring
  · exact div_ne_zero (by decide) h5
  · exact div_ne_zero (by decide) h5
  · rw [hlx]; exact div_ne_zero (neg_ne_zero.mpr (by decide)) h25
  · rw [hly]; exact div_ne_zero (by decide) h25
  · rw [hc2]; exact div_ne_zero (neg_ne_zero.mpr (by decide)) (by decide)
  · decide
  · decide

/-- A field homomorphism transports all these small public geometry facts. -/
theorem witness_scalar_geometry_map {E : Type*} [Field E] (f : M31 →+* E) :
    f witnessLX * f witnessLX + f witnessLY * f witnessLY = 1 ∧
    f witnessX ≠ 0 ∧ f witnessY ≠ 0 ∧ f witnessLX ≠ 0 ∧ f witnessLY ≠ 0 ∧
    (2 * f witnessLX * f witnessLX - 1) ≠ 0 ∧ (2 : E) ≠ 0 ∧ (4 : E) ≠ 0 := by
  rcases witness_scalar_geometry with ⟨hc,hx,hy,hlx,hly,hc2,h2,h4⟩
  refine ⟨?_, (map_ne_zero f).mpr hx, (map_ne_zero f).mpr hy,
    (map_ne_zero f).mpr hlx, (map_ne_zero f).mpr hly, ?_, ?_, ?_⟩
  · simpa only [map_add,map_mul,map_one] using congrArg f hc
  · simpa only [map_sub,map_mul,map_ofNat,map_one] using (map_ne_zero f).mpr hc2
  · simpa only [map_ofNat] using (map_ne_zero f).mpr h2
  · simpa only [map_ofNat] using (map_ne_zero f).mpr h4

#print axioms witness_scalar_geometry
#print axioms witness_scalar_geometry_map
#print PVSim.Causal.PublicChallenges7
end PTOP.GuardModel
