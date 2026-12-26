import DecicScalars
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩
open scoped Classical

theorem quarter_base : absM31 weights.QUARTER * 4 = 1 := by
  simp only [absM31,weights.QUARTER,UScalar.ofNatCore_val_eq]
  change ((536870912 : ℕ) : ZMod p) * 4 = 1
  rw [← Nat.cast_ofNat (R := ZMod p) (n := 4),← Nat.cast_mul,
    show 536870912 * 4 = p + 1 by decide,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]

theorem quarter_g (b : Decic) (hb : CanonG b) :
    ∃ v, Decic.mul_m31 b weights.QUARTER = Result.ok v ∧ CanonG v ∧ absG v = absG b / 4 := by
  obtain ⟨v,e,c,r⟩ := scale_base_g b weights.QUARTER hb (by unfold CanonM31 weights.QUARTER; decide)
  have q := congrArg (fun x => algebraMap F G (algebraMap M F x)) quarter_base
  simp only [map_mul,map_ofNat,map_one] at q
  have ne : (4 : G) ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at q
    exact zero_ne_one q
  exact ⟨v,e,c,by rw [r,eq_div_iff ne,mul_assoc,q,mul_one]⟩

#print axioms quarter_base
#print axioms quarter_g
end
end V2.Refine
