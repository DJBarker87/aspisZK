import AspisRelationPolynomial
import AspisRelationEquality
import R1RoundPairing

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower AspisV8R15.ExactTowerBase

/-- The literal M31 constant is the model's inverse of four. -/
theorem quarter_refines :
    algebraMap QM31Exact WideExact
      (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 weights.QUARTER))) =
      (AspisR1.RoundPairing.quarter : WideExact) := by
  have h : (4 : M31Exact) * absM31 weights.QUARTER = 1 := by
    have hv : weights.QUARTER.val = 536870912 := by simp [weights.QUARTER]
    change (4 : M31Exact) * (weights.QUARTER.val : M31Exact) = 1
    rw [hv]
    change (4 : ZMod P) * (536870912 : ZMod P) = 1
    have hn : ((4*536870912 : Nat) : ZMod P) = ((1 : Nat) : ZMod P) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hn
  have hm := congrArg (fun z : M31Exact => algebraMap QM31Exact WideExact
    (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact z))) h
  simp only [map_mul,map_ofNat,map_one] at hm
  exact eq_inv_of_mul_eq_one_right hm

/-- Both actual callers use round 0 or 1, so all diagnostic indices do not wrap. -/
theorem relation_trace_no_wrap (round : Usize) (hr : round.val ≤ 1) :
    (Usize.wrapping_mul 3#usize round).val = 3*round.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 3#usize round) 1#usize).val = 3*round.val+1 ∧
    (Usize.wrapping_add (Usize.wrapping_mul 3#usize round) 2#usize).val = 3*round.val+2 := by
  have hs : 1024 < UScalar.size .Usize := by
    simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  have hm : (Usize.wrapping_mul 3#usize round).val = 3*round.val := by
    rw [Usize.wrapping_mul_val_eq]
    simp only [show (3#usize).val = 3 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hm,?_,?_⟩
  · rw [Usize.wrapping_add_val_eq,hm]
    simp only [show (1#usize).val = 1 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [Usize.wrapping_add_val_eq,hm]
    simp only [show (2#usize).val = 2 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)

/-- Exact success/relation-rejection split on the model-covered byte prefix.
Canonicality of alpha is a sampler input fact, not a sampler theorem. -/
theorem finish_relation_round_refines (bytes : Slice U8) (c : Fin 7 → WideExact)
    (hbytes : Coefficients bytes c) (alpha claim : aspis_core.field.wide_exact.WideExact)
    (SamplerFact_alpha : CanonE alpha) (hclaim : CanonE claim) (round : Usize) :
    ∃ z, CanonE z ∧
      absE z = (AspisR1.OpeningPolynomialView.polynomial c).eval (absE alpha) ∧
      verifier.finish_relation_round bytes alpha claim round =
        .ok (if AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c) =
            AspisR1.RoundPairing.quarter * absE claim then .Ok z else .Err verifier.Error.Relation) := by
  classical
  obtain ⟨b0,hb0,cb0,eb0⟩ := field_read_refines bytes 0#usize (by scalar_tac)
    (by have := hbytes.1; scalar_tac) (c 0) (hbytes.2 0)
  obtain ⟨b4,hb4,cb4,eb4⟩ := field_read_refines bytes 4#usize (by scalar_tac)
    (by have := hbytes.1; scalar_tac) (c 4) (hbytes.2 4)
  obtain ⟨lhs,hl,cl,el⟩ := wide_add_refines b0 b4 cb0 cb4
  obtain ⟨rhs,hr,cr,er⟩ := wide_mul_m31_refines claim weights.QUARTER hclaim
  obtain ⟨z,hz,cz,ez⟩ := polynomial_refines bytes c hbytes alpha SamplerFact_alpha
  have el' : absE lhs = AspisR1.TwoRoundComparison.boundary
      (AspisR1.OpeningPolynomialView.polynomial c) := by
    rw [el,eb0,eb4]
    exact (AspisR1.OpeningPolynomialView.firstPolynomial_boundary c).symm
  have er' : absE rhs = AspisR1.RoundPairing.quarter * absE claim := by
    rw [er,quarter_refines,mul_comm]
  refine ⟨z,cz,ez,?_⟩
  simp only [verifier.finish_relation_round,hb0,hb4,hl,hr,bind_ok,lift,trace.value,
    wide_ne_refines lhs rhs cl cr,el',er']
  split <;> simp_all [hz]

/-- The two relation rounds imply exactly the two model boundary identities,
and the last returned claim is the second polynomial evaluation. -/
theorem two_relation_rounds (b0 b1 : Slice U8) (c0 c1 : Fin 7 → WideExact)
    (hb0 : Coefficients b0 c0) (hb1 : Coefficients b1 c1)
    (alpha0 alpha1 claim : aspis_core.field.wide_exact.WideExact)
    (SamplerFact_alpha0 : CanonE alpha0) (SamplerFact_alpha1 : CanonE alpha1)
    (hclaim : CanonE claim) :
    ∃ v0 v1, CanonE v0 ∧ CanonE v1 ∧
      absE v0 = (AspisR1.OpeningPolynomialView.polynomial c0).eval (absE alpha0) ∧
      absE v1 = (AspisR1.OpeningPolynomialView.polynomial c1).eval (absE alpha1) ∧
      (verifier.finish_relation_round b0 alpha0 claim 0#usize = .ok (.Ok v0) ↔
        AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c0) =
          AspisR1.RoundPairing.quarter * absE claim) ∧
      (verifier.finish_relation_round b1 alpha1 v0 1#usize = .ok (.Ok v1) ↔
        AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c1) =
          AspisR1.RoundPairing.quarter * (AspisR1.OpeningPolynomialView.polynomial c0).eval (absE alpha0)) := by
  classical
  obtain ⟨v0,hv0,ev0,hr0⟩ := finish_relation_round_refines b0 c0 hb0 alpha0 claim SamplerFact_alpha0 hclaim 0#usize
  obtain ⟨v1,hv1,ev1,hr1⟩ := finish_relation_round_refines b1 c1 hb1 alpha1 v0 SamplerFact_alpha1 hv0 1#usize
  refine ⟨v0,v1,hv0,hv1,ev0,ev1,?_,?_⟩
  · rw [hr0]; split <;> simp_all
  · rw [hr1,ev0]; split <;> simp_all


/-- A scalar boundary interface. The intermediate claim is the actual first
returned value; polynomial evaluation is transported separately. -/
def RelationBoundaries (b0 b1 value0 claim : WideExact) : Prop :=
  b1 = AspisR1.RoundPairing.quarter * value0 ∧
  b0 = AspisR1.RoundPairing.quarter * claim

/-- Package the proved relation calls before importing the Data model's dictionary
choices. This is a proved interface, not an assumed source-execution callback. -/
theorem two_relation_rounds_boundaries (b0 b1 : Slice U8) (c0 c1 : Fin 7 → WideExact)
    (hb0 : Coefficients b0 c0) (hb1 : Coefficients b1 c1)
    (alpha0 alpha1 claim : aspis_core.field.wide_exact.WideExact)
    (SamplerFact_alpha0 : CanonE alpha0) (SamplerFact_alpha1 : CanonE alpha1)
    (hclaim : CanonE claim) :
    ∃ v0 v1, CanonE v0 ∧ CanonE v1 ∧
      absE v0 = (AspisR1.OpeningPolynomialView.polynomial c0).eval (absE alpha0) ∧
      absE v1 = (AspisR1.OpeningPolynomialView.polynomial c1).eval (absE alpha1) ∧
      ((verifier.finish_relation_round b0 alpha0 claim 0#usize = .ok (.Ok v0) ∧
        verifier.finish_relation_round b1 alpha1 v0 1#usize = .ok (.Ok v1)) ↔
        RelationBoundaries
          (AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c0))
          (AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c1))
          (absE v0) (absE claim)) := by
  classical
  obtain ⟨v0,cv0,ev0,h0⟩ := finish_relation_round_refines b0 c0 hb0 alpha0 claim SamplerFact_alpha0 hclaim 0#usize
  obtain ⟨v1,cv1,ev1,h1⟩ := finish_relation_round_refines b1 c1 hb1 alpha1 v0 SamplerFact_alpha1 cv0 1#usize
  refine ⟨v0,v1,cv0,cv1,ev0,ev1,?_⟩
  simp only [RelationBoundaries]
  rw [h0,h1]
  split <;> split <;> simp_all


#print axioms quarter_refines
#print axioms relation_trace_no_wrap
#print axioms finish_relation_round_refines
#print axioms two_relation_rounds
#print axioms two_relation_rounds_boundaries
end AspisRefine.Relation
