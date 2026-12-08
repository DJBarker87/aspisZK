import Pin3RedoFoldNoFire
import I3InitialClaim
import I3CubeSumTotal

/-!
# Stage 7 Step 1b-pre: Round-0 Hypercube Bridge Without `Inhabited` Diamond (`R2LS7Round0Cube`)

Isolated from `PVSim` (per sprint-common Rule 3) so there is a single `Inhabited QM31` instance
and zero kernel unfolding across polynomial terms. Proves `host_initial_claim_eq_s7` for any
`coefficients : Array QM31 1024#usize` (specifically Stage 6's `.S2` `dc`) and `base : Nat → QM31Exact`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.S7

open Aeneas Aeneas.Std Result ProverAspis Pin3Fold Pin3Redo Polynomial

attribute [local irreducible] I3.assembledCompositionPolynomial I3.completeCompositionPolynomial
  I3.completeTerminalPolynomial I3.selectedMaskPolynomial I3.extraPolynomial
  I3.actualMaskPolynomial I3.actualTerminalPolynomial I3.actualExtraPolynomial I3.extraSidePolynomial
  Pin3Redo.hostEvalCompose

open I3 in
private theorem round0_eq_hostRoundPoly_s7
    (platform : I1.PlatformWord64)
    (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (base : Nat → AspisV8R15.ExactTowerBase.QM31Exact)
    (x : AspisV8R15.ExactTowerBase.QM31Exact) :
    (roundOracleTerm(sp, columns, c, eta, coefficients, base, 0#u32)).eval x =
      (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval x := by
  have hrem9 : (U32.wrapping_sub 9#u32 0#u32).val = 9 := by
    have h9 : (9#u32).val = 9 := rfl
    have h0 : (0#u32).val = 0 := rfl
    rw [u32_wrapping_sub_val 9#u32 0#u32 (by omega), h9, h0]
  have hshl512 : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 0#u32)).val = 512 := by
    have h1u : (1#usize).val = 1 := rfl
    have h := usize_wrapping_shl_val 1#usize (U32.wrapping_sub 9#u32 0#u32)
      (by rw [hrem9]; omega) (by rw [h1u, hrem9]; norm_num)
    rw [h1u, hrem9] at h; simpa using h
  rw [I3.sampleSumPolynomial_eval, hshl512]
  have hrp0 := (round_poly_spec sp columns c eta coefficients).eval_eq (fun _ => 0) 0 x (by omega)
  change (∑ a ∈ Finset.range 512, _) =
    (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval x
  rw [hrp0]
  apply Finset.sum_congr rfl
  intro a ha
  have ha512 : a < 512 := Finset.mem_range.mp ha
  refine (actualOracleSum_eval_eq_hostEvalCompose sp columns c eta coefficients _ _).trans ?_
  let f1 : Nat → Pin3Fold.QM31Exact := fun i =>
    (I3.selectorLine (I3.suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32)
      (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val i).eval x
  let f2 : Nat → Pin3Fold.QM31Exact := samplePoint 10 (fun _ => 0) 0 x a
  have hf : ∀ i, i < 10 → f1 i = f2 i := by
    intro i hi
    have hshape := I3.round_remaining_shape 0#u32 (by decide)
    have hq := I3.suffix_line_boolean_query platform base 0#u32 (U32.wrapping_sub 9#u32 0#u32)
      (I2.usizen9 a) hshape x i
    change (I3.selectorLine _ (0#u32).val i).eval x = samplePoint 10 (fun _ => 0) 0 x a i
    rw [hq, I2.usizen9_val a (by omega)]
    unfold I3.booleanSuffixQuery samplePoint
    have h0v : (0#u32).val = 0 := rfl
    rw [h0v]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hnot0 : ¬ i < 0 := by omega
      simp only [hi0, show 0 < i by omega, hi, and_self, hnot0, ↓reduceIte]
  have hcarry : ∀ d ≤ 10, succCarry 10 f1 d = succCarry 10 f2 d := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih => intro hd; unfold succCarry; rw [hf (10 - 1 - d) (by omega), ih (by omega)]
  have hstmt : ∀ (k : Fin 3) (m : Nat), m < 10 → stmtPoint f1 k m = stmtPoint f2 k m := by
    intro k m hm10
    unfold stmtPoint
    fin_cases k
    · exact hf m hm10
    · unfold succPoint; simp only [hm10, ↓reduceIte, hf m hm10, hcarry (10 - 1 - m) (by omega)]
    · unfold absorbedPoint
      by_cases h67 : m = 6 ∨ m = 7 <;> simp only [h67, ↓reduceIte, hf m hm10]
  refine congrArg₂ (hostEvalCompose sp c eta coefficients) ?_ ?_
  · funext k l
    refine (mle_congr _ (hstmt k)).trans ?_
    refine congrArg (fun f => mle 10 f (stmtPoint f2 k)) ?_
    funext row
    congr 1
    simp only [getElem!_def]
    cases (columns.val[l.val]?) with
    | none =>
      cases ((default : alloc.vec.Vec aspis_core.field.QM31).val[row]?) <;>
        simp [default, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
    | some v =>
      cases (v.val[row]?) <;>
        simp [default, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
  · funext j
    exact hf j.val j.isLt

/-- Connects `rows_mask_sum` + `side_fold` arithmetic and vanishing of the round-0 terminal
hypercube sum directly to `hostRoundPoly ... 0` at `0` and `1` for any `coefficients` array. -/
theorem host_initial_claim_eq_s7
    (platform : I1.PlatformWord64)
    (columns : I3.QColumns) (hcols : I3.ColumnShape columns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (sp : I3.DigestPublic)
    (base : Nat → AspisV8R15.ExactTowerBase.QM31Exact)
    (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum columns = ok total)
    (hf0 : host_semantic.side_fold coefficients 0#usize = ok q0)
    (hm0 : aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1)
    (ha0 : aspis_core.field.QM31.add total q1 = ok s1)
    (hf1 : host_semantic.side_fold coefficients 1#usize = ok q2)
    (hm1 : aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3)
    (ha1 : aspis_core.field.QM31.add s1 q3 = ok s2)
    (hterm : (∑ a ∈ Finset.range 512,
        (I3.actualTerminalPolynomial sp columns c
          (I3.selectorLine (I3.suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32)
            (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0) +
      ∑ a ∈ Finset.range 512,
        (I3.actualTerminalPolynomial sp columns c
          (I3.selectorLine (I3.suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32)
            (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1 = 0) :
    Pin3Fold.CanonQM31 s2 ∧
      Pin3Fold.absQM31 s2 =
        (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 0 +
        (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 1 := by
  obtain ⟨cs2, es2⟩ := I3.initial_claim_arithmetic platform columns hcols coefficients cd
    total q0 q1 q2 q3 s1 s2 htotal hf0 hm0 ha0 hf1 hm1 ha1
  have hsum := I3.round0_cube_sum platform columns hcols c eta coefficients sp base total htotal
  rw [hterm, mul_zero, add_zero] at hsum
  refine ⟨cs2, ?_⟩
  have h0 := round0_eq_hostRoundPoly_s7 platform sp columns c eta coefficients base 0
  have h1 := round0_eq_hostRoundPoly_s7 platform sp columns c eta coefficients base 1
  have he : PVQM31.absQM31 s2 =
      (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 0 +
      (hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 1 := by
    rw [es2, ← hsum, h0, h1]
  exact he

#print axioms host_initial_claim_eq_s7

end PTOP.R2L.S7
end
