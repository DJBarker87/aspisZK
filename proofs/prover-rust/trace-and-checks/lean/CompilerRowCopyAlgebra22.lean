import I3CopyPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Cleared-residual algebra of the copy lane: if each of the four fractions `t_i` satisfies
`t_i * (chi - v_i) = w_i` and the helper is `t_p0 + t_p1 - t_c0 - t_c1`, then
the emitted-formula residual is zero.  No division and no pole hypothesis: a skipped slot
(`w_i = 0`, `t_i = 0`) satisfies the equation for any `v_i`. -/
theorem copyResidualFormula_zero_of_terms {F : Type*} [CommRing F]
    (chi h p0 p1 c0 c1 wp0 wp1 wc0 wc1 tp0 tp1 tc0 tc1 : F)
    (e0 : tp0*(chi-p0)=wp0) (e1 : tp1*(chi-p1)=wp1)
    (e2 : tc0*(chi-c0)=wc0) (e3 : tc1*(chi-c1)=wc1)
    (hh : h=tp0+tp1-tc0-tc1) :
    copyResidualFormula chi h p0 p1 c0 c1 wp0 wp1 wc0 wc1=0 := by
  subst hh e0 e1 e2 e3
  unfold copyResidualFormula
  ring

open Classical in
/-- Slot term of the logup helper: skipped when the weight is zero. -/
def copyHelperTerm {F : Type*} [Field F] (chi v w : F) : F := if w=0 then 0 else w*(chi-v)⁻¹

theorem copyHelperTerm_mul {F : Type*} [Field F] (chi v w : F) (hd : w≠0 → chi-v≠0) :
    copyHelperTerm chi v w*(chi-v)=w := by
  unfold copyHelperTerm
  by_cases hw : w=0
  · simp [hw]
  · simp only [hw,↓reduceIte]
    have := hd hw
    field_simp

/-- The helper value of one row, in the field model. -/
def copyHelperRow {F : Type*} [Field F] (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 : F) : F :=
  copyHelperTerm chi pv0 pw0+copyHelperTerm chi pv1 pw1-copyHelperTerm chi cv0 cw0-copyHelperTerm chi cv1 cw1

theorem copyResidualFormula_zero_of_helperRow {F : Type*} [Field F]
    (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 : F)
    (h0 : pw0≠0 → chi-pv0≠0) (h1 : pw1≠0 → chi-pv1≠0)
    (h2 : cw0≠0 → chi-cv0≠0) (h3 : cw1≠0 → chi-cv1≠0) :
    copyResidualFormula chi (copyHelperRow chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1) pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1=0 :=
  copyResidualFormula_zero_of_terms chi _ pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 _ _ _ _
    (copyHelperTerm_mul _ _ _ h0) (copyHelperTerm_mul _ _ _ h1)
    (copyHelperTerm_mul _ _ _ h2) (copyHelperTerm_mul _ _ _ h3) rfl

/-- Unconditional vanishing of the muted copy residual at the total helper row:
if any slot denominator `chi - v_i` vanishes, the outer muting factor `(Pden * Cden)` kills the residual;
otherwise all four denominators are nonzero and `copyResidualFormula_zero_of_helperRow` closes it. -/
theorem copyResidualFormula_zero_of_helperRow_total {F : Type*} [Field F]
    (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 : F) :
    copyResidualFormula chi (copyHelperRow chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1) pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1=0 := by
  by_cases h0 : chi-pv0=0
  · simp [copyResidualFormula, h0]
  · by_cases h1 : chi-pv1=0
    · simp [copyResidualFormula, h1]
    · by_cases h2 : chi-cv0=0
      · simp [copyResidualFormula, h2]
      · by_cases h3 : chi-cv1=0
        · simp [copyResidualFormula, h3]
        · exact copyResidualFormula_zero_of_helperRow chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1
            (fun _ => h0) (fun _ => h1) (fun _ => h2) (fun _ => h3)

#print axioms copyResidualFormula_zero_of_terms
#print axioms copyHelperTerm_mul
#print axioms copyResidualFormula_zero_of_helperRow
#print axioms copyResidualFormula_zero_of_helperRow_total
end I3
